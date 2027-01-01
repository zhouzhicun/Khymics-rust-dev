//! A local may be reused for several independent boxes. Pair the helper's
//! incoming memory version with one exact store. Every access to that slot
//! must participate in the proof, even across mutually exclusive branches.
use super::*;
use crate::graph::{FLAGS, MEM};
use crate::semantic::memory::Address;

pub(super) struct Sources<'g> {
    g: &'g Graph,
    writers: Vec<u32>,
    joins: HashMap<Id, &'g crate::graph::Phi>,
    inputs: [u8; 40],
}

impl<'g> Sources<'g> {
    pub(super) fn build(g: &'g Graph, m: &Model<'_>, caller: usize) -> Option<Self> {
        let f = m.md.methods.get(caller)?;
        let mut inputs = [0; 40];
        if crate::specialize::register_call(m, f) {
            for (r, label, ty) in m.params(f) {
                if label == "this" || !(r < 8 || (V0..V0 + 8).contains(&r)) {
                    continue;
                }
                let t = m.info(ty as u32)?;
                if t.by_ref {
                    continue;
                }
                if matches!(t.kind, 3..=13) {
                    inputs[r as usize] = t.kind;
                } else if r >= V0
                    && let Some((bits, lanes)) = m.hfa(ty)
                    && m.hfa_members(ty).is_some()
                {
                    let kind = match bits {
                        32 => 12,
                        64 => 13,
                        _ => return None,
                    };
                    inputs
                        .get_mut(r as usize..usize::from(r + lanes))?
                        .fill(kind);
                }
            }
        }
        if g.uses.len() > 262144 {
            return None;
        }
        let mut writers = vec![u32::MAX; g.uses.len()];
        for (i, s) in g.steps.iter().enumerate() {
            for &(r, id) in &s.outputs {
                if r < FLAGS {
                    writers[id as usize] = u32::try_from(i).ok()?;
                }
            }
        }
        let joins = g
            .blocks
            .iter()
            .flat_map(|b| &b.phis)
            .filter(|phi| phi.reg < FLAGS)
            .map(|p| (p.id, p))
            .collect();
        Some(Self {
            g,
            writers,
            inputs,
            joins,
        })
    }

    // Only full-width, numeric views. A W or S store by itself is not
    // evidence that a value produced by an X or D load is the right type.
    pub(super) fn scalar(
        &self,
        m: &Model<'_>,
        a: &Analysis,
        value: Id,
        kind: u8,
        view: u8,
        facts: Option<&crate::usage::Facts>,
    ) -> Option<()> {
        let mut todo = vec![value];
        let mut seen = HashSet::new();
        let mut edges = Vec::new();
        while let Some(id) = todo.pop() {
            if !seen.insert(id) {
                continue;
            }
            if seen.len() > 64 {
                return None;
            }
            if let Some(&input) = self.inputs.get(id as usize) {
                if input != kind {
                    return None;
                }
                continue;
            }
            if let Some(phi) = self.joins.get(&id) {
                if phi.args.is_empty() || phi.args.len() > 64 || edges.len() + phi.args.len() > 256
                {
                    return None;
                }
                for &(_, src) in &phi.args {
                    edges.push((src, id));
                    todo.push(src);
                }
                continue;
            }
            let step = self.g.steps.get(self.writers[id as usize] as usize)?;
            let ins = &step.ins;
            let typed = |ty: i32| {
                m.info(ty as u32)
                    .is_some_and(|t| !t.by_ref && t.kind == kind)
            };
            if let Flow::Call(pc) = ins.flow {
                if m.helpers.contains_key(&pc) {
                    return None;
                }
                let mid = m.unique(pc)?;
                let md = m.md.methods.get(mid)?;
                let r = if view == b'w' || view == b'x' { 0 } else { V0 };
                // A projected lane of a concrete HFA return has a
                // scalar type, independent of the aggregate's name.
                if matches!(view, b's' | b'd')
                    && let Some((bits, n)) = m.hfa(md.return_type)
                    && matches!((bits, kind), (32, 12) | (64, 13))
                    && m.return_mask(mid) == ((1u128 << n) - 1) << V0
                    && (V0..V0 + n).any(|lane| step.written(lane) == Some(id))
                    && m.hfa_members(md.return_type).is_some()
                {
                    continue;
                }
                if step.written(r) != Some(id)
                    || m.return_mask(mid) != 1u128 << r
                    || !typed(md.return_type)
                {
                    return None;
                }
                continue;
            }
            if matches!(view, b's' | b'd')
                && let Some((dst, src)) = crate::semantic::vector_copy(step)
                && dst == id
            {
                edges.push((src, id));
                todo.push(src);
                continue;
            }
            let dst = ins.operands.first()?;
            // AArch64 loads the native-size array length into X, then
            // stores its low word for System.Int32. Only a proven array
            // length permits dropping half of the source load this way.
            if kind == 8
                && dst.starts_with('x')
                && matches!(ins.mnemonic.as_str(), "ldr" | "ldur")
                && step.written(reg(dst)?) == Some(id)
                && ins.memory.as_ref().is_some_and(|mem| {
                    !mem.writeback && mem.index.is_none() && mem.base.starts_with('x')
                })
                && matches!(
                    a.access(m, step, 0, 8),
                    Some(crate::infer::Access::Length(_))
                )
            {
                continue;
            }
            let op = ins.mnemonic.as_str();
            if matches!(op, "ldr" | "ldur" | "ldp") {
                use crate::infer::Access;
                let mem = ins.memory.as_ref()?;
                let width = if matches!(view, b'w' | b's') { 4 } else { 8 };
                // LDP may read two different fields. Match the exact SSA
                // destination to its lane before looking up the field type.
                let lane = load_lane(step, id, width, view)?;
                if !mem.base.starts_with('x') || mem.writeback {
                    return None;
                }
                // Keep only proven read-only floating constants that
                // already have a finite scalar representation in the emitter.
                if op == "ldr"
                    && matches!(view, b's' | b'd')
                    && facts.is_some_and(|f| {
                        f.literals.bits(id).is_some() && f.derefs.contains_key(&id)
                    })
                {
                    continue;
                }
                let field = match a.access(m, step, lane, width)? {
                    Access::Member(root, f) | Access::Nested(root, _, f)
                        if !a.spilled_values.contains(&root) =>
                    {
                        f
                    }
                    Access::Static(_, f) => f,
                    Access::Length(_) if matches!(kind, 8 | 10) => continue,
                    Access::Index {
                        base, member: None, ..
                    } if !a.spilled_values.contains(&base) => {
                        let t = m.info(a.ty(base)? as u32)?;
                        let elem = m.native.type_at(t.data)?;
                        if t.kind != 0x1d
                            || t.by_ref
                            || elem.by_ref
                            || elem.kind != kind
                            || crate::layout::width(m, elem)? != width
                        {
                            return None;
                        }
                        continue;
                    }
                    _ => return None,
                };
                if !typed(field.ty) {
                    return None;
                }
                continue;
            }
            if dst.as_bytes().first() != Some(&view) || step.written(reg(dst)?) != Some(id) {
                return None;
            }
            if matches!(view, b'w' | b'x') {
                if !matches!(
                    op,
                    "mov"
                        | "movz"
                        | "movn"
                        | "add"
                        | "sub"
                        | "neg"
                        | "cneg"
                        | "csel"
                        | "csinc"
                        | "cinc"
                        | "mul"
                        | "and"
                        | "orr"
                        | "eor"
                        | "lsl"
                        | "asr"
                        | "lsr"
                ) {
                    return None;
                }
            } else if !matches!(
                op,
                "fmov" | "fneg" | "fabs" | "fadd" | "fsub" | "fmul" | "fdiv" | "fsqrt" | "fcsel"
            ) {
                return None;
            }
            for &(r, input) in &step.inputs {
                if r == FLAGS {
                    continue;
                }
                if !ins
                    .operands
                    .iter()
                    .skip(1)
                    .any(|o| reg(o) == Some(r) && o.as_bytes().first() == Some(&view))
                {
                    return None;
                }
                edges.push((input, id));
                todo.push(input);
            }
        }
        anchored(&seen, &edges).then_some(())
    }
}

fn load_lane(step: &crate::graph::Step, id: Id, width: i64, view: u8) -> Option<usize> {
    let (size, count) = layout(&step.ins)?;
    if width != size || count > 2 {
        return None;
    }
    let mut lane = None;
    for (n, operand) in step.ins.operands.get(..count)?.iter().enumerate() {
        if step.written(reg(operand)?) == Some(id)
            && (operand.as_bytes().first() != Some(&view) || lane.replace(n).is_some())
        {
            return None;
        }
    }
    lane
}

// Test all incoming definitions above. A loop header can feed one of its
// own backedges, but each strongly connected component must have a real
// source. A closed cycle with no entry value proves nothing.
fn anchored(nodes: &HashSet<Id>, edges: &[(Id, Id)]) -> bool {
    let mut reached = nodes.clone();
    for &(_, dst) in edges {
        reached.remove(&dst);
    }
    loop {
        if reached.len() == nodes.len() {
            return true;
        }
        let before = reached.len();
        for &(input, dst) in edges {
            if reached.contains(&input) {
                reached.insert(dst);
            }
        }
        if before == reached.len() {
            return false;
        }
    }
}

// An argument can reach X0 through a different scratch register when
// the previous X0 holds the scalar. Only retire an unshared chain of
// full-width copies. Every other use keeps both the class and its load.
fn box_class(
    m: &Model<'_>,
    g: &Graph,
    site: Site,
    mut id: Id,
    facts: &crate::usage::Facts,
    removed: &mut Vec<Id>,
) -> Option<(Option<Id>, Primitive)> {
    let lookup = |v| Primitive::descriptor(m, facts, v);
    if let Some(found) = lookup(id) {
        return Some(found);
    }
    let mut dst = 0;
    for s in g.steps[g.blocks[site.block].ops.start..site.i]
        .iter()
        .rev()
        .take(32)
    {
        if s.written(dst) != Some(id) {
            continue;
        }
        let [d, src] = s.ins.operands.as_slice() else {
            return None;
        };
        if s.ins.mnemonic != "mov"
            || !d.starts_with('x')
            || !src.starts_with('x')
            || reg(d) != Some(dst)
        {
            return None;
        }
        dst = reg(src)?;
        id = s.read(dst)?;
        if g.uses[id as usize] != 1 {
            return None;
        }
        removed.push(id);
        if let Some(found) = lookup(id) {
            return Some(found);
        }
    }
    None
}

// Keep the outgoing argument area separate from any borrowed scalar.
// Include the trailing MethodInfo pointer even when it has no SSA use.
// Do not approximate the footprint of a split or spilled aggregate.
pub(in crate::stack::plan) fn outgoing_limit(
    g: &Graph,
    i: usize,
    m: &Model<'_>,
    a: &Analysis,
) -> Option<i64> {
    let call = &g.steps[i];
    if borrow::register_only(call, m, a) {
        return Some(0);
    }
    let Flow::Call(target) = call.ins.flow else {
        return None;
    };
    let id = m.unique(target)?;
    let f = m.md.methods.get(id)?;
    if m.helpers.contains_key(&target)
        || m.addresses.get(id).copied()?? != target
        || f.generic_container != -1
        || m.md.types.get(f.declaring_type as usize)?.generic_container != -1
        || a.specialized.contains_key(&call.ins.pc)
        || f.parameters.len() > 64
    {
        return None;
    }
    let mut bytes = 0;
    let mut hidden = 0;
    for (r, is_receiver, ty) in m.abi_inputs(f) {
        if is_receiver {
            continue;
        }
        if r == 7 {
            hidden = 8;
        }
        let t = m.info(ty as u32)?;
        if t.by_ref || !crate::layout::closed_element(m, t) {
            return None;
        }
        if t.kind == 0x11 && m.hfa(ty).is_some() {
            if !(V0..V0 + 8).contains(&r) {
                return None;
            }
        } else if matches!(t.kind, 2..=13 | 0x18 | 0x19)
            || crate::infer::reference(m, t)
            || crate::infer::enum_storage(m, ty).is_some()
        {
            if r == u8::MAX {
                bytes += 8;
            }
        } else {
            return None;
        }
    }
    Some(bytes + hidden)
}

struct BoxSite {
    slot: i64,
    base: Option<Id>,
    copies: std::ops::Range<usize>,
    stores: Vec<u64>,
    label: &'static str,
    call: u64,
    result: Id,
    class: Id,
    addr: Id,
}

impl Scan {
    pub(in crate::stack::plan) fn boxed_expressions(
        &self,
        g: &Graph,
        p: &mut Plan,
        m: &Model<'_>,
        a: &Analysis,
        caller: usize,
        facts: &crate::usage::Facts,
    ) -> Option<()> {
        if self.arguments.is_empty()
            || self.arguments.len() > 64
            || !self.pointer_slots.is_empty()
            || self.outgoing_end.is_some()
        {
            return None;
        }
        let mut limit = self.stable_frame(g)?;
        for &i in &self.unbounded {
            let bytes = outgoing_limit(g, i, m, a)?;
            if bytes != 0 {
                limit = limit.max(self.call_sp?.checked_add(bytes)?);
            }
        }
        let versions = self.versions(g, p, m, a, facts);
        let mut sources = None;
        let mut claimed = HashSet::new();
        let mut ranges = HashSet::new();
        let mut bases = HashMap::<Id, u32>::new();
        let mut pending = Vec::new();
        let mut copied = Vec::new();
        let mut keep = HashSet::new();
        for &(site, start) in &self.arguments {
            if start < limit {
                return None;
            }
            let begin = copied.len();
            let (class, addr) = self.box_inputs(g, m, site)?;
            let (
                base,
                Primitive {
                    kind,
                    width,
                    bank: view,
                },
            ) = box_class(m, g, site, class, facts, &mut copied)?;
            let label = match kind {
                8 => "int",
                9 => "uint",
                10 => "long",
                11 => "ulong",
                12 => "float",
                13 => "double",
                _ => return None,
            };
            let slot = self.slots.get(&start)?;
            let call = &g.steps[site.i];
            let memory = call.read(MEM)?;
            if slot.blocked
                || slot.view != view
                || start % width != 0
                || start.checked_add(width)? != slot.end
                || slot.sites.len() > 128
            {
                return None;
            }
            let region = Address::frame(start).lane(width, 0)?;
            let writers = versions.definitions(region, memory)?;
            let mut stores = Vec::with_capacity(writers.len());
            for writer in writers {
                let store = slot.sites.iter().copied().find(|s| s.i == writer)?;
                let step = &g.steps[store.i];
                let mem = step.ins.memory.as_ref()?;
                if !matches!(step.ins.mnemonic.as_str(), "str" | "stur")
                    || mem.base != "sp"
                    || mem.index.is_some()
                    || mem.post_index
                    || mem.writeback
                    || layout(&step.ins) != Some((width, 1))
                    || p.action(step.ins.pc, 0) != Action::Keep
                    || !claimed.insert(store.i)
                {
                    return None;
                }
                if !matches!(step.ins.operands[0].as_str(), "xzr" | "wzr") {
                    let value = step.read(store.reg(g)?)?;
                    if sources.is_none() {
                        sources = Some(Sources::build(g, m, caller)?);
                    }
                    if sources
                        .as_ref()?
                        .scalar(m, a, value, kind, view, Some(facts))
                        .is_none()
                    {
                        // Never isolate a conflicting declared parameter type.
                        // Its copies may feed several disjoint locations.
                        if origin(g, store, view).is_some() {
                            return None;
                        }
                        // This helper still consumes a known, disjoint extent.
                        // Leave every version of that location in memory.
                        keep.insert(start);
                    }
                }
                stores.push(step.ins.pc);
            }
            ranges.insert(start);
            pending.push(BoxSite {
                slot: start,
                base,
                copies: begin..copied.len(),
                stores,
                label,
                call: call.ins.pc,
                result: call.written(0)?,
                class,
                addr,
            });
        }
        for start in ranges {
            if self
                .slots
                .get(&start)?
                .sites
                .iter()
                .any(|s| !claimed.contains(&s.i))
            {
                return None;
            }
        }
        for site in pending {
            if keep.contains(&site.slot) {
                continue;
            }
            if let Some(v) = site.base {
                *bases.entry(v).or_default() += 1;
            }
            p.boxed_loads.extend_from_slice(&copied[site.copies]);
            let first = site.stores[0];
            for store in site.stores {
                p.actions.insert((store, 0), Action::BoxInput(site.label));
                if store != first {
                    p.box_joins.insert(store, first);
                }
            }
            p.silent.insert(site.addr);
            p.boxed_arguments.insert(
                site.call,
                BoxValue::Parameter(format!("__result_{first:X}")),
            );
            p.reference_loads.insert(site.result);
            p.boxed_loads.push(site.class);
        }
        p.boxed_loads.extend(
            bases
                .into_iter()
                .filter_map(|(v, n)| (g.uses[v as usize] == n).then_some(v)),
        );
        Some(())
    }
}

impl Scan {
    // A core scalar instance call takes the address of a private copy.
    // Preserve every definition at its original site, even when another
    // call separates the last store and the borrow. No subsequent read
    // or second escape of the same location is allowed.
    pub(in crate::stack::plan) fn scalar_receiver(
        &self,
        g: &Graph,
        p: &mut Plan,
        m: &Model<'_>,
        a: &Analysis,
        caller: usize,
    ) -> Option<()> {
        let &[(site, start)] = self.arguments.as_slice() else {
            return None;
        };
        let call = &g.steps[site.i];
        let Flow::Call(target) = call.ins.flow else {
            return None;
        };
        if site.n != 0
            || self.returns == 0
            || !self.pointer_slots.is_empty()
            // An indirect call is initially unbounded. A complete
            // register signature rules out an outgoing stack window.
            // Only this receiver has an address into the frame.
            || self.unbounded.iter().any(|&i| {
                let s = &g.steps[i];
                s.ins.flow != Flow::CallIndirect || !borrow::register_only(s, m, a)
            })
            || self.outgoing_end.is_some()
            || self.call_sp? > start
            || m.helpers.contains_key(&target)
            || a.specialized.contains_key(&call.ins.pc)
        {
            return None;
        }
        let width = unwind::argument_bytes(g, m, site)?;
        let md = m.md.methods.get(m.unique(target)?)?;
        let d = m.md.types.get(md.declaring_type as usize)?;
        let Primitive {
            kind,
            width: size,
            bank: view,
        } = Primitive::runtime(&d.name)?;
        let ty = d.byval_type;
        if width != size
            || kind == 2 // A byte-sized Boolean is not a numeric conversion.
            || d.namespace != "System"
            || m.info(ty as u32)?.kind != kind
            || md.flags & 0x2417 != 6
            || md.name.starts_with('.')
            || md
                .parameters
                .iter()
                .any(|x| m.info(x.type_index as u32).is_none_or(|p| p.by_ref))
            || start % width != 0
            || start + width > 0
        {
            return None;
        }
        let addr = call.read(0)?;
        if !self.addresses.contains_key(&addr) || g.uses[addr as usize] != 1 {
            return None;
        }
        let slot = self.slots.get(&start)?;
        if slot.end != start + width || slot.sites.len() > 16 {
            return None;
        }
        let sources = Sources::build(g, m, caller)?;
        let mut saved = Vec::new();
        let mut seen = HashSet::new();
        for (&at, other) in self.slots.iter().rev() {
            if at == start {
                continue;
            }
            if other.blocked
                || (at < slot.end && other.end > start)
                || !seen.insert(self.preserved(g, other)?)
            {
                return None;
            }
            saved.push((at, other, true));
        }
        if !seen.contains(&30) || uninitialized(g, &saved, &self.pops) != 0 {
            return None;
        }
        let mut has_value = false;
        for &store in &slot.sites {
            let step = &g.steps[store.i];
            let mem = step.ins.memory.as_ref()?;
            if store.i >= site.i
                // Narrow numeric arguments arrive in W registers. Only
                // accept an exact-width store and a matching typed source.
                || !matches!(step.ins.mnemonic.as_str(), "str" | "stur" | "strh" | "sturh" | "strb" | "sturb")
                || mem.writeback
                || mem.index.is_some()
                || mem.base != "sp"
                || layout(&step.ins) != Some((width, 1))
            {
                return None;
            }
            let op = &step.ins.operands[0];
            if matches!(op.as_str(), "wzr" | "xzr") {
                continue;
            }
            if op.as_bytes().first() != Some(&view) {
                return None;
            }
            sources.scalar(m, a, step.read(store.reg(g)?)?, kind, view, None)?;
            has_value = true;
        }
        let mut observed = Slot {
            end: slot.end,
            blocked: false,
            view,
            sites: slot.sites.clone(),
        };
        observed.sites.push(site);
        if !has_value || uninitialized(g, &[(start, &observed, false)], &self.pops) != 0 {
            return None;
        }
        for (_, save, _) in saved {
            for access in &save.sites {
                p.actions
                    .insert((g.steps[access.i].ins.pc, access.n), Action::Drop);
            }
        }
        let local = p.locals;
        p.locals += 1;
        p.typed.insert(local, ty);
        p.silent.insert(addr);
        let dead_zeros = slot.sites.len() > 1
            && missing_definitions::<true>(g, &[(start, &observed, false)], &self.pops) == 0;
        for store in &slot.sites {
            let step = &g.steps[store.i];
            let dead = dead_zeros && matches!(step.ins.operands[0].as_str(), "wzr" | "xzr");
            let action = if dead {
                Action::Drop
            } else if store
                .reg(g)
                .and_then(|r| step.read(r))
                .and_then(|id| sources.inputs.get(id as usize))
                == Some(&kind)
            {
                // A typed entry parameter already has the exact managed
                // type. Keep the copy here, but avoid a redundant cast.
                Action::Save(local)
            } else {
                Action::SaveScalar(local)
            };
            p.actions.insert((step.ins.pc, 0), action);
        }
        p.actions.insert((call.ins.pc, 0), Action::Borrow(local));
        Some(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{helpers::Helper, input::Inputs, usage::Facts};

    #[test]
    fn pair_load_uses_the_selected_ssa_definition_and_view() {
        let mut data = 0x29402668_u32.to_le_bytes().to_vec(); // ldp w8,w9,[x19]
        data.extend(0xd65f03c0_u32.to_le_bytes());
        let g = Graph::build(0x1000, &data, |_| 0, 1).unwrap();
        let s = &g.steps[0];
        let lo = s.written(8).unwrap();
        let hi = s.written(9).unwrap();
        assert_eq!(load_lane(s, lo, 4, b'w'), Some(0));
        assert_eq!(load_lane(s, hi, 4, b'w'), Some(1));
        assert_eq!(load_lane(s, hi, 8, b'w'), None);
        assert_eq!(load_lane(s, lo, 4, b's'), None);
        assert_eq!(load_lane(s, 8, 4, b'w'), None);
    }

    fn box_fixture() -> Inputs {
        let mut elf = crate::native::tests::example();
        elf[0x480..0x48b].copy_from_slice(b"Example.dll");
        elf[0x688..0x690].copy_from_slice(&0x0008_0000_u64.to_le_bytes());
        Inputs {
            elf,
            metadata: crate::metadata::tests::fixture(31, 4),
        }
    }
    fn box_model(data: &Inputs) -> (Model<'_>, usize) {
        let mut m = Model::load(data).unwrap();
        let f = &mut m.md.methods[0];
        f.flags = 16;
        f.generic_container = -1;
        f.return_type = 0;
        f.parameters[0].type_index = 0;
        let mut large = f.clone();
        large.parameters = vec![f.parameters[0].clone(); 8];
        let other = m.md.methods.len();
        m.md.methods.push(large);
        (m, other)
    }

    #[test]
    fn a_metadata_box_requires_an_exact_slot_and_an_unmodified_scalar_lane() {
        let mut data = box_fixture();
        data.elf[0x688..0x690].copy_from_slice(&0x000c_0000_u64.to_le_bytes());
        let (mut m, _) = box_model(&data);
        m.helpers
            .insert(0x109c, Helper::new("il2cpp_value_box", 2, true));
        let prove = |copy, store, fixed, conflict| {
            let words = [
                0xd10083ff, copy, // SUB SP; preserve S0 in V8
                0x34000041, 0xd503201f, // join after a conditional
                0xf9400040, 0x910033e1, // class, address SP+12
                store, 0x94000020, 0x910083ff, 0xd65f03c0,
            ];
            let code = words
                .into_iter()
                .flat_map(u32::to_le_bytes)
                .collect::<Vec<_>>();
            let g = Graph::build(0x1000, &code, |_| 3, 1).unwrap();
            let mut facts = crate::usage::Facts::default();
            let class = g.steps[4].written(0).unwrap();
            facts.classes.insert(class, 0);
            if fixed {
                facts.class_slots.insert(class, 0x8000);
            }
            if conflict {
                facts.default_classes.push((class, None, "Int32"));
            }
            Plan::for_method(
                &g,
                |_| Some(0),
                Some((&m, &Analysis::default())),
                Some(&facts),
                Some(0),
            )
        };
        let copy = 0x4ea01c08;
        let store = 0xbd000fe8;
        let p = prove(copy, store, true, false);
        assert_eq!(p.boxed_arguments.len(), 1);
        assert_eq!(p.action(0x1018, 0), Action::Drop);
        assert!(
            matches!(p.boxed_arguments.get(&0x101c), Some(BoxValue::Parameter(name)) if !name.starts_with("__result_"))
        );
        for p in [
            prove(copy, store, false, false),
            prove(copy, store, true, true),
            prove(copy, 0xb9000fe8, true, false), // integer register
            prove(0x0ea01c08, store, true, false), // only .8B
            prove(0x4ea11c08, store, true, false), // ORR of distinct sources
            prove(0x4ea11c28, store, true, false), // unknown V1 input
        ] {
            assert!(p.boxed_arguments.is_empty());
            assert_eq!(p.action(0x1018, 0), Action::Keep);
        }
    }

    #[test]
    fn a_box_in_the_alignment_gap_cannot_observe_private_saves() {
        let data = box_fixture();
        let (mut m, other) = box_model(&data);
        m.helpers
            .insert(0x1098, Helper::new("il2cpp_value_box", 2, true));
        let prove = |payload, extra, resolved| {
            let bytes = [
                0xf81e0ffe, // str lr,[sp,#-32]!
                0xa9014ff4, // stp x20,x19,[sp,#16]
                payload,    // str w0,[sp,#12]
                0xf9400048, // ldr x8,[x2]
                0xaa0803e0, // mov x0,x8
                0x910033e1, // add x1,sp,#12
                0x94000020, // box
                0xd63f0140, // blr x10
                extra, 0xa9414ff4, // ldp x20,x19,[sp,#16]
                0xf84207fe, // ldr lr,[sp],#32
                0xd65f03c0,
            ]
            .into_iter()
            .flat_map(u32::to_le_bytes)
            .collect::<Vec<_>>();
            let g = Graph::build(0x1000, &bytes, |_| 3, 1).unwrap();
            let mut facts = Facts::default();
            facts
                .default_classes
                .push((g.steps[3].written(8).unwrap(), None, "Int32"));
            let mut a = Analysis::default();
            if let Some(mid) = resolved {
                a.calls.insert(0x101c, mid);
            }
            Plan::for_method(&g, |_| Some(0), Some((&m, &a)), Some(&facts), Some(0))
        };
        let payload = 0xb9000fe0;
        let nop = 0xd503201f;
        let p = prove(payload, nop, Some(0));
        assert_eq!(p.action(0x1008, 0), Action::BoxInput("int"));
        for (pc, lane) in [
            (0x1000, 0),
            (0x1004, 0),
            (0x1004, 1),
            (0x1024, 0),
            (0x1024, 1),
            (0x1028, 0),
        ] {
            assert_eq!(p.action(pc, lane), Action::Drop);
        }
        for rejected in [
            prove(payload, nop, None),
            prove(payload, nop, Some(other)), // hidden MethodInfo on stack
            prove(0xb90007e0, nop, Some(0)),  // partial overwrite of LR
            prove(payload, 0xb94007e1, Some(0)), // application reads saved LR
            prove(payload, 0xf90003ff, Some(0)), // late clobber
        ] {
            assert_eq!(rejected.action(0x1000, 0), Action::Keep);
            assert_eq!(rejected.action(0x1028, 0), Action::Keep);
        }
    }

    #[test]
    fn box_class_copies_require_register_only_calls_and_unshared_x_values() {
        let data = box_fixture();
        let (mut m, other) = box_model(&data);
        m.helpers
            .insert(0x109c, Helper::new("il2cpp_value_box", 2, true));
        let prove = |mov, extra, resolved| {
            let bytes = [
                0xd10083ff, // sub sp,sp,#32
                0xb9000be0, // str w0,[sp,#8]
                0xf9400048, // ldr x8,[x2]
                0xaa0803e9, // mov x9,x8
                extra, mov, 0x910023e1, // add x1,sp,#8
                0x94000020, // box
                0xd63f0140, // blr x10
                0x910083ff, 0xd65f03c0,
            ]
            .into_iter()
            .flat_map(u32::to_le_bytes)
            .collect::<Vec<_>>();
            let g = Graph::build(0x1000, &bytes, |_| 3, 1).unwrap();
            let mut facts = Facts::default();
            facts
                .default_classes
                .push((g.steps[2].written(8).unwrap(), None, "Int32"));
            let mut a = Analysis::default();
            if let Some(mid) = resolved {
                a.calls.insert(0x1020, mid);
            }
            Plan::for_method(&g, |_| Some(0), Some((&m, &a)), Some(&facts), Some(0))
        };
        let mov = 0xaa0903e0;
        let nop = 0xd503201f;
        let p = prove(mov, nop, Some(0));
        assert_eq!(p.action(0x1004, 0), Action::BoxInput("int"));
        assert_eq!(p.boxed_loads.len(), 3);
        assert_eq!(p.boxed_arguments.len(), 1);
        for rejected in [
            prove(mov, nop, None),
            prove(mov, nop, Some(other)), // no register left for hidden argument
            prove(0x2a0903e0, nop, Some(0)), // mov w0,w9
            prove(0x91002120, nop, Some(0)), // add x0,x9,#8
            prove(mov, 0xaa0803ea, Some(0)), // second user of source
            prove(mov, 0xaa0903ea, Some(0)), // second user of copy
        ] {
            assert_eq!(rejected.action(0x1004, 0), Action::Keep);
            assert!(rejected.boxed_arguments.is_empty());
            assert!(rejected.boxed_loads.is_empty());
        }
    }

    #[test]
    fn box_scratch_must_follow_the_hidden_method_argument() {
        let mut elf = crate::native::tests::example();
        elf[0x480..0x48b].copy_from_slice(b"Example.dll");
        elf[0x688..0x690].copy_from_slice(&0x0008_0000_u64.to_le_bytes());
        let data = Inputs {
            elf,
            metadata: crate::metadata::tests::fixture(31, 4),
        };
        let prove = |count| {
            let mut m = Model::load(&data).unwrap();
            let f = &mut m.md.methods[0];
            m.md.types[f.declaring_type as usize].generic_container = -1;
            f.flags = 16;
            f.generic_container = -1;
            f.return_type = 0;
            f.parameters[0].type_index = 0;
            let mut callee = f.clone();
            callee.parameters = vec![f.parameters[0].clone(); count];
            let id = m.md.methods.len();
            m.md.methods.push(callee);
            m.addresses.push(Some(0x4100));
            m.address_map
                .insert(0x4100, crate::model::AddressMethods::Single(id));
            m.helpers
                .insert(0x4090, Helper::new("il2cpp_value_box", 2, true));
            let bytes = [
                0xd10083ff, // sub sp,sp,#32
                0xb9000be0, // str w0,[sp,#8]
                0xf9400040, // ldr x0,[x2]
                0x910023e1, // add x1,sp,#8
                0x94000020, // box
                0x9400003b, // call whose X7 is occupied
                0x910083ff, 0xd65f03c0,
            ]
            .into_iter()
            .flat_map(u32::to_le_bytes)
            .collect::<Vec<_>>();
            let g = Graph::build(0x4000, &bytes, |addr| m.call_mask(addr), 1).unwrap();
            let mut facts = Facts::default();
            facts
                .default_classes
                .push((g.steps[2].written(0).unwrap(), None, "Int32"));
            Plan::for_method(
                &g,
                |addr| (addr == 0x4090).then_some(0),
                Some((&m, &Analysis::default())),
                Some(&facts),
                Some(0),
            )
        };
        assert_eq!(prove(8).action(0x4004, 0), Action::BoxInput("int"));
        assert_eq!(prove(9).action(0x4004, 0), Action::Keep);
    }

    #[test]
    fn only_entry_backed_cycles_are_valid_sources() {
        let nodes = HashSet::from([1, 2, 3]);
        assert!(anchored(&nodes, &[(1, 2), (2, 3), (3, 2)]));
        assert!(!anchored(&nodes, &[(2, 3), (3, 2)]));
        assert!(!anchored(&nodes, &[(1, 2), (3, 3)]));
    }

    #[test]
    fn a_box_join_needs_a_whole_typed_store_on_each_edge() {
        let data = box_fixture();
        let (mut m, _) = box_model(&data);
        m.helpers
            .insert(0x1100, Helper::new("il2cpp_value_box", 2, true));
        let check = |words: [u32; 11], window| {
            let code = words
                .into_iter()
                .flat_map(u32::to_le_bytes)
                .collect::<Vec<_>>();
            let g = Graph::build(0x1000, &code, |pc| if pc == 0x1100 { 3 } else { 0 }, 1).unwrap();
            let mut facts = Facts::default();
            let class = g.steps[6].written(0).unwrap();
            facts.classes.insert(class, 0);
            facts.class_slots.insert(class, 0x700);
            Plan::for_method(
                &g,
                |pc| if pc == 0x1100 { Some(0) } else { window },
                Some((&m, &Analysis::default())),
                Some(&facts),
                Some(0),
            )
        };
        // add sp and a later sub sp change allocation identity,
        // even if both blocks have the same incoming memory version.
        let recycled = check(
            [
                0xd10083ff, 0xb9000be0, 0x910083ff, 0xb4000042, 0xd503201f, 0xd10083ff, 0xf9400260,
                0x910023e1, 0x94000038, 0x910083ff, 0xd65f03c0,
            ],
            Some(0),
        );
        assert!(recycled.boxed_arguments.is_empty());
        let run = |other, after, window| {
            // Save either the input or an explicit zero. A register-only
            // call cannot see this private word, a stack argument can.
            check(
                [
                    0xd10083ff, 0xb4000062, 0xb9000be0, 0x14000002, other, after, 0xf9400260,
                    0x910023e1, 0x94000038, 0x910083ff, 0xd65f03c0,
                ],
                window,
            )
        };
        let zero = 0xb9000bff;
        let nop = 0xd503201f;
        let call = 0x94000080;
        for plan in [run(zero, nop, None), run(zero, call, Some(0))] {
            assert_eq!(plan.boxed_arguments.len(), 1);
            assert_eq!(plan.action(0x1008, 0), Action::BoxInput("int"));
            assert_eq!(plan.action(0x1010, 0), Action::BoxInput("int"));
        }
        for plan in [
            run(nop, nop, None),
            run(0x390023e0, nop, None),
            run(zero, call, None),
            run(zero, call, Some(16)),
        ] {
            assert!(plan.boxed_arguments.is_empty());
        }
    }

    #[test]
    fn reused_box_scratch_needs_a_fresh_typed_definition_for_each_call() {
        let mut elf = crate::native::tests::example();
        elf[0x480..0x48b].copy_from_slice(b"Example.dll");
        elf[0x688..0x690].copy_from_slice(&0x0008_0000_u64.to_le_bytes());
        let data = Inputs {
            elf,
            metadata: crate::metadata::tests::fixture(31, 4),
        };
        let mut m = Model::load(&data).unwrap();
        let f = &mut m.md.methods[0];
        f.flags = 16;
        f.generic_container = -1;
        f.return_type = 0;
        f.parameters[0].type_index = 0;
        m.helpers
            .insert(0x1098, Helper::new("il2cpp_value_box", 2, true));
        let check = |op, store, extra, kind, address| {
            let words = [
                0xd10083ff, 0x2a0003f3, 0xf9400074, 0xf9402680, 0xb9000bf3, 0x910023e1,
                0x94000020, // box saved w19
                op, 0xf9402680, store, extra, // w8 = w19 + 1, same slot
                address, 0x9400001a, 0x910083ff, 0xd65f03c0,
            ];
            let bytes = words
                .into_iter()
                .flat_map(u32::to_le_bytes)
                .collect::<Vec<_>>();
            let g = Graph::build(0x1000, &bytes, |_| 3, 1).unwrap();
            let mut facts = Facts::default();
            for (i, name) in [(3, "Int32"), (8, kind)] {
                facts.default_classes.push((
                    g.steps[i].written(0).unwrap(),
                    g.steps[2].written(20),
                    name,
                ));
            }
            Plan::for_method(
                &g,
                |_| Some(0),
                Some((&m, &Analysis::default())),
                Some(&facts),
                Some(0),
            )
        };
        let pair = |op, store, extra, kind| check(op, store, extra, kind, 0x910023e1);
        let add = 0x11000668;
        let store = 0xb9000be8;
        let nop = 0xd503201f;
        // Invalid numeric provenance for the second input keeps that
        // slot and the shared class table live, but not its neighbor.
        let disjoint = check(0x91000668, 0xb9000fe8, nop, "Int32", 0x910033e1);
        assert_eq!(disjoint.boxed_arguments.len(), 1);
        assert_eq!(disjoint.boxed_loads.len(), 1);
        assert_eq!(disjoint.action(0x1010, 0), Action::BoxInput("int"));
        assert_eq!(disjoint.action(0x1024, 0), Action::Keep);
        // The following STR advances the global MEM id but touches only
        // the adjacent four bytes. The whole version of the box still reaches it.
        let adjacent = pair(add, store, 0xb9000ff3, "Int32");
        assert_eq!(adjacent.boxed_arguments.len(), 2);
        assert_eq!(adjacent.action(0x1028, 0), Action::Keep);
        let p = pair(add, store, nop, "Int32");
        assert_eq!(p.boxed_arguments.len(), 2);
        assert_eq!(p.action(0x1010, 0), Action::BoxInput("int"));
        assert_eq!(p.action(0x1024, 0), Action::BoxInput("int"));
        for rejected in [
            pair(add, nop, nop, "Int32"),
            pair(add, store, nop, "UInt32"),
            pair(add, store, 0xb9400be3, "Int32"),
            pair(add, store, 0xb9000bf3, "Int32"),
            pair(add, 0xf90007e8, nop, "Int32"),
            pair(0x91000668, store, nop, "Int32"),
        ] {
            assert!(rejected.boxed_arguments.is_empty());
            assert!(rejected.boxed_loads.is_empty());
        }
    }

    #[test]
    fn scalar_receiver_can_cross_a_register_only_call_but_never_a_partial_alias() {
        for (name, kind, store) in [
            ("Int32", 8u64, 0xb9000fe0u32),
            ("Int16", 6, 0x79001be0),
            ("Char", 3, 0x79001be0),
            ("Byte", 5, 0x390033e0),
        ] {
            let mut elf = crate::native::tests::example();
            elf[0x480..0x48b].copy_from_slice(b"Example.dll");
            elf[0x688..0x690].copy_from_slice(&(kind << 16).to_le_bytes());
            let data = Inputs {
                elf,
                metadata: crate::metadata::tests::fixture(31, 4),
            };
            let mut m = Model::load(&data).unwrap();
            m.md.images[0].name = "mscorlib.dll".into();
            let d = &mut m.md.types[0];
            d.byval_type = 0;
            d.name = name.into();
            d.namespace = "System".into();
            d.bitfield = 1;
            d.generic_container = -1;
            let f = &mut m.md.methods[0];
            f.name = "GetHashCode".into();
            f.flags = 6;
            f.generic_container = -1;
            f.return_type = 0;
            f.parameters[0].type_index = 0;
            let mut caller = f.clone();
            caller.flags = 16;
            f.parameters.clear();
            let index = m.md.methods.len();
            m.md.methods.push(caller);
            m.addresses[0] = Some(0x4100);
            m.address_map
                .insert(0x4100, crate::model::AddressMethods::Single(0));
            let check = |written, extra, stack, ins, binding| {
                let bytes = [
                    0xd10083ff,
                    0xf9000bfe,
                    store | 31,
                    written,
                    ins,
                    0x910033e0,
                    0x9400003a,
                    extra,
                    0xf9400bfe,
                    0x910083ff,
                    0xd65f03c0,
                ]
                .into_iter()
                .flat_map(u32::to_le_bytes)
                .collect::<Vec<_>>();
                let g = Graph::build(0x4000, &bytes, |pc| u128::from(pc == 0x4100), 1).unwrap();
                let mut scan = Scan::default();
                walk(&g, |block, i, state, e| {
                    scan.observe(
                        &g,
                        Site { block, i, n: 0 },
                        state,
                        e,
                        &|pc| if pc == 0x4100 { Some(0) } else { stack },
                        Some(&m),
                    )
                });
                scan.mark_overlaps();
                let mut p = Plan::default();
                let mut a = Analysis::default();
                if let Some(id) = binding {
                    a.calls.insert(0x4010, id);
                }
                scan.scalar_receiver(&g, &mut p, &m, &a, index);
                if p.action(0x4018, 0) == Action::Borrow(0) {
                    assert_eq!(p.action(0x4008, 0), Action::Drop); // pure zero overwritten before use
                    assert_eq!(p.action(0x400c, 0), Action::Save(0));
                }
                p.action(0x4018, 0)
            };
            let wrong_width = if kind == 8 { 0x79001be0 } else { 0xb9000fe0 };
            let nop = 0xd503201f;
            // A register-only indirect call cannot read this private slot.
            let indirect = |extra, binding| check(store, extra, None, 0xd63f0140, binding);
            let prove = |store, extra, stack| check(store, extra, stack, 0x94000040, None);
            assert_eq!(indirect(nop, Some(index)), Action::Borrow(0));
            assert_eq!(prove(store, nop, Some(0)), Action::Borrow(0));
            for rejected in [
                indirect(nop, None),
                indirect(nop, Some(usize::MAX)),
                indirect(0xb9400fe3, Some(index)),
                indirect(0x79001fe3, Some(index)),
                prove(store, nop, None),
                prove(store, nop, Some(16)),
                prove(store, 0xb9400fe3, Some(0)), // subsequent read
                prove(store, 0x79001fe3, Some(0)), // upper half of the same word
                prove(wrong_width, nop, Some(0)),
            ] {
                assert_eq!(rejected, Action::Keep);
            }
        }
    }
}

#[cfg(test)]
mod definitions {
    use super::*;
    #[test]
    fn initialized_zero_is_dead_only_with_a_full_overwrite_on_every_path() {
        let check = |skip: u32, final_store| {
            let words = [
                0xd10083ff,
                0xb9000fe0,
                0xb9000fff,
                skip,
                final_store,
                0x910033e0,
                0x94000030,
                0x910083ff,
                0xd65f03c0,
            ];
            let bytes = words
                .into_iter()
                .flat_map(u32::to_le_bytes)
                .collect::<Vec<_>>();
            let g = Graph::build(0x4000, &bytes, |_| 1, 1).unwrap();
            let mut scan = Scan::default();
            walk(&g, |block, i, state, e| {
                scan.observe(&g, Site { block, i, n: 0 }, state, e, &|_| Some(0), None)
            });
            let slot = scan.slots.get_mut(&-20).unwrap();
            slot.sites.push(scan.arguments[0].0);
            let slots = [(-20, &*slot, false)];
            assert_eq!(uninitialized(&g, &slots, &scan.pops), 0);
            missing_definitions::<true>(&g, &slots, &scan.pops) == 0
        };
        assert!(check(0xd503201f, 0xb9000fe0));
        assert!(!check(0x34000040, 0xb9000fe0)); // CBZ bypasses the new value
        assert!(!check(0xd503201f, 0xb9000fff)); // a final zero is observable
    }
}
