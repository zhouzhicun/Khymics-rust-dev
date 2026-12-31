//! A local may be reused for several independent boxes. Pair the helper's
//! incoming memory version with one exact store. Every access to that slot
//! must participate in the proof, even across mutually exclusive branches.
use super::*;
use crate::graph::{FLAGS, MEM};

struct Sources<'g> {
    g: &'g Graph,
    writers: Vec<u32>,
    joins: HashMap<Id, &'g crate::graph::Phi>,
    inputs: [u8; 40],
}

impl<'g> Sources<'g> {
    fn build(g: &'g Graph, m: &Model<'_>, caller: usize) -> Option<Self> {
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
                if matches!(t.kind, 8..=13) {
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
    fn scalar(&self, m: &Model<'_>, a: &Analysis, value: Id, kind: u8, view: u8) -> Option<()> {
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
                if step.written(r) != Some(id)
                    || m.return_mask(mid) != 1u128 << r
                    || !typed(md.return_type)
                {
                    return None;
                }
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
            if dst.as_bytes().first() != Some(&view) || step.written(reg(dst)?) != Some(id) {
                return None;
            }
            let op = ins.mnemonic.as_str();
            if matches!(op, "ldr" | "ldur") {
                let mem = ins.memory.as_ref()?;
                let width = if matches!(view, b'w' | b's') { 4 } else { 8 };
                if !mem.base.starts_with('x')
                    || mem.index.is_some()
                    || mem.writeback
                    || layout(ins) != Some((width, 1))
                {
                    return None;
                }
                let field = match a.access(m, step, 0, width)? {
                    crate::infer::Access::Member(root, f) if !a.spilled_values.contains(&root) => f,
                    crate::infer::Access::Static(_, f) => f,
                    crate::infer::Access::Length(_) if matches!(kind, 8 | 10) => continue,
                    _ => return None,
                };
                if !typed(field.ty) {
                    return None;
                }
                continue;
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
            || !self.unbounded.is_empty()
            || self.outgoing_end.is_some()
        {
            return None;
        }
        let mut sources = None;
        let mut claimed = HashSet::new();
        let mut ranges = HashSet::new();
        let mut bases = HashMap::<Id, u32>::new();
        let mut pending = Vec::new();
        for &(site, start) in &self.arguments {
            let (class, addr) = self.box_inputs(g, m, site)?;
            let &(_, base, name) = facts.default_classes.iter().find(|&&(v, ..)| v == class)?;
            let (kind, width, view) = primitive(name)?;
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
                || slot.sites.len() > self.arguments.len()
            {
                return None;
            }
            let store = slot.sites.iter().copied().find(|s| {
                s.block == site.block && s.i < site.i && g.steps[s.i].written(MEM) == Some(memory)
            })?;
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
                sources.as_ref()?.scalar(m, a, value, kind, view)?;
            }
            ranges.insert(start);
            if let Some(v) = base {
                *bases.entry(v).or_default() += 1;
            }
            pending.push((
                step.ins.pc,
                label,
                call.ins.pc,
                call.written(0)?,
                class,
                addr,
            ));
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
        for (pc, ty, call, out, class, addr) in pending {
            p.actions.insert((pc, 0), Action::BoxInput(ty));
            p.silent.insert(addr);
            p.boxed_arguments
                .insert(call, BoxValue::Parameter(format!("__result_{pc:X}")));
            p.reference_loads.insert(out);
            p.boxed_loads.push(class);
        }
        p.boxed_loads.extend(
            bases
                .into_iter()
                .filter_map(|(v, n)| (g.uses[v as usize] == n).then_some(v)),
        );
        Some(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{helpers::Helper, input::Inputs, usage::Facts};

    #[test]
    fn only_entry_backed_cycles_are_valid_sources() {
        let nodes = HashSet::from([1, 2, 3]);
        assert!(anchored(&nodes, &[(1, 2), (2, 3), (3, 2)]));
        assert!(!anchored(&nodes, &[(2, 3), (3, 2)]));
        assert!(!anchored(&nodes, &[(1, 2), (3, 3)]));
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
        let pair = |op, store, extra, kind| {
            let words = [
                0xd10083ff, 0x2a0003f3, 0xf9400074, 0xf9402680, 0xb9000bf3, 0x910023e1,
                0x94000020, // box saved w19
                op, 0xf9402680, store, extra, // w8 = w19 + 1, same slot
                0x910023e1, 0x9400001a, 0x910083ff, 0xd65f03c0,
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
        let add = 0x11000668;
        let store = 0xb9000be8;
        let nop = 0xd503201f;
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
}
