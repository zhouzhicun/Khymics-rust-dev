//! Extra evidence for the ABI save area when application slots break the
//! contiguous prologue pattern. Never promote or silence application data.
use super::*;
use gimli::{CfaRule, Register, RegisterRule};

// A compiler can put an address-taken 4- or 8-byte local in the upper
// half of an aligned save unit. Bound *every* use of its address by the
// callee's ABI, never by a nearby store. Keep the actual local and call.
pub(super) fn argument_bytes(g: &Graph, m: &Model<'_>, site: Site) -> Option<i64> {
    use crate::helpers::libm::Operation;
    let call = &g.steps[site.i];
    let Flow::Call(target) = call.ins.flow else {
        return None;
    };
    call.read(site.n as Reg)?;
    if let Some(h) = m.helpers.get(&target) {
        let math = h.math?;
        let count = match math.op {
            Operation::Split => 1,
            Operation::SinCos => 2,
            _ => return None,
        };
        return (h.args == count && site.n < usize::from(count)).then_some(if math.single {
            4
        } else {
            8
        });
    }
    // An instance call on a core primitive receives the address of that
    // primitive in X0. Reject shared bodies, generics and ref returns.
    let id = m.unique(target)?;
    let f = m.md.methods.get(id)?;
    let d = m.md.types.get(f.declaring_type as usize)?;
    let t = m.info(d.byval_type as u32)?;
    let result = m.info(f.return_type as u32)?;
    if site.n != 0
        || f.flags & 0x10 != 0
        || f.generic_container >= 0
        || d.generic_container >= 0
        || d.bitfield & 3 != 1
        || t.by_ref
        || !matches!(t.kind, 2..=13)
        || t.data != u64::from(f.declaring_type)
        || result.by_ref
        || !matches!(result.kind, 1..=14)
        || !matches!(m.image(id), "mscorlib.dll" | "System.Private.CoreLib.dll")
        || m.addresses[id] != Some(target)
        || !crate::specialize::register_call(m, f)
    {
        return None;
    }
    crate::layout::width(m, t)
}

// A stack address can name an inline value placed in the upper half of
// a save unit. Its extent comes from the actual receiver type or from
// a closed method argument, never from the width of a neighboring store.
pub(super) fn managed_bytes(
    g: &Graph,
    m: &Model<'_>,
    a: &Analysis,
    facts: &crate::usage::Facts,
    site: Site,
) -> Option<i64> {
    let s = &g.steps[site.i];
    let Flow::Call(target) = s.ins.flow else {
        return None;
    };
    s.read(site.n as Reg)?;
    if let Some(h) = m.helpers.get(&target) {
        if h.name != "il2cpp_value_box" || site.n != 1 || h.args != 2 || !h.returns {
            return None;
        }
        // Both fixed metadata slots and verified runtime primitive classes
        // specify the payload extent. Never infer it from a neighboring store.
        let class = s.read(0)?;
        if let Some((_, primitive)) = crate::semantic::Primitive::descriptor(m, facts, class) {
            return Some(primitive.width);
        }
        let t = m.info(*facts.classes.get(&class)? as u32)?;
        if t.by_ref
            || !crate::layout::closed_element(m, t)
            || !matches!(t.kind, 2..=13 | 0x18 | 0x19)
                && !(matches!(t.kind, 0x11 | 0x15)
                    && m.md.types.get(t.definition? as usize)?.bitfield & 1 != 0)
        {
            return None;
        }
        let width = crate::layout::width(m, t)?;
        if t.kind == 0x11
            && matches!(width, 12 | 16 | 24 | 32)
            && crate::layout::complete_value(m, t, width)
        {
            return Some(width);
        }
        return matches!(width, 1 | 2 | 4 | 8).then_some(width);
    }
    let id = m.unique(target)?;
    let f = m.md.methods.get(id)?;
    let d = m.md.types.get(f.declaring_type as usize)?;
    let ret = m.info(f.return_type as u32)?;
    if d.generic_container != -1 && f.generic_container == -1 {
        // A parameterless generic-struct receiver occupies X0 even when
        // the instance is shared. Use only definition-invariant storage:
        // references have a fixed width, unresolved inline VARs fail.
        if site.n == 0
            && f.flags & 0x2410 == 0
            && f.parameters.is_empty()
            && !ret.by_ref
            && d.bitfield & 3 == 1
            && d.bitfield & 0xc00 == 0xc00
            && d.flags & 0x18 == 8
        {
            let t = m.info(d.byval_type as u32)?;
            if !t.by_ref && t.kind == 0x11 && t.definition == Some(f.declaring_type) {
                return crate::layout::width(m, t).filter(|n| matches!(n, 1 | 2 | 4 | 8));
            }
        }
        // A closed reference VAR borrowed by ref occupies one pointer.
        // Reuse the receiver, MethodSpec and complete integer ABI checks.
        return borrow::closed_borrow(g, site, m, a, facts).map(|_| 8);
    }
    // A parameterless instance call can return a small concrete value
    // directly. X0 still names the original receiver at entry. Use the
    // registered unboxed size, never the result width, for that borrow.
    let small_result = || {
        site.n == 0
            && f.flags & 0x2410 == 0
            && f.parameters.is_empty()
            && ret.kind == 0x11
            && ret.definition.is_some_and(|id| {
                m.md.types
                    .get(id as usize)
                    .is_some_and(|ty| ty.generic_container == -1 && ty.bitfield & 0x10003 == 1)
                    && m.boxed_size(id).is_some_and(|n| (17..=24).contains(&n))
            })
    };
    if ret.by_ref
        || !matches!(ret.kind, 1..=14) && m.hfa(f.return_type).is_none() && !small_result()
    {
        return None;
    }
    let instance = usize::from(f.flags & 16 == 0);
    let t = if instance == 1 && site.n == 0 {
        if f.generic_container != -1
            || !f.parameters.is_empty() && !crate::specialize::register_call(m, f)
            || m.addresses[id] != Some(target)
        {
            return None;
        }
        let t = m.info(d.byval_type as u32)?;
        if t.definition != Some(f.declaring_type) {
            return None;
        }
        t
    } else if crate::specialize::register_call(m, f) && m.addresses[id] == Some(target) {
        // For an ordinary direct call the formal's storage is the
        // referent, not the size of the X register carrying its address.
        let ty = m
            .abi_inputs(f)
            .find(|(r, _, _)| usize::from(*r) == site.n)?
            .2;
        let mut t = m.info(ty as u32)?;
        if !t.by_ref {
            return None;
        }
        t.by_ref = false;
        if crate::infer::reference(m, t) && crate::layout::closed_element(m, t) {
            return Some(8);
        }
        if matches!(t.kind, 2..=13 | 0x18 | 0x19) {
            return crate::layout::width(m, t);
        }
        t
    } else {
        // Every managed parameter here is a pointer. The hidden
        // MethodInfo must occupy the next X register, in this block.
        let owner = u32::try_from(f.generic_container).ok()?;
        let c = m.md.generic_containers.get(owner as usize)?;
        let hidden = instance + f.parameters.len();
        if ret.kind != 1
            || hidden >= 8
            || !c.is_method
            || c.owner as usize != id
            || !(1..=32).contains(&c.parameter_count)
            || f.parameters
                .iter()
                .any(|p| !m.info(p.type_index as u32).is_some_and(|t| t.by_ref))
        {
            return None;
        }
        let p = f.parameters.get(site.n.checked_sub(instance)?)?;
        let formal = m.info(p.type_index as u32)?;
        if formal.kind != 0x1e {
            return None;
        }
        let index = u32::try_from(formal.data).ok()?;
        let arg = m.md.generic_parameters.get(index as usize)?;
        if arg.owner != owner || c.parameter_start.checked_add(u32::from(arg.number))? != index {
            return None;
        }
        let steps = &g.steps[g.blocks[site.block].ops.start..site.i];
        let spec = a.local_method_spec(steps, hidden as u8, facts)?;
        if m.native.method_spec(spec)? as usize != id {
            return None;
        }
        let args = m.native.method_arguments(spec, c.parameter_count)?;
        let ptr = args.get(arg.number as usize)?;
        let idx = *m
            .type_ids
            .get_or_init(|| m.native.type_indices())
            .get(ptr)?;
        m.info(idx as u32)?
    };
    aggregate_extent(m, t)
}

fn aggregate_extent(m: &Model<'_>, t: crate::native::TypeInfo) -> Option<i64> {
    let d = m.md.types.get(t.definition? as usize)?;
    // A closed generic type resolves its arguments, not the physical
    // order of an automatic layout or an explicit size override. Only
    // use declaration-order widths for ordinary sequential instances.
    if t.by_ref
        || !matches!(t.kind, 0x11 | 0x15)
        || d.bitfield & 3 != 1
        || t.kind == 0x15 && (d.flags & 0x18 != 8 || d.bitfield & 0xc00 != 0xc00)
        || !crate::layout::closed_element(m, t)
    {
        return None;
    }
    let n = crate::layout::width(m, t)?;
    // Wider aggregate referents can live below the ordinary save area.
    // Their *entire* extent must still miss every unwind slot.
    (matches!(n, 1 | 2 | 4 | 8) || n > 8 && n <= 512 && n % 4 == 0).then_some(n)
}

// The AAPCS64 X8 result pointer covers an indirect aggregate on normal
// return. Only count *fields* in a gapless prefix, not padding or unknown
// generic data. For example, (object, int, int, T) writes the first two
// words even when there is no closed type row for this instantiation.
fn indirect_prefix(m: &Model<'_>, target: u64) -> Option<i64> {
    let id = m.unique(target)?;
    let f = m.md.methods.get(id)?;
    if m.helpers.contains_key(&target)
        || f.generic_container >= 0
        || f.flags & 0x2400 != 0
        || m.outgoing_stack(target) != Some(0)
    {
        return None;
    }
    let ret = m.info(f.return_type as u32)?;
    let def = ret.definition?;
    let d = m.md.types.get(def as usize)?;
    if ret.by_ref
        || !matches!(ret.kind, 0x11 | 0x15)
        || d.bitfield & 3 != 1
        || d.flags & 0x18 != 8
        || crate::layout::pack(d)? != 8
        || d.field_count > 64
    {
        return None;
    }
    let mut prefix = 0;
    let mut non_float = false;
    let mut indirect = false;
    for i in 0..d.field_count {
        let field = m.md.fields.get(d.field_start.checked_add(i)? as usize)?;
        let t = m.info(field.type_index as u32)?;
        if t.attributes & 0x50 != 0 {
            continue;
        }
        if t.by_ref || matches!(t.kind, 0 | 1) {
            return None;
        }
        // A further nonempty field forces the size past two words. Its
        // contents and any alignment before it remain unproven.
        if prefix >= 16 {
            indirect = true;
        }
        if !matches!(t.kind, 2..=13 | 0x18 | 0x19) && !crate::infer::reference(m, t) {
            break;
        }
        let width = crate::layout::width(m, t)?;
        if !matches!(width, 1 | 2 | 4 | 8)
            || prefix % width != 0
            || m.native
                .field_offset(def, i)
                .is_some_and(|x| x != 0 && i64::from(x) != 16 + prefix)
        {
            break;
        }
        non_float |= !matches!(t.kind, 12 | 13);
        prefix += width;
    }
    (indirect && non_float).then_some(prefix)
}

impl Scan {
    pub(super) fn frame_offsets(&self, g: &Graph, m: &Model<'_>) -> Option<[Option<i64>; 20]> {
        let (first, sp) = (self.first_call?, self.call_sp?);
        let calls = g.steps[first..].iter().filter_map(|s| {
            matches!(s.ins.flow, Flow::Call(_) | Flow::CallIndirect).then_some(s.ins.pc)
        });
        m.native.common_frame(g.steps[0].ins.pc, calls, |row| {
            let CfaRule::RegisterAndOffset {
                register: Register(31),
                offset,
            } = row.cfa()
            else {
                return None;
            };
            if offset.checked_neg() != Some(sp) {
                return None;
            }
            Some(std::array::from_fn(|i| {
                // DWARF numbers V8..V15 as 72..79. AAPCS64 requires
                // preservation of only the low 64 bits of each register.
                let r = if i < 12 { 19 + i } else { 72 + i - 12 };
                match row.register(Register(r as u16)) {
                    RegisterRule::Offset(off) => Some(off),
                    _ => None,
                }
            }))
        })
    }

    pub(super) fn unwind_saves(
        &self,
        g: &Graph,
        m: &Model<'_>,
        plan: &mut Plan,
        a: &Analysis,
        facts: Option<&crate::usage::Facts>,
    ) {
        if let Some(offsets) = self.frame_offsets(g, m) {
            self.saved_area(
                g,
                plan,
                &offsets,
                Some(m),
                |t| indirect_prefix(m, t),
                |site| argument_bytes(g, m, site).or_else(|| managed_bytes(g, m, a, facts?, site)),
            );
        }
    }

    // A single fixed allocation followed by one balanced pop makes
    // each caller-relative displacement stable for the whole save area.
    pub(super) fn fixed_frame(&self, g: &Graph) -> bool {
        let [(pop, 0)] = self.pops.as_slice() else {
            return false;
        };
        let entry = g.steps[0].ins.word;
        self.pointer_slots.is_empty()
            && self.returns == 1
            && entry & 0xffc003ff == 0xd10003ff // SUB SP, SP, #imm
            && self.call_sp == Some(-i64::from((entry >> 10) & 4095))
            && g.steps[pop.i].ins.memory.is_none()
            && g.steps.iter().enumerate().skip(1).all(|(i, s)| {
                i == pop.i || s.written(SP).is_none()
            })
    }

    pub(super) fn padded_saves(
        &self,
        g: &Graph,
        m: &Model<'_>,
        a: &Analysis,
        plan: &mut Plan,
        offsets: &[Option<i64>; 20],
        facts: Option<&crate::usage::Facts>,
    ) {
        self.try_area(
            g,
            plan,
            offsets,
            Some(m),
            &|t| indirect_prefix(m, t),
            &|site| argument_bytes(g, m, site).or_else(|| managed_bytes(g, m, a, facts?, site)),
        );
    }

    pub(super) fn saved_area(
        &self,
        g: &Graph,
        plan: &mut Plan,
        offsets: &[Option<i64>; 20],
        model: Option<&Model<'_>>,
        prefix: impl Fn(u64) -> Option<i64>,
        bytes: impl Fn(Site) -> Option<i64>,
    ) {
        if self.returns == 0 {
            self.terminal_pair(g, plan, offsets);
            return;
        }
        if self
            .try_area(g, plan, offsets, model, &prefix, &bytes)
            .is_some()
        {
            return;
        }
        // Even if an escaped pointer can observe a save, it cannot
        // observe a dead, plain reload into the same callee-saved
        // register. Keep the store and LR unless the full proof succeeds.
        self.dead_restores(g, plan, offsets);
        // A pointer may reach a D-register spill or adjacent padding but
        // stay strictly below the GPR saves. Prove the top region separately,
        // rejecting any conflicting unwind rule inside that region.
        let (gpr, simd) = offsets.split_at(12);
        if let Some(&base) = gpr.iter().flatten().min()
            && simd.iter().any(Option::is_some)
            && simd.iter().flatten().all(|&d| d % 8 == 0 && d < base)
        {
            self.try_area(g, plan, gpr, model, &prefix, &bytes);
        }
    }

    pub(super) fn dead_restores(&self, g: &Graph, plan: &mut Plan, offsets: &[Option<i64>; 20]) {
        let Some(sp) = self.call_sp.filter(|sp| *sp < 0 && *sp % 16 == 0) else {
            return;
        };
        let Some(link) = offsets[11] else {
            return;
        };
        let mut slots = Vec::new();
        for (idx, off) in offsets.iter().enumerate() {
            let Some(start) = *off else {
                continue;
            };
            let reg = if idx < 12 { 19 + idx } else { 40 + idx - 12 };
            if start % 8 != 0 || !(sp..0).contains(&start) || offsets[..idx].contains(off) {
                return;
            }
            let Some(slot) = self.slots.get(&start) else {
                return;
            };
            if slot.blocked || slot.end != start + 8 || self.preserved(g, slot) != Some(reg as u8) {
                return;
            }
            slots.push((start, slot, true));
        }
        slots.sort_unstable_by_key(|&(p, _, _)| std::cmp::Reverse(p));
        if slots.len() < 2 || uninitialized(g, &slots, &self.pops) != 0 {
            return;
        }
        for (start, slot, _) in slots {
            if start == link {
                continue;
            }
            for site in &slot.sites[1..] {
                let step = &g.steps[site.i];
                if step
                    .ins
                    .memory
                    .as_ref()
                    .is_some_and(|m| m.base == "sp" && !m.writeback && m.index.is_none())
                {
                    plan.actions.insert((step.ins.pc, site.n), Action::Drop);
                }
            }
        }
    }

    // A single-block throw may save a nonvolatile register next to LR
    // without restoring either. Keep the same no-escape and outgoing
    // argument checks as for an unread LR. Require the unwind row to
    // identify both words at every call, including the terminating call.
    fn terminal_pair(&self, g: &Graph, plan: &mut Plan, offsets: &[Option<i64>; 20]) {
        if g.blocks.len() != 1
            || self.slots.len() != 2
            || self.call_sp != Some(-16)
            || !self.arguments.is_empty()
            || !self.pointer_slots.is_empty()
            || self.outgoing_end.is_some()
            || !self.unbounded.is_empty()
            || offsets[11] != Some(-16)
        {
            return;
        }
        let sole = |start| {
            let slot = self.slots.get(&start)?;
            let [site] = slot.sites.as_slice() else {
                return None;
            };
            (!slot.blocked && site.i == 0).then_some(*site)
        };
        let first = &g.steps[0];
        if first.ins.mnemonic == "stp"
            && first
                .ins
                .memory
                .as_ref()
                .is_some_and(|mem| mem.writeback && !mem.post_index && mem.offset == -16)
            && layout(&first.ins) == Some((8, 2))
            && sole(-16).is_some_and(|s| s.unread_link_save(g))
            && let Some(r @ 19..=29) = sole(-8).and_then(|s| s.reg(g))
            && first.read(r) == Some(Id::from(r))
            && offsets[(r - 19) as usize] == Some(-8)
        {
            plan.actions.insert((first.ins.pc, 1), Action::Drop);
        }
    }

    // SSA does not include hidden call arguments, and RET alone need not
    // clobber X0. Require the actual register to be overwritten, or dead
    // through the method return, on every path. Bound the search and
    // reject indirect control transfers and unresolved exits.
    fn retired(g: &Graph, block: usize, first: usize, r: Reg, model: Option<&Model<'_>>) -> bool {
        let mut pending = vec![(block, first)];
        let mut seen = HashSet::new();
        let mut budget = 160;
        'walk: while let Some((block, from)) = pending.pop() {
            if !seen.insert((block, from)) {
                continue;
            }
            let b = &g.blocks[block];
            for step in &g.steps[from..b.ops.end] {
                // On a cold terminal edge a known runtime throw does not
                // consume the indirect-result register, nor can it return.
                if r == 8
                    && b.edges.is_empty()
                    && step.ins.pc == g.steps[b.ops.end - 1].ins.pc
                    && let Flow::Call(t) = step.ins.flow
                    && step.read(8).is_none()
                    && model.is_some_and(|m| m.helpers.get(&t).is_some_and(|h| h.noreturn()))
                {
                    continue 'walk;
                }
                if budget == 0
                    || step.read(r).is_some()
                    || matches!(
                        step.ins.flow,
                        Flow::Call(_) | Flow::CallIndirect | Flow::JumpIndirect
                    )
                    || step.ins.mnemonic == ".word"
                {
                    return false;
                }
                budget -= 1;
                if step.written(r).is_some() || step.ins.flow == Flow::Return {
                    continue 'walk;
                }
            }
            if b.edges.is_empty() {
                return false;
            }
            for target in &b.edges {
                let Some(&next) = g.index.get(target) else {
                    return false;
                };
                pending.push((next, g.blocks[next].ops.start));
            }
        }
        true
    }

    // A compiler may reload a private pointer just to read a scalar or
    // call an empty function. Keep all of those operations. Only relax
    // the veto on removal of *other*, disjoint unwind-backed spills.
    fn private_read(
        g: &Graph,
        site: Site,
        payload: Option<(i64, i64)>,
        model: Option<&Model<'_>>,
    ) -> bool {
        let Some(r) = site.reg(g).filter(|r| *r < 30) else {
            return false;
        };
        let op = &g.steps[site.i];
        if !op.ins.operands[site.n].starts_with('x')
            || op
                .ins
                .memory
                .as_ref()
                .is_none_or(|m| m.writeback || m.base != "sp")
        {
            return false;
        }
        let Some(id) = op.written(r) else {
            return false;
        };
        if g.uses[id as usize] != 1 {
            return false;
        }
        let end = g.blocks[site.block].ops.end.min(site.i + 9);
        for i in site.i + 1..end {
            let s = &g.steps[i];
            if s.read(r) == Some(id) {
                if r == 0
                    && let Flow::Call(target) = s.ins.flow
                    && let Some(m) = model
                {
                    return m.unique(target).is_some()
                        && !m.helpers.contains_key(&target)
                        && m.native.bytes_at(target, 4) == Some(&0xd65f03c0u32.to_le_bytes()[..])
                        && Self::retired(g, site.block, i + 1, r, model);
                }
                let width = match s.ins.word & !0x3ff {
                    0xf9400000 => 8,
                    0xb9400000 => 4,
                    0x79400000 => 2,
                    0x39400000 => 1,
                    _ => return false,
                };
                return payload.is_some_and(|(ptr, base)| ptr % width == 0 && ptr <= base - width)
                    && (s.ins.word >> 5) & 31 == u32::from(r)
                    && (s.written(r).is_some() || Self::retired(g, site.block, i + 1, r, model));
            }
            if s.ins.flow != Flow::Next
                || s.ins.mnemonic == ".word"
                || s.written(SP).is_some()
                || s.written(crate::graph::MEM).is_some()
            {
                return false;
            }
        }
        false
    }

    // A temporary can reuse storage that was previously read as an
    // overlapping aggregate. Keep every application operation. Only the
    // unwind-backed save area may be elided. A read of a live pointer
    // needs a complete disjoint-use proof; partial observations still fail.
    fn isolated_copy(
        &self,
        g: &Graph,
        (p, ptr, store): (i64, i64, Site),
        base: i64,
        model: Option<&Model<'_>>,
        prefix: &impl Fn(u64) -> Option<i64>,
    ) -> Option<()> {
        if self.pointer_slots.len() > 32 || self.outgoing_end.is_some_and(|end| end > p) {
            return None;
        }
        // layout() has at most 16 bytes per component. Both components
        // of a pair have their own start in the map. Check the actual
        // transfer width, not the union of a slot's overlapping views.
        // The first overlapping read or complete overwrite decides each
        // path. Unknown or partial writes cannot retire the old pointer.
        // Start inside the store block, then use whole-block effects for
        // successors (including any loop back through the store block).
        let full = self.arguments.iter().all(|(_, a)| *a >= p + 8)
            && self
                .slots
                .range(p.saturating_sub(15)..p + 8)
                .all(|(&start, slot)| {
                    slot.sites.iter().all(|s| {
                        s.load(g)
                            || layout(&g.steps[s.i].ins).is_some_and(|(width, _)| {
                                let end = start + width;
                                end <= p || start <= p && end >= p + 8
                            })
                    })
                });
        let mut effects = HashMap::new();
        let mut tail = (usize::MAX, true);
        let mut record = |site: Site, kills: bool| {
            let event = (site.i, kills);
            let first = effects.entry(site.block).or_insert(event);
            *first = (*first).min(event);
            if site.block == store.block && site.i > store.i {
                tail = tail.min(event);
            }
        };
        for (&start, slot) in self.slots.range(p.saturating_sub(15)..p + 8) {
            if slot.end <= p {
                continue;
            }
            for &site in &slot.sites {
                let (width, _) = layout(&g.steps[site.i].ins)?;
                let end = start + width;
                if end <= p {
                    continue;
                }
                let kills = !site.load(g);
                if kills && !(start <= p && end >= p + 8) {
                    continue;
                }
                if !kills
                    && start == p
                    && width == 8
                    && Self::private_read(g, site, full.then_some((ptr, base)), model)
                {
                    continue;
                }
                record(site, kills);
            }
        }
        // A call can be the first full overwrite along a backedge,
        // including a path which re-enters the store's own block. Do
        // not propagate a call's ordinary result into an exceptional exit.
        for &(site, start) in &self.arguments {
            if site.n != 8 || start > p || start % 8 != 0 {
                continue;
            }
            let Flow::Call(target) = g.steps[site.i].ins.flow else {
                continue;
            };
            if let Some(end) = prefix(target).and_then(|n| start.checked_add(n))
                && (p + 8..=base).contains(&end)
            {
                record(site, true);
            }
        }
        if tail.0 != usize::MAX {
            return tail.1.then_some(());
        }
        if effects.values().all(|&(_, kill)| kill) {
            return Some(());
        }
        // Start from the successors so that an earlier read in the same
        // block is rejected precisely when a backedge can reach it.
        let mut seen = vec![false; g.blocks.len()];
        let mut pending = vec![store.block];
        while let Some(b) = pending.pop() {
            for pc in &g.blocks[b].edges {
                let Some(&next) = g.index.get(pc) else {
                    continue;
                };
                if let Some(&(_, kill)) = effects.get(&next) {
                    if kill {
                        continue;
                    }
                    return None;
                }
                if !std::mem::replace(&mut seen[next], true) {
                    pending.push(next);
                }
            }
        }
        Some(())
    }

    // A concrete one-word argument (such as an enum) can make the
    // coarse outgoing window unknown. Recheck the complete ABI including
    // the trailing MethodInfo. This proves only that the save area starts
    // above all outgoing arguments, never that a local can be promoted.
    fn register_window(&self, g: &Graph, model: Option<&Model<'_>>) -> bool {
        self.unbounded.iter().all(|&i| {
            let (Some(m), Flow::Call(t)) = (model, g.steps[i].ins.flow) else {
                return false;
            };
            m.unique(t).is_some_and(|id| {
                m.addresses[id] == Some(t) && crate::specialize::register_call(m, &m.md.methods[id])
            })
        })
    }

    fn try_area(
        &self,
        g: &Graph,
        plan: &mut Plan,
        offsets: &[Option<i64>],
        model: Option<&Model<'_>>,
        prefix: &impl Fn(u64) -> Option<i64>,
        bytes: &impl Fn(Site) -> Option<i64>,
    ) -> Option<()> {
        // An AAPCS caller reserves its live save area across each call.
        // The unwind row must agree with every entry save and terminal
        // restore. The save area can start at SP only with a proven
        // zero-size outgoing window. In either case,
        // never use this proof for a slot containing an application value.
        let base = *offsets.iter().flatten().min()?;
        if offsets[11].is_none()
            || !(-160..0).contains(&base)
            || base % 16 != 0
            || !self.call_sp.is_some_and(|sp| {
                sp % 16 == 0 && (sp < base || sp == base && self.register_window(g, model))
            })
            || self.outgoing_end.is_some_and(|end| end > base)
        {
            return None;
        }
        if self.highest_escape.is_some_and(|a| a >= base) {
            // Only the upper half of a genuine single-register allocation
            // may contain a payload. The complete CFI sequence, padding and
            // save/restore pairs are checked below before committing.
            if !self.pointer_slots.is_empty() || self.arguments.is_empty() {
                return None;
            }
            for &(site, p) in &self.arguments {
                let n = bytes(site)?;
                let end = p.checked_add(n)?;
                if n <= 0
                    || p % n.min(8) != 0
                    || end > 0
                    || offsets
                        .iter()
                        .flatten()
                        .any(|&off| p < off.saturating_add(8) && off < end)
                {
                    return None;
                }
            }
        }
        let mut copied = HashSet::new();
        for &(p, ptr, store) in &self.pointer_slots {
            let slot = self.slots.get(&p)?;
            if ptr >= base || slot.end > base || p % 8 != 0 {
                return None;
            }
            if slot.blocked || slot.sites.iter().any(|s| s.load(g)) {
                self.isolated_copy(g, (p, ptr, store), base, model, prefix)?;
            }
            copied.insert(p);
        }
        if self
            .pointer_slots
            .iter()
            .any(|&(_, a, _)| copied.contains(&(a & !7)))
        {
            return None;
        }
        if !copied.is_empty()
            && self
                .arguments
                .iter()
                .any(|&(_, a)| copied.contains(&(a & !7)))
        {
            return None;
        }
        let mut saves = Vec::new();
        for (i, offset) in offsets.iter().enumerate() {
            let Some(&start) = offset.as_ref() else {
                continue;
            };
            let slot = self.slots.get(&start)?;
            let r = if i < 12 { 19 + i } else { 40 + i - 12 };
            if start % 8 != 0
                || slot.end != start + 8
                || slot.blocked
                || slot.sites.len() < 2
                || self.preserved(g, slot) != Some(r as u8)
            {
                return None;
            }
            saves.push((start, slot, true));
        }
        // The lifetime pass consumes descending addresses.
        saves.sort_unstable_by_key(|&(start, _, _)| std::cmp::Reverse(start));
        // In a one-unit frame STP may save LR alongside an application
        // argument. Require an exact push and pop, no outgoing stack
        // window and bounded uses of the upper word (checked above).
        // Only the LR lane belongs to the unwind record.
        if let [(-16, slot, _)] = saves.as_slice() {
            let [save, restore] = slot.sites.as_slice() else {
                return None;
            };
            let push = &g.steps[save.i].ins;
            let pop = &g.steps[restore.i].ins;
            if g.blocks.len() != 1
                || self.call_sp != Some(-16)
                || save.i != 0
                || save.n != 0
                || push.word & !0x7c00 != 0xa9bf03fe
                || pop.word != 0xf84107fe
                || !self.unbounded.is_empty()
                || self.outgoing_end.is_some()
                || self.arguments.is_empty()
                || self.arguments.iter().any(|&(_, a)| !(-8..0).contains(&a))
                || !self.pointer_slots.is_empty()
            {
                return None;
            }
        } else {
            // A lone GPR or D-register spill may leave the high half of a
            // 16-byte allocation for an application slot. Never retire the gap.
            let mut boundary = 0;
            for &(start, slot, _) in &saves {
                if slot.end != boundary {
                    if start % 16 != 0
                        || slot.end + 8 != boundary
                        || !slot
                            .sites
                            .iter()
                            .all(|s| layout(&g.steps[s.i].ins) == Some((8, 1)))
                    {
                        return None;
                    }
                    // An unpaired integer spill below LR is a second anchor.
                    // Do not infer it across a split allocation, an escaped
                    // pointer copy, or multiple epilogues.
                    if Some(start) != offsets[11]
                        && slot.view == b'x'
                        && (start > offsets[11]? || !self.fixed_frame(g))
                    {
                        return None;
                    }
                }
                boundary = start;
            }
        }
        if uninitialized(g, &saves, &self.pops) != 0 {
            return None;
        }
        for (_, slot, _) in saves {
            for site in &slot.sites {
                plan.actions
                    .insert((g.steps[site.i].ins.pc, site.n), Action::Drop);
            }
        }
        Some(())
    }
}

#[cfg(test)]
#[test]
fn method_spec_extent_is_tied_to_the_call_and_method_variable() {
    use crate::{
        input::Inputs,
        metadata::{GenericContainer, GenericParameter},
        model::AddressMethods,
        usage::Facts,
    };
    let mut elf = crate::native::tests::example();
    elf[0x480..0x48b].copy_from_slice(b"Example.dll");
    let mut put = |i: usize, v: u64| elf[i..i + 8].copy_from_slice(&v.to_le_bytes());
    put(0x640, 0xffff_ffff_0000_0000);
    put(0x688, 0x80110000);
    put(0x698, 0x10000);
    put(0x6a0, 0);
    put(0x6a8, 0x201e0000); // ref MVAR(0)
    put(0x6e0, 24);
    let data = Inputs {
        elf,
        metadata: crate::metadata::tests::fixture(31, 4),
    };
    let mut m = Model::load(&data).unwrap();
    m.md.types[0].bitfield = 1;
    m.md.types[0].byval_type = 0;
    m.md.types[0].generic_container = -1;
    m.md.methods[0].return_type = 1;
    m.md.methods[0].parameters[0].type_index = 2;
    m.md.methods[0].flags = 6;
    m.md.methods[0].generic_container = 0;
    m.md.generic_containers = vec![GenericContainer {
        owner: 0,
        is_method: true,
        parameter_start: 0,
        parameter_count: 1,
    }];
    m.md.generic_parameters = vec![GenericParameter {
        owner: 0,
        name: "T".into(),
        constraint_start: 0,
        constraint_count: 0,
        number: 0,
        flags: 0,
    }];
    m.address_map.insert(0x1100, AddressMethods::Single(0));
    let extent = |m: &Model<'_>, word: u32, spec: Option<u32>| {
        // ldr x2,[x0]; ...; bl 0x1100; ret
        let bytes = [0xf9400002u32, word, 0x9400003e, 0xd65f03c0]
            .into_iter()
            .flat_map(u32::to_le_bytes)
            .collect::<Vec<_>>();
        let g = Graph::build(0x1000, &bytes, |_| 3, 0).unwrap();
        let mut facts = Facts::default();
        if let Some(spec) = spec {
            facts.specs.insert(g.steps[0].written(2).unwrap(), spec);
        }
        let block = g.blocks.iter().position(|b| b.ops.contains(&2)).unwrap();
        managed_bytes(
            &g,
            m,
            &Analysis::default(),
            &facts,
            Site { block, i: 2, n: 1 },
        )
    };
    let nop = 0xd503201f;
    assert_eq!(extent(&m, nop, Some(0)), Some(8));
    assert_eq!(extent(&m, nop, None), None);
    assert_eq!(extent(&m, nop, Some(1)), None);
    for w in [0xaa0003e2, 0x94000320, 0xb4000020] {
        // overwrite, call, block edge
        assert_eq!(extent(&m, w, Some(0)), None);
    }
    m.md.generic_parameters[0].number = 1;
    assert_eq!(extent(&m, nop, Some(0)), None);
    m.md.generic_parameters[0].number = 0;
    m.md.generic_parameters[0].owner = 1;
    assert_eq!(extent(&m, nop, Some(0)), None);
    m.md.generic_parameters[0].owner = 0;
    m.md.generic_containers[0].owner = 1;
    assert_eq!(extent(&m, nop, Some(0)), None);
    m.md.generic_containers[0].owner = 0;
    m.md.methods.push(m.md.methods[0].clone());
    m.md.generic_containers[0].owner = 1;
    m.address_map.insert(0x1100, AddressMethods::Single(1));
    assert_eq!(extent(&m, nop, Some(0)), None);
}

#[cfg(test)]
#[test]
fn indirect_result_needs_a_non_hfa_payload_without_prefix_padding() {
    use crate::{input::Inputs, metadata::FieldDef, model::AddressMethods};
    let make = |kind: u64, offset: u64| {
        let mut elf = crate::native::tests::example();
        elf[0x480..0x48b].copy_from_slice(b"Example.dll");
        let mut put = |i: usize, v: u64| elf[i..i + 8].copy_from_slice(&v.to_le_bytes());
        put(0x688, 0x8011_0000); // value type
        put(0x698, kind << 16); // first and second
        put(0x6a8, 0x0008_0000); // int
        put(0x6b8, 0x0013_0000); // unknown generic argument
        put(0x6f0, 16 | (offset << 32));
        Inputs {
            elf,
            metadata: crate::metadata::tests::fixture(31, 4),
        }
    };
    fn model(data: &Inputs) -> Model<'_> {
        let mut m = Model::load(data).unwrap();
        let d = &mut m.md.types[0];
        d.bitfield = 1;
        d.flags = 8;
        d.generic_container = -1;
        d.field_count = 3;
        d.field_start = 0;
        m.md.fields = [1, 1, 3]
            .into_iter()
            .map(|type_index| FieldDef {
                name: Default::default(),
                type_index,
                token: 0,
            })
            .collect();
        let f = &mut m.md.methods[0];
        f.return_type = 0;
        f.flags = 0x10;
        f.generic_container = -1;
        f.parameters.clear();
        m.address_map.insert(0x1000, AddressMethods::Single(0));
        m
    }
    let data = make(10, 24);
    let mut m = model(&data);
    assert_eq!(indirect_prefix(&m, 0x1000), Some(16));
    assert_eq!(indirect_prefix(&m, 0x1004), None);
    m.md.types[0].field_count = 2;
    assert_eq!(indirect_prefix(&m, 0x1000), None);
    m.md.types[0].field_count = 3;
    m.md.types[0].flags = 16;
    assert_eq!(indirect_prefix(&m, 0x1000), None);
    assert_eq!(indirect_prefix(&model(&make(10, 32)), 0x1000), None);
    assert_eq!(indirect_prefix(&model(&make(13, 24)), 0x1000), None);
}

#[cfg(test)]
#[test]
fn a_noop_receiver_must_be_dead_even_after_its_call() {
    use crate::{input::Inputs, model::AddressMethods};
    const RET: u32 = 0xd65f03c0;
    const NOP: u32 = 0xd503201f;
    let accepted = |word: u32, after: u32| {
        let mut elf = crate::native::tests::example();
        elf[0x480..0x48b].copy_from_slice(b"Example.dll");
        elf[0x100..0x104].copy_from_slice(&word.to_le_bytes());
        let data = Inputs {
            elf,
            metadata: crate::metadata::tests::fixture(31, 4),
        };
        let mut m = Model::load(&data).unwrap();
        m.address_map.insert(0x4100, AddressMethods::Single(0));
        let bytes = [0xf94007e0, 0x9400003f, after, RET]
            .into_iter()
            .flat_map(u32::to_le_bytes)
            .collect::<Vec<_>>();
        let g = Graph::build(0x4000, &bytes, |_| 1, 0).unwrap();
        Scan::private_read(
            &g,
            Site {
                block: 0,
                i: 0,
                n: 0,
            },
            None,
            Some(&m),
        )
    };
    assert!(accepted(RET, NOP));
    assert!(!accepted(NOP, NOP));
    assert!(!accepted(RET, 0xaa0003e2)); // mov x2,x0
    assert!(!accepted(RET, 0x9400003e)); // another call
}

#[cfg(test)]
#[test]
fn a_throw_must_be_terminal_and_must_not_consume_the_hidden_result() {
    use crate::{helpers::Helper, input::Inputs};
    let mut elf = crate::native::tests::example();
    elf[0x480..0x48b].copy_from_slice(b"Example.dll");
    let data = Inputs {
        elf,
        metadata: crate::metadata::tests::fixture(31, 4),
    };
    let mut model = Model::load(&data).unwrap();
    let accepted = |m: &Model, terminal: bool, args: u128| {
        let bytes = [0xf94007e8u32, 0xf9400103, 0x9400003e, 0xd65f03c0]
            .into_iter()
            .flat_map(u32::to_le_bytes)
            .collect::<Vec<_>>();
        let g =
            Graph::build_with_islands(0x4000, &bytes, |_| args, 0, |_| terminal, |_| None).unwrap();
        Scan::private_read(
            &g,
            Site {
                block: 0,
                i: 0,
                n: 0,
            },
            Some((-64, -32)),
            Some(m),
        )
    };
    assert!(!accepted(&model, true, 0));
    model.helpers.insert(
        0x4100,
        Helper::new("il2cpp_codegen_throw_null_reference_exception", 0, false),
    );
    assert!(accepted(&model, true, 0));
    assert!(!accepted(&model, false, 0));
    assert!(!accepted(&model, true, 1 << 8));
}

#[cfg(test)]
#[test]
fn runtime_box_extent_uses_only_the_class_of_the_actual_call() {
    use crate::{helpers::Helper, input::Inputs, usage::Facts};
    let mut elf = crate::native::tests::example();
    elf[0x480..0x48b].copy_from_slice(b"Example.dll");
    let data = Inputs {
        elf,
        metadata: crate::metadata::tests::fixture(31, 4),
    };
    let mut m = Model::load(&data).unwrap();
    m.helpers
        .insert(0x1100, Helper::new("il2cpp_value_box", 2, true));
    // An adjacent one-byte store provides no upper bound for the box.
    let bytes = [0xf9400040u32, 0x390023e3, 0x9400003e, 0xd65f03c0]
        .into_iter()
        .flat_map(u32::to_le_bytes)
        .collect::<Vec<_>>();
    let g = Graph::build(0x1000, &bytes, |_| 3, 1).unwrap();
    let class = g.steps[0].written(0).unwrap();
    let extent = |id, name, n| {
        let mut facts = Facts::default();
        facts.default_classes.push((id, None, name));
        managed_bytes(
            &g,
            &m,
            &Analysis::default(),
            &facts,
            Site { block: 0, i: 2, n },
        )
    };
    for (name, size) in [("Byte", 1), ("Char", 2), ("UInt32", 4), ("Double", 8)] {
        assert_eq!(extent(class, name, 1), Some(size));
    }
    assert_eq!(extent(class, "Object", 1), None);
    assert_eq!(extent(class, "Byte", 0), None);
    assert_eq!(extent(2, "Byte", 1), None);
}

#[cfg(test)]
#[test]
fn closed_type_alone_does_not_prove_storage_order() {
    use crate::{
        input::Inputs,
        metadata::{FieldDef, GenericContainer, GenericParameter},
    };
    let mut elf = crate::native::tests::example();
    elf[0x480..0x48b].copy_from_slice(b"Example.dll");
    // Header<T> { int tag; T payload; }, T=Int32. No instance offsets.
    for (at, n) in [
        (0x688, 0x8011_0000u64),
        (0x698, 0x0008_0000),
        (0x6a8, 0x8015_0000),
        (0x6b0, 0),
        (0x6b8, 0x0013_0000),
        (0x6d0, 0x680),
        (0x6d8, 0x660),
        (0x670, 0x690),
        (0x6f0, 0),
    ] {
        elf[at..at + 8].copy_from_slice(&n.to_le_bytes());
    }
    let data = Inputs {
        elf,
        metadata: crate::metadata::tests::fixture(31, 4),
    };
    let mut m = Model::load(&data).unwrap();
    let d = &mut m.md.types[0];
    d.byval_type = 0;
    d.bitfield = 0xc01;
    d.generic_container = 0;
    d.field_count = 2;
    d.flags = 8;
    m.md.generic_containers = vec![GenericContainer {
        owner: 0,
        is_method: false,
        parameter_start: 0,
        parameter_count: 1,
    }];
    m.md.generic_parameters = vec![GenericParameter {
        owner: 0,
        name: "T".into(),
        constraint_start: 0,
        constraint_count: 0,
        number: 0,
        flags: 0,
    }];
    m.md.fields = [1, 3]
        .into_iter()
        .map(|type_index| FieldDef {
            name: Default::default(),
            type_index,
            token: 0,
        })
        .collect();
    let t = m.info(2).unwrap();
    assert_eq!(aggregate_extent(&m, t), Some(8));
    m.md.types[0].flags = 0; // AutoLayout: a declaration-order estimate is not proof.
    assert_eq!(crate::layout::width(&m, t), Some(8));
    assert_eq!(aggregate_extent(&m, t), None);
    m.md.types[0].flags = 8;
    m.md.types[0].bitfield = 1; // Custom packing/size can override the computed width.
    assert_eq!(aggregate_extent(&m, t), None);
}

#[cfg(test)]
#[test]
fn a_register_result_does_not_enlarge_the_receiver_or_the_stack_window() {
    const PC: u64 = 0x1000;
    use crate::{input::Inputs, model::AddressMethods, usage::Facts};
    use Action::{Drop, Keep};
    // The caller passes an 8-byte value in the gap above LR by address.
    // Its result is a value, not a pointer to that gap.
    let make = |bits: u64, size: u64| {
        let mut elf = crate::native::tests::example();
        elf[0x480..0x48b].copy_from_slice(b"Example.dll");
        for (at, word) in [
            (0x688, 0x8011_0000u64),
            (0x690, 0),
            (0x698, bits),
            (0x6e0, size),
        ] {
            elf[at..at + 8].copy_from_slice(&word.to_le_bytes());
        }
        Inputs {
            elf,
            metadata: crate::metadata::tests::fixture(31, 4),
        }
    };
    let code = [
        0xd10083ffu32,
        0xf90003fe,
        0xa9014ff4,
        0x910023e0,
        0x9400003c,
        0xa9414ff4,
        0xf94003fe,
        0x910083ff,
        0xd65f03c0,
    ];
    let bytes = code
        .into_iter()
        .flat_map(u32::to_le_bytes)
        .collect::<Vec<_>>();
    let g = Graph::build(PC, &bytes, |_| 1, 0).unwrap();
    let run = |data: &Inputs, addr: Option<u64>, outgoing: Option<u64>| {
        let mut m = Model::load(data).unwrap();
        m.md.types[0].bitfield = 1;
        m.md.types[0].byval_type = 0;
        m.md.types[0].generic_container = -1;
        m.md.methods[0].flags = 6;
        m.md.methods[0].generic_container = -1;
        m.md.methods[0].parameters.clear();
        m.md.methods[0].return_type = 1;
        m.addresses[0] = addr;
        m.address_map.insert(0x1100, AddressMethods::Single(0));
        let mut scan = Scan::default();
        walk(&g, |block, i, s, e| {
            scan.observe(&g, Site { block, i, n: 0 }, s, e, &|_| outgoing, Some(&m))
        });
        scan.mark_overlaps();
        let mut row = [None; 20];
        row[0] = Some(-8);
        row[1] = Some(-16);
        row[11] = Some(-32);
        let mut p = Plan::default();
        scan.saved_area(
            &g,
            &mut p,
            &row,
            Some(&m),
            |_| None,
            |site| managed_bytes(&g, &m, &Analysis::default(), &Facts::default(), site),
        );
        p.action(PC + 4, 0)
    };
    let direct = Some(0x1100);
    assert_eq!(run(&make(0x80000, 24), None, None), Keep);
    let value = make(0x8011_0000, 24);
    assert_eq!(run(&value, direct, Some(0)), Drop);
    assert_eq!(run(&value, direct, Some(8)), Keep);
    assert_eq!(run(&value, None, Some(0)), Keep);
    assert_eq!(run(&make(0xa011_0000, 24), direct, Some(0)), Keep);
    assert_eq!(run(&make(0x8011_0000, 32), direct, Some(0)), Keep);
    assert_eq!(run(&make(0x80000, 24), direct, None), Drop);
}
