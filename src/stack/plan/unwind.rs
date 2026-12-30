//! Extra evidence for the ABI save area when application slots break the
//! contiguous prologue pattern. Never promote or silence application data.
use super::*;
use gimli::{CfaRule, Register, RegisterRule};

// A compiler can put an address-taken 4- or 8-byte local in the upper
// half of an aligned save unit. Bound *every* use of its address by the
// callee's ABI, never by a nearby store. Keep the actual local and call.
fn argument_bytes(g: &Graph, m: &Model<'_>, site: Site) -> Option<i64> {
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

impl Scan {
    pub(super) fn unwind_saves(&self, g: &Graph, m: &Model<'_>, plan: &mut Plan) {
        let (Some(first), Some(sp)) = (self.first_call, self.call_sp) else {
            return;
        };
        let calls = g.steps[first..].iter().filter_map(|s| {
            matches!(s.ins.flow, Flow::Call(_) | Flow::CallIndirect).then_some(s.ins.pc)
        });
        let offsets = m.native.common_frame(g.steps[0].ins.pc, calls, |row| {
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
        });
        if let Some(offsets) = offsets {
            self.saved_area(g, plan, &offsets, |site| argument_bytes(g, m, site));
        }
    }

    pub(super) fn saved_area(
        &self,
        g: &Graph,
        plan: &mut Plan,
        offsets: &[Option<i64>; 20],
        bytes: impl Fn(Site) -> Option<i64>,
    ) {
        if self.returns == 0 {
            self.terminal_pair(g, plan, offsets);
            return;
        }
        if self.try_area(g, plan, offsets, &bytes).is_some() {
            return;
        }
        // A pointer may reach a D-register spill or adjacent padding but
        // stay strictly below the GPR saves. Prove the top region separately,
        // rejecting any conflicting unwind rule inside that region.
        let (gpr, simd) = offsets.split_at(12);
        if let Some(&base) = gpr.iter().flatten().min()
            && simd.iter().any(Option::is_some)
            && simd.iter().flatten().all(|&d| d % 8 == 0 && d < base)
        {
            self.try_area(g, plan, gpr, &bytes);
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

    // A temporary can reuse storage that was previously read as an
    // overlapping aggregate. Keep every application operation. Only the
    // unwind-backed save area may be elided, and only if no later path
    // can recover even a single byte of this pointer from the frame.
    fn isolated_copy(&self, g: &Graph, p: i64, store: Site) -> Option<()> {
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
        let mut effects = HashMap::new();
        let mut tail = (usize::MAX, true);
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
                let event = (site.i, kills);
                let first = effects.entry(site.block).or_insert(event);
                *first = (*first).min(event);
                if site.block == store.block && site.i > store.i {
                    tail = tail.min(event);
                }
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

    fn try_area(
        &self,
        g: &Graph,
        plan: &mut Plan,
        offsets: &[Option<i64>],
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
                sp % 16 == 0 && (sp < base || sp == base && self.unbounded.is_empty())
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
                    || p % n != 0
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
                self.isolated_copy(g, p, store)?;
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
        // A lone LR or D-register spill may leave the high half of a
        // 16-byte allocation for an application slot. Never retire the gap.
        let mut boundary = 0;
        for &(start, slot, _) in &saves {
            if slot.end != boundary
                && !((Some(start) == offsets[11] || slot.view == b'd')
                    && start % 16 == 0
                    && slot.end + 8 == boundary
                    && slot
                        .sites
                        .iter()
                        .all(|s| layout(&g.steps[s.i].ins) == Some((8, 1))))
            {
                return None;
            }
            boundary = start;
        }
        if saves.len() < 2 || uninitialized(g, &saves, &self.pops) != 0 {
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
