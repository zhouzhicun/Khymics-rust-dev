//! Extra evidence for the ABI save area when application slots break the
//! contiguous prologue pattern. Never promote or silence application data.
use super::*;
use gimli::{CfaRule, Register, RegisterRule};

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
            self.saved_area(g, plan, &offsets);
        }
    }

    pub(super) fn saved_area(&self, g: &Graph, plan: &mut Plan, offsets: &[Option<i64>; 20]) {
        if self.try_area(g, plan, offsets).is_some() {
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
            self.try_area(g, plan, gpr);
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
        let mut readers = HashSet::new();
        for (&start, slot) in self.slots.range(p.saturating_sub(15)..p + 8) {
            if slot.end <= p {
                continue;
            }
            for &read in &slot.sites {
                if !read.load(g) {
                    continue;
                }
                let (width, _) = layout(&g.steps[read.i].ins)?;
                if start + width <= p {
                    continue;
                }
                if read.block == store.block && read.i > store.i {
                    return None;
                }
                readers.insert(read.block);
            }
        }
        if readers.is_empty() {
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
                if readers.contains(&next) {
                    return None;
                }
                if !std::mem::replace(&mut seen[next], true) {
                    pending.push(next);
                }
            }
        }
        Some(())
    }

    fn try_area(&self, g: &Graph, plan: &mut Plan, offsets: &[Option<i64>]) -> Option<()> {
        // An AAPCS caller reserves its live save area across each call.
        // The unwind row must agree with every entry save and terminal
        // restore. Keep a separate lower area for outgoing arguments, and
        // never use this proof for a slot containing an application value.
        let base = *offsets.iter().flatten().min()?;
        if offsets[11].is_none()
            || !(-160..0).contains(&base)
            || base % 16 != 0
            || !self.call_sp.is_some_and(|sp| sp < base && sp % 16 == 0)
            || self.highest_escape.is_some_and(|a| a >= base)
            || self.outgoing_end.is_some_and(|end| end > base)
        {
            return None;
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
