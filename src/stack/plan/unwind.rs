//! Extra evidence for the ABI save area when application slots break the
//! contiguous prologue pattern. Never promote or silence application data.
use super::*;
use gimli::{CfaRule, Register, RegisterRule};

impl Scan {
    pub(super) fn unwind_saves(&self, g: &Graph, m: &Model<'_>, plan: &mut Plan) {
        let (Some(first), Some(sp)) = (self.first_call, self.call_sp) else {
            return;
        };
        let first_pc = g.steps[first].ins.pc;
        // Graph steps are in address order. A single row must cover the
        // entire range, with the same SP-relative CFA at every call.
        let offsets = m.native.frame_row(g.steps[0].ins.pc, first_pc, |row| {
            let CfaRule::RegisterAndOffset {
                register: Register(31),
                offset,
            } = row.cfa()
            else {
                return None;
            };
            if !row.contains(self.last_call_pc) || offset.checked_neg() != Some(sp) {
                return None;
            }
            Some(std::array::from_fn(|i| {
                match row.register(Register(19 + i as u16)) {
                    RegisterRule::Offset(off) => Some(off),
                    _ => None,
                }
            }))
        });
        if let Some(offsets) = offsets {
            self.saved_area(g, plan, &offsets);
        }
    }

    pub(super) fn saved_area(&self, g: &Graph, plan: &mut Plan, offsets: &[Option<i64>; 12]) {
        // An AAPCS caller reserves its live save area across each call.
        // The unwind row must agree with every entry save and terminal
        // restore. Keep a separate lower area for outgoing arguments, and
        // never use this proof for a slot containing an application value.
        let Some(&base) = offsets.iter().flatten().min() else {
            return;
        };
        if offsets[11].is_none()
            || !(-96..0).contains(&base)
            || base % 16 != 0
            || !self.call_sp.is_some_and(|sp| sp < base && sp % 16 == 0)
            || self.highest_escape.is_some_and(|a| a >= base)
            || self.outgoing_end.is_some_and(|end| end > base)
        {
            return;
        }
        let mut copied = HashSet::new();
        for &(p, ptr) in &self.pointer_slots {
            let Some(slot) = self.slots.get(&p) else {
                return;
            };
            if ptr >= base
                || slot.end > base
                || slot.blocked
                || slot.sites.iter().any(|s| s.load(g))
                || p % 8 != 0
            {
                return;
            }
            copied.insert(p);
        }
        if self
            .pointer_slots
            .iter()
            .any(|&(_, a)| copied.contains(&(a & !7)))
        {
            return;
        }
        if !copied.is_empty()
            && self
                .arguments
                .iter()
                .any(|&(_, a)| copied.contains(&(a & !7)))
        {
            return;
        }
        let mut saves = Vec::new();
        for (i, offset) in offsets.iter().enumerate() {
            let Some(&start) = offset.as_ref() else {
                continue;
            };
            let Some(slot) = self.slots.get(&start) else {
                return;
            };
            if start % 8 != 0
                || slot.blocked
                || slot.sites.len() < 2
                || self.preserved(g, slot) != Some(19 + i as u8)
            {
                return;
            }
            saves.push((start, slot, true));
        }
        // The lifetime pass consumes descending addresses.
        saves.sort_unstable_by_key(|&(start, _, _)| std::cmp::Reverse(start));
        // The only permitted hole is the other half of a 16-byte
        // allocation containing a single LR spill. It remains observable.
        let mut boundary = 0;
        for &(start, slot, _) in &saves {
            if slot.end != boundary
                && !(Some(start) == offsets[11]
                    && start % 16 == 0
                    && slot.end + 8 == boundary
                    && slot
                        .sites
                        .iter()
                        .all(|s| layout(&g.steps[s.i].ins) == Some((8, 1))))
            {
                return;
            }
            boundary = start;
        }
        if saves.len() < 2 || uninitialized(g, &saves, &self.pops) != 0 {
            return;
        }
        for (_, slot, _) in saves {
            for site in &slot.sites {
                plan.actions
                    .insert((g.steps[site.i].ins.pc, site.n), Action::Drop);
            }
        }
    }
}
