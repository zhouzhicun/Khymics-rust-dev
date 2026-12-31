//! Handle a class pointer that outlives the small instruction window
//! used to retire a virtual call. Keep the receiver check at the actual
//! read, even across argument loads that can throw in their own right.
use super::*;
use crate::graph::Reg;
use std::collections::HashSet;

impl Analysis {
    pub(crate) fn virtual_guards(
        &self,
        g: &Graph,
        m: &Model<'_>,
        consumed: &HashSet<Id>,
    ) -> HashSet<Id> {
        let mut guards = HashSet::new();
        if self.dispatch_reads.is_empty() || consumed.is_empty() {
            return guards;
        }
        let Some(layout) = layout(m.md.version) else {
            return guards;
        };
        // A header can supply several calls. Count the exact instructions
        // using it, not the number of fields read (one LDP or two LDRs).
        let mut slots = HashMap::new();
        let mut seen = HashMap::new();
        for call in &g.steps {
            let pc = call.ins.pc;
            if !matches!(call.ins.flow, Flow::CallIndirect | Flow::JumpIndirect) {
                continue;
            }
            let Some(&(target, hidden)) = self.dispatch_reads.get(&pc) else {
                continue;
            };
            let hidden = self.root(hidden);
            if !consumed.contains(&target) || !consumed.contains(&hidden) {
                continue;
            }
            let (Some(slot), Some(info)) = (self.loads.get(&target), self.loads.get(&hidden))
            else {
                continue;
            };
            let class = slot.root;
            if consumed.contains(&class)
                || slot.index.is_some()
                || info.index.is_some()
                || info.root != class
                || slot.offset.checked_add(8) != Some(info.offset)
            {
                continue;
            }
            let Some(base) = self.loads.get(&class) else {
                continue;
            };
            let Some(method) = self.calls.get(&pc).and_then(|&id| m.md.methods.get(id)) else {
                continue;
            };
            if base.offset != 0
                || base.index.is_some()
                || call.read(0).map(|id| self.root(id)) != Some(base.root)
                || !self
                    .ty(base.root)
                    .and_then(|t| m.info(t as u32))
                    .is_some_and(|t| reference(m, t))
                || method.flags & 0x50 != 0x40
                || method.slot == u16::MAX
                || slot.offset != layout.vtable + 16 * i64::from(method.slot)
            {
                continue;
            }
            seen.insert(class, 0u32);
            slots.insert(target, class);
            slots.insert(hidden, class);
        }
        if slots.is_empty() {
            return guards;
        }
        for op in &g.steps {
            let word = op.ins.word;
            let base = ((word >> 5) & 31) as Reg;
            if base == 31 {
                continue;
            }
            if word & 0xffff_fc00 == 0xf940_0000
                && let Some(id) = op.written((word & 31) as Reg)
                && seen.contains_key(&id)
                && self
                    .loads
                    .get(&id)
                    .is_some_and(|o| op.read(base).map(|v| self.root(v)) == Some(o.root))
            {
                guards.insert(id);
            }
            let count = if word & 0xffc0_0000 == 0xa940_0000 {
                2
            } else if word & 0xffc0_0000 == 0xf940_0000 {
                1
            } else {
                continue;
            };
            if op.outputs.len() == count
                && let Some(class) = op.read(base)
                && let Some(uses) = seen.get_mut(&class)
                && op
                    .outputs
                    .iter()
                    .all(|(_, id)| slots.get(id) == Some(&class))
            {
                *uses += 1;
            }
        }
        guards
            .retain(|&id| g.uses[id as usize] != 0 && seen.get(&id) == Some(&g.uses[id as usize]));
        guards
    }
}
