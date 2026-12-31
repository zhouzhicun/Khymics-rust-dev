//! A virtual call may have independent arguments scheduled among the
//! object-header and vtable reads. Follow the actual SSA chain backwards
//! from the bound target. A possible fault when evaluating an argument
//! cannot move in front of the receiver null check.
use super::*;

impl Analysis {
    pub(super) fn scheduled_virtual(
        &self,
        g: &Graph,
        block: usize,
        at: usize,
        reads: (Id, Id),
        facts: &Facts,
    ) -> Option<[Id; 3]> {
        let s = &g.steps[at];
        let (target, hidden) = reads;
        if op_id(s, 0) != Some(target)
            || g.uses[target as usize] != 1
            || g.uses[hidden as usize] != u32::from(s.inputs.iter().any(|&(_, v)| v == hidden))
        {
            return None;
        }
        let slot = self.loads.get(&target)?;
        let method = self.loads.get(&hidden)?;
        let class = slot.root;
        let object = self.loads.get(&class)?;
        if slot.index.is_some()
            || slot.offset <= 0
            || method.root != class
            || method.index.is_some()
            || method.offset != slot.offset.checked_add(8)?
            || object.index.is_some()
            || object.offset != 0
            || object.root != self.root(s.read(0)?)
        {
            return None;
        }
        // Each use of the class must be accounted for by the two loads
        // or one LDP. Even a dead copy of that pointer disqualifies it.
        let mut mask = 0;
        let mut uses = 0;
        for op in g.steps[g.blocks[block].ops.start..at].iter().rev().take(32) {
            if op.ins.flow != Flow::Next || op.written(crate::graph::MEM).is_some() {
                return None;
            }
            if op.ins.op == Op::Load
                && matches!(
                    op.ins.mnemonic.as_str(),
                    "ldr" | "ldur" | "ldp" | "ldrb" | "ldrh" | "ldrsw"
                )
            {
                let mem = op.ins.memory.as_ref()?;
                if mem.writeback || mem.post_index {
                    if self.tail_restores.contains(&op.ins.pc) {
                        continue;
                    }
                    return None;
                }
                let mut seen = 0u8;
                for &(_, id) in &op.outputs {
                    if id == class {
                        return (mask == 3
                            && uses == g.uses[class as usize]
                            && op.ins.word & 0xffff_fc00 == 0xf940_0000
                            && self.checked_receiver(g, block, object.root))
                        .then_some([class, target, hidden]);
                    }
                    if id == target {
                        seen |= 1;
                    }
                    if id == hidden {
                        seen |= 2;
                    }
                }
                if seen != 0 {
                    if mem.index.is_some()
                        || op.read(reg(&mem.base)?)? != class
                        || op.outputs.len() != seen.count_ones() as usize
                    {
                        return None;
                    }
                    uses += 1;
                    mask |= seen;
                }
            } else if !argument_step(op, facts)
                && !integer_argument(op)
                && !matches!(op.ins.op, Op::Float | Op::Compare | Op::Select)
            {
                return None;
            }
        }
        None
    }
}
