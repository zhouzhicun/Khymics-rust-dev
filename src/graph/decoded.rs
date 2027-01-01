//! Decode reachable instructions straight into their final step storage.
//! The recognizer addresses slots in the original word range, including
//! holes. Only reorder after dispatch discovery has finished.
use super::{Instruction, Step};

const EMPTY: usize = usize::MAX;

pub(super) struct Decoded {
    order: Vec<usize>,
    steps: Vec<Step>,
}

impl Decoded {
    pub(super) fn new(words: usize) -> Self {
        Self {
            order: vec![EMPTY; words],
            steps: Vec::with_capacity(words),
        }
    }

    pub(super) fn get(&self, i: usize) -> Option<&Instruction> {
        Some(&self.steps.get(*self.order.get(i)?)?.ins)
    }

    pub(super) fn append(&mut self, ins: Instruction) {
        let i = self.order.len();
        self.order.push(EMPTY);
        self.insert(i, ins);
    }

    pub(super) fn insert(&mut self, i: usize, ins: Instruction) {
        debug_assert_eq!(self.order[i], EMPTY);
        self.order[i] = self.steps.len();
        // A small out-of-line island need not double a full method buffer.
        if self.steps.len() == self.steps.capacity() {
            self.steps.reserve_exact(256);
        }
        self.steps.push(Step {
            ins,
            inputs: Vec::new(),
            outputs: Vec::new(),
        });
    }

    pub(super) fn finish(mut self, leaders: &mut [bool]) -> Vec<Step> {
        debug_assert_eq!(self.order.len(), leaders.len());
        // Compact in PC order, keeping the island suffix in discovery order.
        // Each decoded step occurs once. order[dst] is its current position.
        let mut dst = 0;
        for src in 0..self.order.len() {
            if self.order[src] != EMPTY {
                self.order[dst] = self.order[src];
                leaders[dst] = leaders[src];
                dst += 1;
            }
        }
        debug_assert_eq!(dst, self.steps.len());
        // Walk each permutation cycle once, using fixed points as visited
        // markers. Never build a second instruction-sized array.
        for first in 0..dst {
            let mut i = first;
            while self.order[i] != first {
                let next = self.order[i];
                self.steps.swap(i, next);
                self.order[i] = i;
                i = next;
            }
            self.order[i] = i;
        }
        if self.steps.capacity() / 2 > dst {
            self.steps.shrink_to_fit();
        }
        self.steps
    }
}

/// The linker may relocate a single LDR out of line and jump straight
/// back to PC + 4. Put its memory effect in execution order *before* SSA.
/// Keep the two navigation instructions (including PCs and original
/// words) for diagnostics. Neither is a control decision in this block.
pub(super) fn inline_load(steps: &mut [Step], leaders: &mut [bool]) {
    use crate::arm64::{Flow, Op};
    let [body @ .., load, back] = steps else {
        return;
    };
    let Flow::Jump(resume) = back.ins.flow else {
        return;
    };
    if load.ins.word & 0xffc00000 != 0xf9400000 || leaders[body.len() + 1] {
        return;
    }
    let island = load.ins.pc;
    let mut from = None;
    for (i, step) in body.iter().enumerate() {
        match step.ins.flow {
            Flow::Jump(target) if target == island && from.is_none() => from = Some(i),
            Flow::Jump(t) | Flow::Conditional(t) | Flow::Call(t)
                if t == resume || t == island || t == back.ins.pc =>
            {
                return;
            }
            Flow::JumpIndirect => return,
            _ => {}
        }
    }
    let Some(i) = from else { return };
    if body[i].ins.pc.checked_add(4) != Some(resume)
        || body.get(i + 1).map(|s| s.ins.pc) != Some(resume)
    {
        return;
    }
    leaders[i + 1..steps.len()].rotate_right(2);
    steps[i + 1..].rotate_right(2);
    leaders[i + 1..=i + 3].fill(false);
    for j in [i, i + 2] {
        steps[j].ins.flow = Flow::Next;
        steps[j].ins.op = Op::Nop;
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::arm64::decode;

    #[test]
    fn original_order_survives_branch_permutations_holes_and_islands() {
        let mut state = 73u32;
        for n in 1..=128 {
            let mut order: Vec<_> = (0..n).filter(|i| i % 5 != 1).collect();
            for i in 1..order.len() {
                state = state.wrapping_mul(1664525).wrapping_add(1013904223);
                order.swap(i, state as usize % (i + 1));
            }
            let mut d = Decoded::new(n);
            let mut leaders: Vec<_> = (0..n).map(|i| i % 3 == 0).collect();
            for &i in &order {
                d.insert(i, decode(0xd503201f, 4 * i as u64));
            }
            for i in 0..n {
                assert_eq!(
                    d.get(i).map(|op| op.pc),
                    (i % 5 != 1).then_some(4 * i as u64)
                );
            }
            assert!(d.get(n).is_none());
            order.sort_unstable();
            for pc in [0x3000, 0x3004, 0x1000] {
                d.append(decode(0xd503201f, pc));
                order.push(pc as usize / 4);
                leaders.push(pc != 0x3004);
            }
            let steps = d.finish(&mut leaders);
            assert_eq!(steps.len(), order.len());
            for (i, step) in steps.iter().enumerate() {
                assert_eq!(step.ins.pc, 4 * order[i] as u64);
                assert_eq!(
                    leaders[i],
                    if order[i] < n {
                        order[i].is_multiple_of(3)
                    } else {
                        step.ins.pc != 0x3004
                    }
                );
            }
        }
    }
}
