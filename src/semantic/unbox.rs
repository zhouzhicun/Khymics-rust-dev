//! A checked unbox has two independent exception edges. The earlier
//! null edge remains untouched. The invalid-cast edge must take exactly
//! the same object and expected class as its corresponding type guard.
use crate::{
    arm64::{Flow, Op},
    graph::{Graph, Id, MEM},
};

#[derive(Clone, Copy, Debug)]
pub(crate) struct GuardedUnbox {
    pub(crate) branch: usize,
    pub(crate) call: usize,
    pub(crate) target: u64,
    pub(crate) object: Id,
    pub(crate) class: Id,
}

impl GuardedUnbox {
    pub(crate) fn prove(g: &Graph, fail: usize, head: usize) -> Option<Self> {
        let bad = &g.blocks[fail];
        let raise = &g.steps[bad.ops.start];
        let pre = &g.blocks[head];
        let [error, next] = pre.edges[..] else {
            return None;
        };
        if error != bad.start || next == error || pre.ops.len() < 6 {
            return None;
        }
        let idx = *g.index.get(&next)?;
        let good = &g.blocks[idx];
        if good.preds.as_slice() != [head] || idx == 0 || !good.phis.is_empty() {
            return None;
        }
        // A compiler can schedule unrelated arithmetic before the unbox.
        // Never move that arithmetic or cross another call, branch or write.
        // The same object and same memory version must reach the helper.
        let at = good.ops.clone().take(32).find(|&i| {
            let s = &g.steps[i];
            !matches!(s.ins.op, Op::Float | Op::Copy | Op::Mul | Op::Nop)
                || !matches!(s.ins.flow, Flow::Next)
                || s.written(MEM).is_some()
        })?;
        let call = &g.steps[at];
        let Flow::Call(target) = call.ins.flow else {
            return None;
        };
        let obj = call.read(0)?;
        let ops = &g.steps[pre.ops.clone()];
        let ty = crate::infer::unbox_guard(ops, obj, call.read(MEM)?)?;
        let edge = |r| -> Option<Id> {
            let id = raise.read(r)?;
            if let Some(phi) = bad.phis.iter().find(|p| p.id == id) {
                return Some(phi.args.iter().find(|p| p.0 == Some(head))?.1);
            }
            Some(id)
        };
        if edge(0)? != obj || edge(1)? != ty {
            return None;
        }
        // Never turn a null dereference into InvalidCastException.
        let [entry] = pre.preds[..] else { return None };
        let entry = &g.blocks[entry];
        let cbz = &g.steps[entry.ops.end - 1];
        let nonnull = match cbz.ins.word & 0xff00001f {
            0xb4000000 => 1, // CBZ X0: fallthrough
            0xb5000000 => 0, // CBNZ X0: taken
            _ => return None,
        };
        if !matches!(cbz.ins.flow, Flow::Conditional(_))
            || cbz.read(0)? != obj
            || entry.edges.len() != 2
            || entry.edges[nonnull] != pre.start
            || entry.edges[1 - nonnull] == pre.start
            || pre
                .ops
                .clone()
                .take(pre.ops.len() - 6)
                .any(|i| g.steps[i].written(MEM).is_some())
        {
            return None;
        }
        let start = pre.ops.end - 6;
        for (n, count) in [1, 2, 1, 1, 1].into_iter().enumerate() {
            let [(_, id)] = g.steps[start + n].outputs[..] else {
                return None;
            };
            if g.uses[id as usize] != count {
                return None;
            }
        }
        Some(Self {
            branch: pre.ops.end - 1,
            call: at,
            target,
            object: obj,
            class: ty,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn scheduled_arithmetic_preserves_the_full_pointer_and_guard_memory() {
        let code = [
            0xb40001a0u32,
            0xf9400008,
            0xf9400321,
            0xf9402108,
            0xf9402029,
            0xeb09011f,
            0x540000a1,
            0x7ea9d508,
            0x94000040,
            0xbd400000,
            0xd65f03c0,
            0x94000060,
            0xd65f03c0,
            0xd65f03c0,
        ];
        let prove = |words: [u32; 14]| {
            let data = words
                .into_iter()
                .flat_map(u32::to_le_bytes)
                .collect::<Vec<_>>();
            let g = Graph::build(0x1000, &data, |pc| if pc == 0x1120 { 1 } else { 3 }, 0).unwrap();
            GuardedUnbox::prove(&g, *g.index.get(&0x102c)?, *g.index.get(&0x1004)?)
        };
        let s = prove(code).unwrap();
        assert_eq!((s.branch, s.call, s.target, s.object), (6, 8, 0x1120, 0));
        for (k, word) in [
            (0, 0x340001a0), // W comparison
            (0, 0xb40001a1), // checks another object
            (0, 0xb50001a0), // null reaches type check
            (3, 0xf9402508), // different class slot
            (4, 0xf9402028), // destroys the other operand
            (6, 0x540000a0), // reversed failure
            (7, 0xf9000268), // intervening store
            (7, 0xaa1403e0), // different receiver
            (7, 0x94000048), // helper is not the next call
        ] {
            let mut bad = code;
            bad[k] = word;
            assert!(
                prove(bad).is_none_or(|v| v.target != 0x1120),
                "accepted {word:x}"
            );
        }
    }
}
