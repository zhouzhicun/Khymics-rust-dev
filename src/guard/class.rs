//! RuntimeHelpers.RunClassConstructor already implements the once-only
//! protocol. Collapse an exact inline test only if the runtime itself
//! independently supplies the flag displacement for this build.
use crate::{
    arm64::Flow,
    graph::{Graph, Id, MEM, reg},
    model::Model,
    usage::Facts,
};
use std::collections::HashSet;

#[derive(Default)]
pub(crate) struct Initializers {
    pub(crate) loads: HashSet<usize>,
    pub(crate) heads: HashSet<usize>,
    pub(crate) consumed: HashSet<Id>,
}
pub(crate) fn initializers(g: &Graph, m: &Model<'_>, facts: &Facts) -> Initializers {
    let Some(offset) = m.class_init_offset else {
        return Initializers::default();
    };
    recognize(g, facts, offset, |pc| {
        m.helpers
            .get(&pc)
            .is_some_and(|h| h.name == "il2cpp_runtime_class_init")
    })
}

fn recognize(g: &Graph, facts: &Facts, offset: i64, init: impl Fn(u64) -> bool) -> Initializers {
    let mut proof = Initializers::default();
    if facts.classes.is_empty() {
        return proof;
    }
    for (i, window) in g.blocks.windows(3).enumerate() {
        let [head, arm, join] = window else {
            unreachable!()
        };
        if head.edges != [join.start, arm.start]
            || arm.edges != [join.start]
            || arm.preds != [i]
            || !arm.phis.is_empty()
            || arm.ops.len() != 1
            || head.ops.len() < 2
        {
            continue;
        }
        let call = &g.steps[arm.ops.start];
        let Flow::Call(pc) = call.ins.flow else {
            continue;
        };
        if !init(pc)
            || join.phis.iter().any(|p| {
                p.reg != MEM
                    && p.args
                        .iter()
                        .any(|&(pred, _)| pred == Some(i) || pred == Some(i + 1))
            })
        {
            continue;
        }
        let load = &g.steps[head.ops.end - 2];
        let test = &g.steps[head.ops.end - 1];
        if test.ins.mnemonic != "cbnz"
            || test.ins.flow != Flow::Conditional(join.start)
            || !matches!(load.ins.mnemonic.as_str(), "ldr" | "ldur")
        {
            continue;
        }
        let Some(mem) = &load.ins.memory else {
            continue;
        };
        let Some(dst) = load.ins.operands.first().filter(|r| r.starts_with('w')) else {
            continue;
        };
        let Some(flag) = reg(dst).and_then(|r| load.written(r)) else {
            continue;
        };
        let Some(klass) = reg(&mem.base).and_then(|r| load.read(r)) else {
            continue;
        };
        if mem.offset != offset
            || mem.writeback
            || mem.index.is_some()
            || test.ins.operands.first() != Some(dst)
            || test.read(reg(dst).unwrap()) != Some(flag)
            || g.uses[flag as usize] != 1
            || !facts.classes.contains_key(&klass)
            || call.read(0) != Some(klass)
            || call
                .outputs
                .iter()
                .any(|&(r, v)| r != MEM && g.uses[v as usize] != 0)
        {
            continue;
        }
        proof.loads.insert(head.ops.end - 2);
        proof.heads.insert(i);
        if g.uses[klass as usize] == 2 {
            proof.consumed.insert(klass);
        }
    }
    proof
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn requires_matching_helper_slot_class_and_branch() {
        for (branch, off, load, helper, expected) in [
            (0x35000048, 224, 0xb940e008, true, true),
            (0x34000048, 224, 0xb940e008, true, false),
            (0x35000048, 228, 0xb940e008, true, false),
            (0x35000048, 224, 0xb940e028, true, false),
            (0x35000048, 224, 0xb940e008, false, false),
        ] {
            let ops = [
                0xf9400000u32,
                load,
                branch,
                0x94000030,
                0xaa1303fe,
                0xd65f03c0,
            ];
            let code: Vec<_> = ops.into_iter().flat_map(u32::to_le_bytes).collect();
            let g = Graph::build(0, &code, |_| 1, 0).unwrap();
            let mut f = Facts::default();
            let class = g.steps[0].written(0).unwrap();
            f.classes.insert(class, 1);
            let a = recognize(&g, &f, off, |_| helper);
            assert_eq!(a.heads.contains(&0), expected, "{}", g.dump());
            assert_eq!(a.consumed.contains(&class), expected);
        }
    }
}
