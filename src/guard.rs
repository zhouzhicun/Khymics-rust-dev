//! Recognize a private fast path around IL2CPP metadata publication.
//! Detection runs after call input refinement and does not change the graph.
pub(crate) mod class;
pub(crate) mod strings;
use crate::{
    arm64::Flow,
    graph::{Graph, Id, MEM, Step, reg},
    model::Model,
    usage::Facts,
};

#[derive(Debug, PartialEq, Eq)]
pub(crate) struct Guard {
    pub load: usize,
    pub count: usize,
}

pub(crate) fn detect(
    g: &Graph,
    m: &Model<'_>,
    facts: &Facts,
    stack: &crate::stack::Plan,
) -> Option<Guard> {
    recognize(g, facts, stack, |pc| m.helpers.get(&pc).map(|h| h.name))
}

fn byte_address(step: &Step) -> Option<(Id, i64)> {
    let mem = step.ins.memory.as_ref()?;
    if mem.index.is_some() || mem.writeback || mem.post_index || !mem.base.starts_with('x') {
        return None;
    }
    Some((step.read(reg(&mem.base)?)?, mem.offset))
}

fn single_use(g: &Graph, step: &Step) -> Option<Id> {
    let [(r, id)] = *step.outputs.as_slice() else {
        return None;
    };
    (r != MEM && *g.uses.get(id as usize)? == 1).then_some(id)
}

fn recognize(
    g: &Graph,
    facts: &Facts,
    stack: &crate::stack::Plan,
    helper: impl Fn(u64) -> Option<&'static str>,
) -> Option<Guard> {
    recognize_at(g, facts, stack, helper, 0, |_| true)
}

// Keep the actual graph for SSA, call effects and metrics. Only project
// closed diamonds after the IL2CPP slot identities have been established.
pub(crate) fn interior(
    g: &Graph,
    m: &Model<'_>,
    facts: &Facts,
    stack: &crate::stack::Plan,
    plan: &crate::infer::lookup::LookupPlan,
) -> Vec<(usize, Guard)> {
    let mut result = Vec::new();
    if facts.slots.is_empty() {
        return result;
    }
    for i in 1..g.blocks.len().saturating_sub(2) {
        if g.blocks[i].edges.len() != 2
            || plan.redirect.contains_key(&i)
            || plan.redirect.contains_key(&(i + 1))
            || (i..=i + 2).any(|j| plan.skip.get(j) == Some(&true))
        {
            continue;
        }
        if let Some(guard) = recognize_at(
            g,
            facts,
            stack,
            |pc| m.helpers.get(&pc).map(|h| h.name),
            i,
            |address| m.native.bss_flag(address),
        ) {
            result.push((i, guard));
        }
    }
    result
}

fn recognize_at(
    g: &Graph,
    facts: &Facts,
    stack: &crate::stack::Plan,
    helper: impl Fn(u64) -> Option<&'static str>,
    index: usize,
    writable: impl Fn(u64) -> bool,
) -> Option<Guard> {
    let [head, init, join, ..] = g.blocks.get(index..)? else {
        return None;
    };
    if (index == 0 && !head.preds.is_empty())
        || (index > 0 && join.preds.len() != 2)
        || head.edges != [join.start, init.start]
        || init.preds != [index]
        || init.edges != [join.start]
        || !init.phis.is_empty()
        || join.phis.iter().any(|p| {
            p.reg != MEM
                && p.args
                    .iter()
                    .any(|a| a.0 == Some(index) || a.0 == Some(index + 1))
        })
    {
        return None;
    }
    let (branch, prefix) = g.steps.get(head.ops.clone())?.split_last()?;
    let ins = &branch.ins;
    if ins.flow != Flow::Conditional(join.start)
        || !matches!(ins.mnemonic.as_str(), "tbnz" | "cbnz")
        || !ins.operands.first()?.starts_with('w')
        || (ins.mnemonic == "tbnz" && (ins.word >> 19) & 31 != 0)
    {
        return None;
    }
    let r = reg(ins.operands.first()?)?;
    let cond = branch.read(r)?;
    let pos = prefix.iter().rposition(|s| s.written(r) == Some(cond))?;
    let load = &prefix[pos];
    if load.ins.mnemonic != "ldrb"
        || single_use(g, load) != Some(cond)
        || prefix[pos + 1..].iter().any(|s| {
            // A verified frame-local spill remains in the head block and
            // cannot alias the global guard. Reject other memory effects.
            let private = s.ins.op == crate::arm64::Op::Store
                && stack
                    .get(&s.ins.pc)
                    .zip(crate::stack::layout(&s.ins))
                    .is_some_and(|(offset, (width, n))| *offset <= -(width * n as i64));
            s.ins.flow != Flow::Next || s.written(MEM).is_some() && !private
        })
    {
        return None;
    }
    // Equal numerical registers are insufficient across the helper calls.
    // Require the very same SSA page definition and the same byte offset.
    let addr = byte_address(load)?;
    let page = prefix[..pos].iter().find(|s| {
        matches!(s.ins.mnemonic.as_str(), "adrp" | "adr")
            && s.outputs.iter().any(|&(_, id)| id == addr.0)
    })?;
    if index > 0 {
        let va = u64::from_str_radix(page.ins.operands.get(1)?.strip_prefix("#0x")?, 16).ok()?;
        if !writable(va.checked_add_signed(addr.1)?) {
            return None;
        }
    }
    let mut body = g.steps.get(init.ops.clone())?;
    if body.last()?.ins.flow == Flow::Jump(join.start) {
        body = &body[..body.len() - 1];
    }
    let [calls @ .., one, store] = body else {
        return None;
    };
    if store.ins.mnemonic != "strb"
        || byte_address(store)? != addr
        || one.ins.word & 0x7fff_ffe0 != 0x5280_0020
        || store.read(reg(store.ins.operands.first()?)?)? != single_use(g, one)?
    {
        return None;
    }
    // Each address-producing instruction is consumed exactly once, by the
    // next link or its proven helper. Never drop dead reads or extra effects.
    let mut pending = None;
    let mut count = 0;
    for s in calls {
        let i = &s.ins;
        if let Flow::Call(target) = i.flow {
            let arg = s.read(0)?;
            if !matches!(
                helper(target)?,
                "il2cpp_codegen_initialize_runtime_metadata"
                    | "il2cpp_codegen_initialize_runtime_metadata_inline"
            ) || !facts.slots.contains_key(&arg)
                || (index > 0 && pending.is_none() && !facts.fixed_slot_addresses.contains(&arg))
                || pending.take().is_some_and(|id| id != arg)
                || s.outputs
                    .iter()
                    .any(|&(r, id)| r != MEM && g.uses.get(id as usize) != Some(&0))
            {
                return None;
            }
            count += 1;
            continue;
        }
        if i.flow != Flow::Next || !i.operands.first()?.starts_with('x') {
            return None;
        }
        let id = single_use(g, s)?;
        let source = match i.mnemonic.as_str() {
            "adrp" | "adr" => None,
            "ldr" | "ldur" if facts.slots.contains_key(&id) => Some(byte_address(s)?.0),
            "add" if i.word & 0xff80_0000 == 0x9100_0000 => Some(s.read(reg(i.operands.get(1)?)?)?),
            "mov" if facts.slots.contains_key(&id) => Some(s.read(reg(i.operands.get(1)?)?)?),
            _ => return None,
        };
        if index > 0
            && match i.mnemonic.as_str() {
                "ldr" | "ldur" => !facts.fixed_slot_addresses.contains(&id),
                "mov" if pending.is_none() => !facts.fixed_slot_addresses.contains(&source?),
                "add" if pending.is_none() => true,
                _ => false,
            }
        {
            return None;
        }
        if pending.is_some() && source != pending {
            return None;
        }
        pending = Some(id);
    }
    (count > 0 && pending.is_none()).then_some(Guard {
        load: head.ops.start + pos,
        count,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    const INIT: &str = "il2cpp_codegen_initialize_runtime_metadata";
    const WORDS: [u32; 11] = [
        0x90000014, 0x394aa288, 0xaa1e03f3, 0x370000c8, 0x90000000, 0xf941e400, 0x94000100,
        0x52800028, 0x390aa288, 0xaa1303fe, 0xd65f03c0,
    ];
    fn fixture(words: &[u32], ret: u128) -> (Graph, Facts) {
        let data: Vec<_> = words.iter().flat_map(|v| v.to_le_bytes()).collect();
        let g = Graph::build(0x4000, &data, |_| 1, ret).unwrap();
        let mut facts = Facts::default();
        for s in &g.steps {
            if matches!(s.ins.flow, Flow::Call(_)) {
                facts.slots.insert(s.read(0).unwrap(), "verified".into());
            }
        }
        (g, facts)
    }
    fn detected(g: &Graph, f: &Facts) -> Option<Guard> {
        recognize(g, f, &crate::stack::Plan::new(g, |_| None), |_| Some(INIT))
    }
    #[test]
    fn metadata_calls_require_exact_helpers_and_validated_arguments() {
        for branch in [0x370000c8, 0x350000c8] {
            let mut words = WORDS;
            words[3] = branch;
            let (g, mut f) = fixture(&words, 0);
            assert_eq!(
                detected(&g, &f),
                Some(Guard { load: 1, count: 1 }),
                "{}",
                g.dump()
            );
            assert!(
                recognize(&g, &f, &crate::stack::Plan::new(&g, |_| None), |_| Some(
                    "other"
                ))
                .is_none()
            );
            assert!(recognize(&g, &f, &crate::stack::Plan::new(&g, |_| None), |_| None).is_none());
            f.slots.clear();
            assert!(detected(&g, &f).is_none());
        }
        let mut words = WORDS.to_vec();
        words.splice(7..7, WORDS[4..7].iter().copied());
        words[3] += 3 << 5;
        let (g, f) = fixture(&words, 0);
        assert_eq!(
            recognize(&g, &f, &crate::stack::Plan::new(&g, |_| None), |_| Some(
                "il2cpp_codegen_initialize_runtime_metadata_inline"
            )),
            Some(Guard { load: 1, count: 2 })
        );
    }
    #[test]
    fn stack_spill_does_not_alias_a_global_guard() {
        let mut words = vec![0xd10103ff]; // sub sp,sp,#64
        words.extend(WORDS);
        words[3] = 0xf9000fe0; // str x0,[sp,#24]
        let (g, f) = fixture(&words, 0);
        assert!(detected(&g, &f).is_some());
    }
    #[test]
    fn reject_changed_guard_or_extra_side_effects() {
        for (index, word) in [
            (3, 0x370800c8),
            (3, 0x360000c8),
            (7, 0x52800048),
            (8, 0x390aa688),
            (2, 0xaa0803f3),
            (2, 0x390aa280),
            (4, 0xf9000260),
        ] {
            let mut words = WORDS;
            words[index] = word;
            let (g, f) = fixture(&words, 0);
            assert!(detected(&g, &f).is_none(), "{word:x}");
        }
    }
    #[test]
    fn reject_foreign_entries_and_escaping_values() {
        let (mut g, f) = fixture(&WORDS, 0);
        g.blocks[1].preds.push(2);
        assert!(detected(&g, &f).is_none());
        let (g, f) = fixture(&WORDS, 1);
        assert!(g.blocks[2].phis.iter().any(|p| p.reg == 0));
        assert!(detected(&g, &f).is_none());
        let (mut g, f) = fixture(&WORDS, 0);
        let out = g.steps[6].written(0).unwrap();
        g.uses[out as usize] += 1;
        assert!(detected(&g, &f).is_none());
    }

    #[test]
    fn interior_publication_requires_private_fixed_slot_and_closed_join() {
        // An unrelated branch either enters the guard or returns early.
        let mut seq = vec![0xb4000040, 0xd65f03c0];
        seq.extend(WORDS);
        let (mut g, mut f) = fixture(&seq, 0);
        let detect = |g: &Graph, f: &Facts, ok| {
            recognize_at(
                g,
                f,
                &crate::stack::Plan::new(g, |_| None),
                |_| Some(INIT),
                2,
                |_| ok,
            )
        };
        assert_eq!(g.blocks.len(), 5, "{}", g.dump());
        assert!(detect(&g, &f, true).is_none());
        f.fixed_slot_addresses.extend(f.slots.keys());
        assert_eq!(
            detect(&g, &f, true),
            Some(Guard { load: 3, count: 1 }),
            "{}",
            g.dump()
        );
        assert!(detect(&g, &f, false).is_none());
        g.blocks[4].preds.push(0);
        assert!(detect(&g, &f, true).is_none());
        g.blocks[4].preds.pop();
        g.blocks[3].preds.push(0);
        assert!(detect(&g, &f, true).is_none());
        let (g, mut f) = fixture(&seq, 1);
        f.fixed_slot_addresses.extend(f.slots.keys());
        assert!(detect(&g, &f, true).is_none());
    }
}
