//! Recognize a private fast path around IL2CPP metadata publication.
//! Detection runs after call input refinement and does not change the graph.
pub(crate) mod class;
mod publication;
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
    // A guard using a nonlocal address, a scheduled field store or a
    // merged class pointer also eliminates an explicit dispatch block.
    pub shared: bool,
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
    recognize_at(g, facts, stack, helper, 0, |_| true, None)
}

// A page can be defined once in a dominating block and reused by many
// unrelated flags. Keep SSA identity through the call. Index earlier
// definitions only if the local lookup failed.
fn page(s: &Step) -> Option<(Id, u64)> {
    if !matches!(s.ins.mnemonic.as_str(), "adr" | "adrp") {
        return None;
    }
    let [(_, id)] = *s.outputs.as_slice() else {
        return None;
    };
    let va = u64::from_str_radix(s.ins.operands.get(1)?.strip_prefix("#0x")?, 16).ok()?;
    Some((id, va))
}

struct Interior<'a> {
    ones: std::cell::OnceCell<std::collections::HashSet<Id>>,
    pages: std::cell::OnceCell<std::collections::HashMap<Id, u64>>,
    classes: &'a class::Initializers,
    statics: Option<i64>,
    demand: std::cell::OnceCell<crate::semantic::preservation::Demand>,
    independent: &'a dyn Fn(&Step) -> bool,
}

// The slow arm can reload the just-published class from the very same
// slot. The class analysis must have accounted for every use on both
// edges, including consumers of the merged value. Do not generalize to
// arbitrary memory reads, or infer slot identity from rendered names.
fn private_reload<'a>(
    g: &Graph,
    facts: &Facts,
    proof: &Interior<'_>,
    index: usize,
    area: Option<&Step>,
    body: &'a [Step],
) -> Option<&'a [Step]> {
    let mut regs = g.blocks[index + 2].phis.iter().filter(|p| p.reg != MEM);
    let phi = regs.next()?;
    let [prefix @ .., copy, helper, read] = body else {
        return None;
    };
    let (value, base, 0) = class::pointer(read)? else {
        return None;
    };
    let classes = proof.classes;
    // The static storage pointer may be rematerialized *after* flag
    // publication. Account for the link from the reloaded class to the
    // exact ABI slot. No access to a mutable field is dropped here.
    let joined = if let Some(area) = area {
        let (id, class, off) = class::pointer(area)?;
        if class != value
            || Some(off) != proof.statics
            || !classes.consumed.contains(&id)
            || single_use(g, area)? != id
        {
            return None;
        }
        id
    } else {
        value
    };
    if regs.next().is_some()
        || phi.args.len() != 2
        || !phi.args.contains(&(Some(index + 1), joined))
        || !phi.args.iter().any(|(p, _)| *p == Some(index))
        || !classes.consumed.contains(&phi.id)
        || !classes.consumed.contains(&value)
        || !classes.retired_phis.contains(&phi.id)
        || !facts.class_slots.contains_key(&value)
        || !facts.fixed_slot_addresses.contains(&base)
        || single_use(g, read) != Some(value)
        || !matches!(helper.ins.flow, Flow::Call(_))
        || copy.ins.word & 0xffe0_ffff != 0xaa00_03e0
        || copy.read(((copy.ins.word >> 16) & 31) as u8) != Some(base)
        || copy.written(0)? != helper.read(0)?
    {
        return None;
    }
    // The caller still verifies the entire address chain and helper.
    Some(&body[..prefix.len() + 2])
}

// A shared slot address is a relocation, not the value published in
// the slot. It can disappear only when each use is either a proven
// publication argument or an independently resolved pointer load.
// Any other user (including a phi edge) keeps its original definition.
pub(crate) fn published_addresses(
    g: &Graph,
    facts: &Facts,
    guards: &[(usize, Guard)],
    consumed: &mut std::collections::HashSet<Id>,
) {
    let mut uses = std::collections::HashMap::<Id, u32>::new();
    for (head, _) in guards {
        for s in &g.steps[g.blocks[head + 1].ops.clone()] {
            let src = match s.ins.flow {
                Flow::Call(_) => s.read(0),
                Flow::Next if s.ins.word & 0xffe0_ffe0 == 0xaa00_03e0 => {
                    s.read(((s.ins.word >> 16) & 31) as u8)
                }
                _ => continue,
            };
            if let Some(id) = src
                && facts.fixed_slot_addresses.contains(&id)
                && !facts.derefs.contains_key(&id)
                && !consumed.contains(&id)
                && g.uses[id as usize] > 1
            {
                *uses.entry(id).or_default() += 1;
            }
        }
    }
    if uses.is_empty() {
        return;
    }
    for s in &g.steps {
        if let Some((value, base, 0)) = class::pointer(s)
            && let Some(n) = uses.get_mut(&base)
            && facts.derefs.contains_key(&value)
        {
            *n += 1;
        }
    }
    consumed.extend(
        uses.into_iter()
            .filter_map(|(id, n)| (g.uses[id as usize] == n).then_some(id)),
    );
}

// Keep the actual graph for SSA, call effects and metrics. Only project
// closed diamonds after the IL2CPP slot identities have been established.
pub(crate) fn interior(
    g: &Graph,
    m: &Model<'_>,
    facts: &Facts,
    stack: &crate::stack::Plan,
    plan: &crate::infer::lookup::LookupPlan,
    analysis: &crate::infer::Analysis,
    classes: &class::Initializers,
) -> Vec<(usize, Guard)> {
    let mut result = Vec::new();
    if facts.slots.is_empty() {
        return result;
    }
    let proof = Interior {
        ones: Default::default(),
        pages: Default::default(),
        demand: Default::default(),
        classes,
        statics: crate::infer::statics_offset(m.md.version),
        independent: &|s| {
            // The static storage of a managed class cannot alias a BSS
            // guard. Retain its store in the head in the original order.
            matches!(
                s.ins.mnemonic.as_str(),
                "str" | "strb" | "strh" | "stur" | "sturb" | "sturh"
            ) && byte_address(s).is_some()
                && crate::stack::layout(&s.ins).is_some_and(|(bytes, n)| {
                    n == 1
                        && matches!(analysis.access(m,s,0,bytes),
                        Some(crate::infer::Access::Static(_,f)) if f.is_static && f.width == bytes)
                })
        },
    };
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
            Some(&proof),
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
    interior: Option<&Interior<'_>>,
) -> Option<Guard> {
    let [head, init, join, ..] = g.blocks.get(index..)? else {
        return None;
    };
    if (index == 0 && !head.preds.is_empty())
        || (index > 0
            && join.preds.len() != 2
            && (interior.is_none()
                || join.preds.len() < 3
                || join.phis.iter().any(|p| p.reg != MEM)
                || !join
                    .preds
                    .iter()
                    .all(|&p| p <= index + 1 && g.blocks[p].edges.contains(&join.start))))
        || head.edges != [join.start, init.start]
        || init.preds != [index]
        || init.edges != [join.start]
        || !init.phis.is_empty()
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
            s.ins.flow != Flow::Next
                || s.written(MEM).is_some()
                    && !private
                    && !interior.is_some_and(|ctx| (ctx.independent)(s))
        })
    {
        return None;
    }
    // Equal numerical registers are insufficient across the helper calls.
    // Require the very same SSA page definition and the same byte offset.
    let addr = byte_address(load)?;
    let local = prefix[..pos]
        .iter()
        .filter_map(page)
        .find_map(|(id, va)| (id == addr.0).then_some(va));
    let va = local.or_else(|| {
        interior?
            .pages
            .get_or_init(|| g.steps.iter().filter_map(page).collect())
            .get(&addr.0)
            .copied()
    })?;
    if index > 0 && !writable(va.checked_add_signed(addr.1)?) {
        return None;
    }
    let mut body = g.steps.get(init.ops.clone())?;
    if body.last()?.ins.flow == Flow::Jump(join.start) {
        body = &body[..body.len() - 1];
    }
    let has_merge = join.phis.iter().any(|p| p.reg != MEM);
    let area = if has_merge && class::pointer(body.last()?).is_some() {
        let (area, rest) = body.split_last()?;
        body = rest;
        Some(area)
    } else {
        None
    };
    let (value, prefix_calls) =
        publication::pending(g, body, addr, va, index > 0 && interior.is_some())?;
    let (one, earlier) = prefix_calls.split_last()?;
    let calls = if one.ins.word & 0x7fff_ffe0 == 0x5280_0020 && single_use(g, one) == Some(value) {
        earlier
    } else {
        // The same preserved register can publish many guards. Its
        // definition stays in place. The SSA id excludes a clobber on any
        // incoming edge as well as a caller-saved register after the helper.
        let known = interior?.ones.get_or_init(|| {
            g.steps
                .iter()
                .filter(|s| s.ins.word & 0x7fff_ffe0 == 0x5280_0020)
                .filter_map(|s| s.written((s.ins.word & 31) as u8))
                .collect()
        });
        if !known.contains(&value) {
            return None;
        }
        prefix_calls
    };
    let mut transfers = None;
    let calls = if has_merge
        && area.is_none()
        && join
            .phis
            .iter()
            .all(|p| p.reg == MEM || (crate::graph::V0..crate::graph::V0 + 32).contains(&p.reg))
    {
        let local = std::cell::OnceCell::new();
        let demand = interior
            .map_or(&local, |proof| &proof.demand)
            .get_or_init(|| crate::semantic::preservation::Demand::new(g, stack));
        transfers = Some(demand.transfers(g, stack, index, calls)?);
        calls
    } else if has_merge {
        private_reload(g, facts, interior?, index, area, calls)?
    } else {
        calls
    };
    // Each address-producing instruction is consumed exactly once, by the
    // next link or its proven helper. Never drop dead reads or extra effects.
    let mut pending = None;
    let mut count = 0;
    for s in calls {
        let i = &s.ins;
        if transfers.as_ref().is_some_and(|skip| skip.contains(&i.pc)) {
            continue;
        }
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
        shared: index != 0
            && (local.is_none()
                || join.phis.iter().any(|p| p.reg != MEM)
                || prefix[pos + 1..]
                    .iter()
                    .any(|s| s.written(MEM).is_some() && stack.get(&s.ins.pc).is_none())),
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
                Some(Guard {
                    load: 1,
                    count: 1,
                    shared: false
                }),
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
            Some(Guard {
                load: 1,
                count: 2,
                shared: false
            })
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
                None,
            )
        };
        assert_eq!(g.blocks.len(), 5, "{}", g.dump());
        assert!(detect(&g, &f, true).is_none());
        f.fixed_slot_addresses.extend(f.slots.keys());
        assert_eq!(
            detect(&g, &f, true),
            Some(Guard {
                load: 3,
                count: 1,
                shared: false
            }),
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
    fn nested(g: &Graph, f: &Facts, c: &class::Initializers, store: bool) -> Option<Guard> {
        let proof = Interior {
            ones: Default::default(),
            pages: Default::default(),
            demand: Default::default(),
            classes: c,
            statics: Some(184),
            independent: &|s| store && s.ins.mnemonic == "str",
        };
        recognize_at(
            g,
            f,
            &crate::stack::Plan::new(g, |_| None),
            |_| Some(INIT),
            2,
            |va| va == 0x4000 + 0x2a8,
            Some(&proof),
        )
    }

    #[test]
    fn publication_page_may_be_rebuilt_from_the_same_immediate_only() {
        let valid = |a, b, store| {
            let seq = [
                0xb4000040, 0xd65f03c0, WORDS[0], WORDS[1], WORDS[2], 0x370000e8, WORDS[4],
                WORDS[5], WORDS[6], a, b, store, WORDS[9], WORDS[10],
            ];
            let (g, mut f) = fixture(&seq, 0);
            f.fixed_slot_addresses.extend(f.slots.keys());
            nested(&g, &f, &Default::default(), false).is_some()
        };
        let page = 0x90000009; // adrp x9, same page
        let store = 0x390aa128; // strb w8,[x9,#680]
        assert!(valid(WORDS[7], page, store));
        assert!(valid(page, WORDS[7], store));
        assert!(!valid(WORDS[7], 0xb0000009, store));
        assert!(!valid(WORDS[7], page, store + 1024));
        assert!(!valid(WORDS[7], page, store + 1));
        assert!(!valid(0x52800048, page, store));
    }

    #[test]
    fn publication_may_share_a_continuation_only_with_memory_phis() {
        let mut seq = vec![0xb4000040, 0x1400000a];
        seq.extend(WORDS);
        seq[4] = 0xd503201f; // No private LR save escaping on the other edge.
        let run = |ret| {
            let (g, mut f) = fixture(&seq, ret);
            assert_eq!(g.blocks[4].preds.len(), 3);
            f.fixed_slot_addresses.extend(f.slots.keys());
            nested(&g, &f, &Default::default(), false)
        };
        assert!(run(0).is_some());
        assert!(run(1).is_none());
    }

    #[test]
    fn external_done_byte_requires_the_exact_reaching_definition() {
        let run = |value, store| {
            let seq = [
                WORDS[0], value, 0xb4000041, 0xd65f03c0, WORDS[1], WORDS[2], 0x370000a8, WORDS[4],
                WORDS[5], WORDS[6], store, WORDS[9], WORDS[10],
            ];
            let (g, mut f) = fixture(&seq, 0);
            f.fixed_slot_addresses.extend(f.slots.keys());
            nested(&g, &f, &Default::default(), false)
        };
        // MOV W22,#1 in the common predecessor. STRB W22,[X20,#680].
        assert!(run(0x52800036, 0x390aa296).is_some());
        for (value, store) in [
            (0x52800056, 0x390aa296),
            (0x52800036, 0x390aa297),
            (0x52800028, 0x390aa288),
            (0x52800036, 0x390aa696),
        ] {
            assert!(run(value, store).is_none());
        }
    }

    #[test]
    fn reused_page_must_be_the_same_ssa_definition() {
        // x20 is defined before a branch and still live at both uses.
        let mut words = vec![WORDS[0], 0xb4000041, 0xd65f03c0];
        words.extend_from_slice(&WORDS[1..]);
        let run = |seq: &[u32]| {
            let (g, mut f) = fixture(seq, 0);
            f.fixed_slot_addresses.extend(f.slots.keys());
            nested(&g, &f, &Default::default(), false)
        };
        assert!(run(&words).unwrap().shared);
        // Lose proof of the base, change its page, or replace the store base.
        for (i, bad) in [(0, 0xaa0103f4), (0, 0xb0000014), (10, 0x390aa2a8)] {
            let mut seq = words.clone();
            seq[i] = bad;
            assert!(run(&seq).is_none());
        }
    }

    #[test]
    fn publication_can_only_span_an_independently_proved_store() {
        let mut seq = vec![0xb4000041, 0xd65f03c0];
        seq.extend_from_slice(&WORDS);
        seq[4] = 0xb9000041; // str w1,[x2]
        let (g, mut f) = fixture(&seq, 0);
        f.fixed_slot_addresses.extend(f.slots.keys());
        assert!(nested(&g, &f, &Default::default(), false).is_none());
        assert!(nested(&g, &f, &Default::default(), true).unwrap().shared);
        seq[4] = 0x390aa281; // strb w1,[x20, #0x2a8]
        let (g, mut f) = fixture(&seq, 0);
        f.fixed_slot_addresses.extend(f.slots.keys());
        assert!(nested(&g, &f, &Default::default(), true).is_none());
    }

    #[test]
    fn publication_reload_needs_a_closed_class_merge_and_private_slot_address() {
        let seq = [
            WORDS[0], 0xf9400293, 0xf9400260, // x19 = slot, x0 = *slot
            0xb4000041, 0xd65f03c0, WORDS[1], 0xaa1e03f5, WORDS[3], 0xaa1303e0, WORDS[6],
            0xf9400260, // helper(x19); x0 = *slot
            WORDS[7], WORDS[8], 0xaa1503fe, 0xb940e408, 0xd65f03c0,
        ];
        let (mut g, mut f) = fixture(&seq, 1 << 8);
        let addr = g.steps[1].written(19).unwrap();
        let fast = g.steps[2].written(0).unwrap();
        let slow = g.steps[10].written(0).unwrap();
        let merged = g.blocks[4].phis.iter().find(|p| p.reg == 0).unwrap().id;
        f.fixed_slot_addresses.insert(addr);
        f.slots.insert(addr, "class".into());
        for v in [fast, slow] {
            f.class_slots.insert(v, 0x7000);
            f.derefs.insert(v, "class".into());
        }
        let mut c = class::Initializers::default();
        c.consumed.extend([slow, merged]);
        assert!(nested(&g, &f, &c, false).is_none());
        c.retired_phis.push(merged);
        let guard = nested(&g, &f, &c, false).expect("proved slow-arm reload");
        let guards = [(2, guard)];
        let mut used = std::collections::HashSet::new();
        published_addresses(&g, &f, &guards, &mut used);
        assert!(used.remove(&addr));
        g.uses[addr as usize] += 1;
        published_addresses(&g, &f, &guards, &mut used);
        assert!(!used.contains(&addr));
        g.uses[slow as usize] += 1;
        assert!(nested(&g, &f, &c, false).is_none());
        g.uses[slow as usize] -= 1;
        f.fixed_slot_addresses.clear();
        assert!(nested(&g, &f, &c, false).is_none());
        f.fixed_slot_addresses.insert(addr);
        g.steps[10].ins.memory.as_mut().unwrap().offset = 8;
        assert!(nested(&g, &f, &c, false).is_none());
    }

    #[test]
    fn publication_only_discards_a_closed_static_storage_reload() {
        let seq = [
            WORDS[0], 0xf9400293, 0xf9400260, 0xf9405c00, // area = (*slot)->static_fields
            0xb4000041, 0xd65f03c0, WORDS[1], 0xaa1e03f5, 0x370000e8, 0xaa1303e0, WORDS[6],
            0xf9400260, WORDS[7], WORDS[8], 0xf9405c00, 0xaa1503fe, 0xb9400008, 0xd65f03c0,
        ];
        let (mut g, mut f) = fixture(&seq, 1 << 8);
        let addr = g.steps[1].written(19).unwrap();
        let slow = g.steps[11].written(0).unwrap();
        let area = g.steps[14].written(0).unwrap();
        let merged = g.blocks[4].phis.iter().find(|p| p.reg == 0).unwrap().id;
        f.fixed_slot_addresses.insert(addr);
        f.slots.insert(addr, "class".into());
        for v in [g.steps[2].written(0).unwrap(), slow] {
            f.class_slots.insert(v, 0x7000);
            f.derefs.insert(v, "class".into());
        }
        let mut c = class::Initializers::default();
        c.consumed.extend([slow, merged]);
        c.retired_phis.push(merged);
        assert!(nested(&g, &f, &c, false).is_none());
        c.consumed.insert(area);
        assert!(nested(&g, &f, &c, false).is_some(), "{}", g.dump());
        g.uses[area as usize] += 1;
        assert!(nested(&g, &f, &c, false).is_none());
        g.uses[area as usize] -= 1;
        g.steps[14].ins.memory.as_mut().unwrap().offset = 192;
        assert!(nested(&g, &f, &c, false).is_none());
    }

    #[test]
    fn publication_must_preserve_the_live_lanes_on_every_edge() {
        let detect = |save, restore, consumer| {
            let seq = [
                0xd10043ff, 0x1e2c1002, WORDS[0], WORDS[1], WORDS[2], 0x37000108, WORDS[4],
                WORDS[5], save, WORDS[6], restore, WORDS[7], WORDS[8], consumer, WORDS[9],
                0x910043ff, WORDS[10],
            ];
            let (g, f) = fixture(&seq, 1 << 32);
            let stack = crate::stack::Plan::new(&g, |_| Some(0));
            recognize(&g, &f, &stack, |_| Some(INIT)).is_some()
        };
        let save = 0x4ea21c48; // mov v8.16b,v2.16b
        let restore = 0x4ea81d02;
        let scalar = 0x1e214040; // fneg s0,s2
        let wide = 0x4ea21c40;
        assert!(detect(save, restore, scalar));
        assert!(!detect(save, restore, wide));
        assert!(!detect(save, 0x4ea91d22, scalar)); // restores from v9
        assert!(!detect(0x4ea11c28, restore, scalar)); // saves v1
        assert!(!detect(0x4ea21c50, 0x4eb01e02, scalar)); // volatile v16
        let spill = 0xbd0003e2; // str s2,[sp]
        let load = 0xbd4003e2;
        assert!(detect(spill, load, scalar));
        assert!(!detect(spill, load, wide));
        assert!(!detect(spill, 0xbd4007e2, scalar)); // different slot
        assert!(!detect(spill, 0xfd4003e2, scalar)); // overlapping double
    }
}
