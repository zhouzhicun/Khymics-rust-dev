//! Local protected calls (local) and complete-method catches with a shared, side-effect-free return tail.
//! Exception values and the normal result of a call never share SSA ids.
mod local;
mod whole;
use crate::{
    arm64::Flow,
    graph::{
        Graph, Step,
        exception::{Detached, ExceptionGraph, Wrapper},
    },
    helpers::destination,
    infer::reference,
    model::Model,
};

const RET: u32 = 0xd65f03c0;
const PAIR: u32 = 0x7c1f;

fn saved(pair: u32) -> Option<u32> {
    let (a, b) = (pair & 31, pair >> 10 & 31);
    (a != b && (19..=30).contains(&a) && (19..=30).contains(&b)).then(|| (1 << a) | (1 << b))
}

// Only stack saves whose exact inverse ends the method. Reject frame
// slots used for anything else, including nonvolatile local spills.
fn frame(ops: &[Step]) -> Option<(usize, u32)> {
    let last = ops.len().checked_sub(1)?;
    if ops[last].ins.word != RET {
        return None;
    }
    let first = ops.first()?.ins.word;
    let lr = 1 << 30;
    if first & !PAIR == 0xa9bf03e0 {
        let mask = saved(first)?;
        return (mask & lr != 0
            && ops[last.checked_sub(1)?].ins.word == 0xa8c103e0 | (first & PAIR))
            .then_some((1, mask));
    }
    if first != 0xf81e0ffe {
        return None;
    }
    let pair = ops.get(1)?.ins.word;
    let mask = saved(pair)?;
    (mask & lr == 0
        && pair & !PAIR == 0xa90103e0
        && ops[last.checked_sub(2)?].ins.word == 0xa94103e0 | (pair & PAIR)
        && ops[last - 1].ins.word == 0xf84207fe)
        .then_some((2, mask | lr))
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Value {
    Unknown,
    Parameter(usize),
    Zero,
}

fn copy(regs: &mut [Value; 32], w: u32, allowed: u32) -> Option<()> {
    let dst = (w & 31) as usize;
    if w & 0xffe0_ffe0 != 0xaa00_03e0 || (1 << dst) & allowed == 0 {
        return None;
    }
    regs[dst] = regs[(w >> 16 & 31) as usize];
    Some(())
}

// The exception can arise at any protected call. Track the intersection
// of incoming parameter identities in preserved registers across all of
// them. Do not reuse a value installed only after the last normal return.
fn incoming(ops: &[Step], saved: u32) -> Option<([Value; 32], usize)> {
    let mut regs = [Value::Unknown; 32];
    for (i, r) in regs[..8].iter_mut().enumerate() {
        *r = Value::Parameter(i);
    }
    regs[31] = Value::Zero;
    let mut at_call = None;
    let mut suffix = 0;
    for (i, s) in ops.iter().enumerate() {
        if matches!(s.ins.flow, Flow::Call(_)) {
            regs[..19].fill(Value::Unknown);
            let common = at_call.get_or_insert(regs);
            for (old, new) in common.iter_mut().zip(regs) {
                if *old != new {
                    *old = Value::Unknown;
                }
            }
            suffix = i + 1;
        } else {
            copy(&mut regs, s.ins.word, (saved & 0x1ff8_0000) | 0x3ffff)?;
        }
    }
    Some((at_call?, suffix))
}

pub(super) enum Clause {
    Exception(String),
    All,
    Report {
        class: String,
        method: String,
        result: String,
    },
}

// The first protected call may throw before it assigns an out parameter.
// A return from the catch would then violate definite assignment.
fn assigned_on_entry(info: Option<crate::native::TypeInfo>) -> bool {
    info.is_some_and(|ty| !ty.by_ref || ty.attributes & 3 != 2)
}

pub(super) fn recover(
    model: &Model<'_>,
    id: usize,
    g: &Graph,
    bytes: &[u8],
    eh: &ExceptionGraph,
) -> Option<Clause> {
    let method = &model.md.methods[id];
    if method.name.starts_with('.')
        || method
            .parameters
            .iter()
            .any(|p| !assigned_on_entry(model.info(p.type_index as u32)))
    {
        return None;
    }
    let dispatch = eh.shared_dispatch()?;
    reference_result(model, id, g, bytes, eh, &dispatch)
        .map(Clause::Exception)
        .or_else(|| whole::recover(model, id, g, bytes, eh, &dispatch))
}

fn reference_result(
    model: &Model<'_>,
    id: usize,
    g: &Graph,
    bytes: &[u8],
    eh: &ExceptionGraph,
    d: &crate::graph::exception::Dispatch,
) -> Option<String> {
    let ExceptionGraph::Decoded { edges, sites, .. } = eh else {
        return None;
    };
    let method = &model.md.methods[id];
    if g.blocks.len() != 1 || !reference(model, model.info(method.return_type as u32)?) {
        return None;
    }
    let ops = &g.steps;
    let (count, saved) = frame(ops)?;
    let begin = ops[0].ins.pc;
    let end = ops.len().checked_sub(count + 1)?;
    let body = ops.get(count..end)?;
    let (mut regs, suffix) = incoming(body, saved)?;
    if ops
        .iter()
        .enumerate()
        .any(|(i, s)| s.ins.pc != begin + i as u64 * 4)
    {
        return None;
    }
    let mut calls = body.iter().filter_map(|s| match s.ins.flow {
        Flow::Call(t) => Some((s.ins.pc, t)),
        _ => None,
    });
    // Every call must target a known managed method and have the same
    // catch contract, even if each site has a different branch veneer.
    let actions = &sites[edges.first()?.site].actions;
    for e in edges {
        let (pc, t) = calls.next()?;
        if pc != e.call || model.unique(t).is_none() {
            return None;
        }
    }
    let written = d.writes;
    if calls.next().is_some() || written & !(saved | 0x3ffff) != 0 {
        return None;
    }
    let code = Detached::new(begin, bytes, g);
    let mut pc = Wrapper {
        model,
        code: &code,
        sites,
    }
    .system_catch(d, actions)?;
    for (r, v) in regs.iter_mut().enumerate() {
        if written & (1 << r) != 0 {
            *v = Value::Unknown;
        }
    }
    // A catch may set X0 directly or enter a shared result copy before
    // the epilogue. No loads, calls or effects can be skipped here.
    let w = code.word(pc)?;
    if destination(pc, w, false).is_none() {
        copy(&mut regs, w, 1)?;
        pc += 4;
    }
    let join = destination(pc, code.word(pc)?, false)?;
    let tail = ops.get(count + suffix..=end)?;
    let start = tail.iter().position(|s| s.ins.pc == join)?;
    for s in &tail[start..tail.len() - 1] {
        copy(&mut regs, s.ins.word, 1)?;
    }
    match regs[0] {
        Value::Zero => Some("null".to_owned()),
        Value::Parameter(reg) => model
            .params(method)
            .into_iter()
            .find(|(r, _, t)| *r as usize == reg && *t == method.return_type)
            .map(|(_, name, _)| name),
        Value::Unknown => None,
    }
}

pub(super) fn wrap(body: &str, clause: &Clause) -> String {
    let mut s = String::from("    try\n    {\n");
    for line in body.trim_end().lines() {
        s.push_str("    ");
        s.push_str(line);
        s.push('\n');
    }
    s.push_str("    }\n    catch");
    let result = match clause {
        Clause::All => {
            s.push_str("\n    {");
            ""
        }
        Clause::Exception(result) => {
            s.push_str(" (global::System.Exception)\n    {");
            result.as_str()
        }
        Clause::Report {
            class,
            method,
            result,
        } => {
            s.push_str(&format!(" (global::System.Exception __caught)\n    {{\n        global::System.Runtime.CompilerServices.RuntimeHelpers.RunClassConstructor(typeof({class}).TypeHandle);\n        {class}.{method}(__caught);"));
            result.as_str()
        }
    };
    s.push_str("\n        return");
    if !result.is_empty() {
        s.push(' ');
        s.push_str(result);
    }
    s.push_str(";\n    }");
    s
}

#[cfg(test)]
mod tests {
    use super::*;
    const CALL: u32 = 0x94001000;
    #[test]
    fn early_catch_returns_require_assigned_parameters() {
        let ty = crate::native::TypeInfo {
            kind: 8,
            attributes: 2,
            by_ref: true,
            definition: None,
            data: 0,
        };
        assert!(!assigned_on_entry(Some(ty)));
        assert!(!assigned_on_entry(None));
        assert!(assigned_on_entry(Some(crate::native::TypeInfo {
            by_ref: false,
            ..ty
        })));
        assert!(assigned_on_entry(Some(crate::native::TypeInfo {
            attributes: 3,
            ..ty
        })));
    }
    fn graph(words: &[u32]) -> Graph {
        let bytes = words
            .iter()
            .copied()
            .flat_map(u32::to_le_bytes)
            .collect::<Vec<_>>();
        Graph::build(0x1000, &bytes, |_| 0, 1).unwrap()
    }
    #[test]
    fn catch_parameters_must_be_saved_before_every_call() {
        let g = graph(&[0xaa0103f3, CALL, CALL, 0xaa0003f3, RET]);
        let (mut v, k) = incoming(&g.steps[..4], 1 << 19).unwrap();
        assert_eq!(k, 3);
        assert_eq!((v[19], v[0]), (Value::Parameter(1), Value::Unknown));
        copy(&mut v, 0xaa1303e0, 1).unwrap();
        assert_eq!(v[0], Value::Parameter(1));
        let g = graph(&[0xaa0103f3, CALL, 0xaa0003f3, CALL, RET]);
        assert_eq!(
            incoming(&g.steps[..4], 1 << 19).unwrap().0[19],
            Value::Unknown
        );
        assert!(incoming(&g.steps[..4], 1 << 20).is_none());
        for bad in [0x2a0103f3, 0xf9400033, 0xd63f0100, 0x91000413] {
            let g = graph(&[bad, CALL, RET]);
            assert!(incoming(&g.steps[..2], 1 << 19).is_none());
        }
    }
    #[test]
    fn require_balanced_epilogue_and_no_extra_spills() {
        let g = graph(&[0xa9bf4ffe, CALL, 0xa8c14ffe, RET]);
        assert_eq!(frame(&g.steps), Some((1, (1 << 30) | (1 << 19))));
        for bad in [0xa8c153fe, 0xa8c24ffe, 0xa9414ffe] {
            assert!(frame(&graph(&[0xa9bf4ffe, CALL, bad, RET]).steps).is_none());
        }
    }
}
