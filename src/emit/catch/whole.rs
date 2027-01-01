//! A whole-method try with forward branches. Every effect in the body must
//! be a protected call. The landing pad can return through a shared epilogue
//! or restore the very same frame and tail-call end_catch.
use super::{Clause, PAIR, RET, saved};
use crate::{
    arm64::Flow,
    graph::{
        Graph, Step,
        exception::{Detached, Dispatch, ExceptionGraph, Wrapper},
    },
    helpers::destination,
    infer::reference,
    model::Model,
};

pub(super) struct Exit {
    pub mask: u32,
    pub restore: Vec<u32>,
    pub join: u64,
}

fn pure(w: u32, mask: u32) -> bool {
    // MOV (register) and MOVZ/MOVN; never SP, LR or unsaved registers.
    let dst = w & 31;
    (dst < 18 || mask & (1 << dst) != 0 && dst < 29)
        && (w & 0x7fe0_ffe0 == 0x2a00_03e0
            || (w & 0x3f80_0000 == 0x1280_0000 && (w >> 31 != 0 || w & (1 << 22) == 0)))
}

fn protected(
    ops: &[Step],
    calls: impl Iterator<Item = u64>,
    known: impl Fn(u64) -> Option<bool>,
) -> Option<Exit> {
    let first = &ops.first()?.ins;
    let mask = saved(first.word)?;
    if first.word & !PAIR != 0xa9bf03e0 || mask & (1 << 30) == 0 {
        return None;
    }
    let pop = 0xa8c103e0 | (first.word & PAIR);
    let mut join = None;
    let mut calls = calls;
    let mut terminal = false;
    for (i, s) in ops.iter().enumerate().skip(1) {
        let ins = &s.ins;
        if ins.pc != first.pc + i as u64 * 4 {
            return None;
        }
        terminal = false;
        match ins.flow {
            Flow::Call(t) if calls.next()? == ins.pc => terminal = known(t)?,
            Flow::Next if ins.word == pop && ops.get(i + 1)?.ins.word == RET => {
                if join.replace(ins.pc).is_some() {
                    return None;
                }
            }
            Flow::Return if ins.word == RET && ops[i - 1].ins.word == pop => terminal = true,
            Flow::Jump(t) | Flow::Conditional(t) if t > ins.pc => {
                // A branch straight to RET would bypass the frame restore.
                let k = usize::try_from((t - first.pc) / 4).ok()?;
                let target = &ops.get(k)?.ins;
                if target.pc != t || target.word == RET {
                    return None;
                }
            }
            Flow::Next if pure(ins.word, mask) => {}
            _ => return None,
        }
    }
    (terminal && calls.next().is_none()).then_some(Exit {
        mask,
        restore: vec![pop],
        join: join?,
    })
}

pub(super) fn constant(w: u32, kind: u8, is_ref: bool) -> Option<String> {
    if is_ref {
        return matches!(w, 0xaa1f03e0 | 0x2a1f03e0 | 0xd2800000 | 0x52800000)
            .then(|| "null".to_owned());
    }
    // MOVI D0, #0 clears the complete scalar return register.
    if w == 0x2f00e400 {
        return match kind {
            12 => Some("0.0F".to_owned()),
            13 => Some("0.0D".to_owned()),
            _ => None,
        };
    }
    let imm = w >> 5 & 0xffff;
    let value = match w & 0xffe0_001f {
        0x5280_0000 => imm as i32,
        0x1280_0000 => !(imm as i32),
        _ if w == 0x2a1f03e0 => 0,
        _ => return None,
    };
    match kind {
        2 if value == 0 || value == 1 => Some((value == 1).to_string()),
        8 => Some(value.to_string()),
        9 if value == -1 => Some("uint.MaxValue".into()),
        9 => Some(format!("{}u", value as u32)),
        _ => None,
    }
}

pub(super) fn recover(
    model: &Model<'_>,
    id: usize,
    g: &Graph,
    bytes: &[u8],
    eh: &ExceptionGraph,
    d: &Dispatch,
) -> Option<Clause> {
    let ExceptionGraph::Decoded { edges, .. } = eh else {
        return None;
    };
    let method = &model.md.methods[id];
    let ret = model.info(method.return_type as u32)?;
    if ret.by_ref {
        return None;
    }
    let exit = protected(&g.steps, edges.iter().map(|e| e.call), |t| {
        if model.unique(t).is_some() {
            return Some(false);
        }
        (model.helpers.get(&t)?.name == "il2cpp_codegen_throw_null_reference_exception")
            .then_some(true)
    })?;
    finish(model, id, g, bytes, eh, d, exit)
}

// A catch can enter the final AND W0, Wn, #1 using a default saved
// before the first branch. A copy after the last call changes only the
// normal result. Any earlier overwrite may reach an exceptional edge.
fn saved_bool(g: &Graph, join: u64, last: u64, available: u32) -> Option<u8> {
    // A later continuation cannot re-enter a protected call after
    // installing the ordinary result in the same register.
    if last >= join
        || g.steps
            .iter()
            .any(|s| matches!(s.ins.flow,Flow::Jump(t)|Flow::Conditional(t) if t <= s.ins.pc))
    {
        return None;
    }
    let and = g.steps.iter().find(|s| s.ins.pc == join)?.ins.word;
    let saved = (and >> 5 & 31) as u8;
    if and & !0x3e0 != 0x12000000 || !(19..=28).contains(&saved) || available & (1 << saved) == 0 {
        return None;
    }
    let mut source = None;
    for s in &g.steps {
        if s.ins.pc == last {
            return match s.ins.flow {
                Flow::Call(_) | Flow::CallIndirect => source,
                _ => None,
            };
        }
        if source.is_none() && s.ins.flow != Flow::Next {
            return None;
        }
        if s.written(saved).is_some() {
            let w = s.ins.word;
            let reg = (w >> 16 & 31) as u8;
            if source.is_some()
                || w & 0x7fe0_ffe0 != 0x2a00_03e0
                || reg >= 8
                || s.read(reg) != Some(u32::from(reg))
            {
                return None;
            }
            source = Some(reg);
        }
    }
    None
}

pub(super) fn finish(
    model: &Model<'_>,
    id: usize,
    g: &Graph,
    bytes: &[u8],
    eh: &ExceptionGraph,
    d: &Dispatch,
    exit: Exit,
) -> Option<Clause> {
    let ExceptionGraph::Decoded { edges, sites, .. } = eh else {
        return None;
    };
    let ret = model.info(model.md.methods[id].return_type as u32)?;
    if d.writes & !(exit.mask | 0x3ffff) != 0 {
        return None;
    }
    let code = Detached::new(g.steps[0].ins.pc, bytes, g);
    let wrapper = Wrapper {
        model,
        code: &code,
        sites,
    };
    let a = wrapper.accepted(d, &sites[edges.first()?.site].actions, |_| None)?;
    if exit.mask & (1 << a.saved) == 0 {
        return None;
    }
    let pc = a.pc;
    if ret.kind == 1 && code.word(pc)? == exit.restore[0] {
        let branch = restored(pc, &exit.restore, None, |p| code.word(p))?;
        let t = destination(branch, code.word(branch)?, false)?;
        if model.helpers.get(&t)?.name != "__cxa_end_catch"
            || wrapper.site(branch)?.landing_pad.is_some()
        {
            return None;
        }
        return Some(if a.object {
            Clause::All
        } else {
            Clause::Exception(String::new())
        });
    }
    if a.object {
        return None;
    }
    let mut p = pc;
    let report = code.word(p)? == 0xf9400000 | (a.saved << 5) | a.saved;
    if report {
        p += 4;
    }
    wrapper.call(p, "__cxa_end_catch")?;
    if wrapper.site(p)?.landing_pad.is_some() {
        return None;
    }
    p += 4;
    if !report && code.word(p).is_some_and(|v| v & 0x9f00001f == 0x90000000) {
        return property_fallback(&wrapper, p, &exit.restore, model.md.methods[id].return_type);
    }
    let effect = if report {
        let prefix = if code.word(p)? & 0xff00001f == 0xb4000000 | a.saved {
            let ty = wrapper.initialized_type(d.matched + 12)?;
            let text = super::message::prefix(&wrapper, p, a.saved, ty)?;
            if model.signature(id).contains("__message") {
                return None;
            }
            p += 52;
            Some(text)
        } else {
            None
        };
        let (class, reporter, next) =
            reporter(&wrapper, p, a.saved, &exit.restore, prefix.is_some())?;
        if model.signature(id).contains("__caught") {
            return None;
        }
        let Some(next) = next else {
            return (ret.kind == 1).then_some(Clause::Report {
                class,
                method: reporter,
                prefix,
                result: String::new(),
            });
        };
        p = next;
        Some((class, reporter, prefix))
    } else {
        None
    };
    // A message builder could clobber additional saved registers. Only
    // allow the proven direct reporter, with no message computation.
    if ret.kind == 2
        && let Some((class, method, None)) = &effect
        && let Some(target) = code.word(p).and_then(|word| destination(p, word, false))
        && target.checked_add(4) == Some(exit.join)
    {
        let available = exit.mask & !d.writes & !(1 << a.saved);
        let r = saved_bool(g, target, edges.last()?.call, available)?;
        let result =
            model
                .params(&model.md.methods[id])
                .into_iter()
                .find_map(|(reg, name, ty)| {
                    let t = model.info(ty as u32)?;
                    (r == reg && t.kind == 2 && !t.by_ref).then_some(name)
                })?;
        return Some(Clause::Report {
            class: class.clone(),
            method: method.clone(),
            result,
            prefix: None,
        });
    }
    let result = if ret.kind == 1 {
        if destination(p, code.word(p)?, false)? != exit.join {
            return None;
        }
        String::new()
    } else {
        fallback(g, p, exit.join, ret.kind, reference(model, ret), |pc| {
            code.word(pc)
        })?
    };
    Some(if let Some((class, method, prefix)) = effect {
        Clause::Report {
            class,
            method,
            result,
            prefix,
        }
    } else {
        Clause::Exception(result)
    })
}

// Normal and caught paths can share a single constant assignment just
// before the full epilogue. Account for any report above before returning
// the value. A detached assignment must explicitly jump to that epilogue.
fn fallback(
    g: &Graph,
    p: u64,
    join: u64,
    kind: u8,
    is_ref: bool,
    word: impl Fn(u64) -> Option<u32>,
) -> Option<String> {
    if p.checked_add(4) == Some(join) {
        let value = g.steps.iter().find(|s| s.ins.pc == p)?;
        return constant(value.ins.word, kind, is_ref);
    }
    let result = constant(word(p)?, kind, is_ref)?;
    let branch = p.checked_add(4)?;
    (destination(branch, word(branch)?, false)? == join).then_some(result)
}

// For a tail call every normal restore must reappear, in order. Its
// hidden MethodInfo clear can be interleaved with those restores.
fn restored(
    mut pc: u64,
    restore: &[u32],
    hidden: Option<u32>,
    word: impl Fn(u64) -> Option<u32>,
) -> Option<u64> {
    let mut clear = hidden.map(|r| 0xaa1f03e0 | r);
    for &pop in restore {
        if clear.is_some() && Some(word(pc)?) == clear {
            clear = None;
            pc += 4;
        }
        if word(pc)? != pop {
            return None;
        }
        pc += 4;
    }
    if let Some(zero) = clear {
        if word(pc)? != zero {
            return None;
        }
        pc += 4;
    }
    Some(pc)
}

// The inlined initializer is observable even if the following call
// throws. Require the flag test, exact class and three unprotected sites.
pub(super) fn initializer(w: &Wrapper<'_>, pc: u64, ty: u32, call: u64) -> Option<()> {
    let op = |i: u64| w.code.word(pc + i * 4);
    if w.initialized_type(pc)? != ty {
        return None;
    }
    w.call(pc + 20, "il2cpp_runtime_class_init")?;
    let load = op(3)?;
    let tmp = load & 31;
    if !(1..=17).contains(&tmp)
        || load & 0xffc0_03e0 != 0xb940_0000
        || i64::from(load >> 10 & 4095) * 4 != w.model.class_init_offset?
        || op(4)? != 0x35000040 | tmp
    {
        return None;
    }
    for p in [pc + 8, pc + 20, call] {
        if w.site(p)?.landing_pad.is_some() {
            return None;
        }
    }
    Some(())
}

// A handler may restore the frame and tail-call a public static getter.
// Match its property row, including the declaring-type relative index.
// No receiver or method argument can survive this form of the transfer.
fn getter_name<'a>(
    name: &'a str,
    flags: u16,
    index: i32,
    props: &[crate::metadata::PropertyDef],
) -> Option<&'a str> {
    let name = name.strip_prefix("get_")?;
    if flags & 0xc57 != 0x816 || index < 0 || name.is_empty() || crate::model::ident(name) != name {
        return None;
    }
    let mut same = props.iter().filter(|p| p.get == index || p.name == name);
    let p = same.next()?;
    (p.name == name && p.get == index && same.next().is_none()).then_some(name)
}

fn property_fallback(w: &Wrapper<'_>, pc: u64, restore: &[u32], ret: i32) -> Option<Clause> {
    use crate::model::ident;
    let m = w.model;
    let branch = restored(pc + 24, restore, Some(0), |p| w.code.word(p))?;
    let mid = m.unique(destination(branch, w.code.word(branch)?, false)?)?;
    let method = m.md.methods.get(mid)?;
    let class = m.typedef(method.declaring_type);
    let result = m.info(ret as u32)?;
    if method.return_type != ret
        || result.by_ref
        || result.kind == 1
        || method.generic_container != -1
        || !method.parameters.is_empty()
        || class.flags & 7 != 1
        || class.declaring_type != -1
        || class.generic_container != -1
        || class.namespace.is_empty()
        || ident(&class.name) != class.name
        || class.namespace.split('.').any(|n| ident(n) != n)
    {
        return None;
    }
    let idx = u32::try_from(mid).ok()?.checked_sub(class.method_start)?;
    if idx >= class.method_count {
        return None;
    }
    let start = class.property_start as usize;
    let props =
        m.md.properties
            .get(start..start + class.property_count as usize)?;
    let name = getter_name(&method.name, method.flags, idx as i32, props)?;
    initializer(w, pc, class.byval_type as u32, branch)?;
    let class = format!("global::{}.{}", class.namespace, class.name);
    Some(Clause::Property {
        result: format!("{class}.{name}"),
        class,
    })
}

// An accepted exception may be passed to a public static void method.
// Require its exact parameter type and the declaring class as the target
// of the preceding initialization. Fail closed on any other side effect.
fn reporter(
    w: &Wrapper<'_>,
    pc: u64,
    saved: u32,
    restore: &[u32],
    message: bool,
) -> Option<(String, String, Option<u64>)> {
    use crate::model::ident;
    let m = w.model;
    let op = |k: u64| w.code.word(pc + k * 4);
    let (target, call, next) = if op(7)? == 0xaa1f03e1
        && let Some(t) = destination(pc + 32, op(8)?, true)
    {
        (t, pc + 32, Some(pc + 36))
    } else {
        let branch = restored(pc + 28, restore, Some(1), |p| w.code.word(p))?;
        (
            destination(branch, w.code.word(branch)?, false)?,
            branch,
            None,
        )
    };
    let method = &m.md.methods[m.unique(target)?];
    let [param] = method.parameters.as_slice() else {
        return None;
    };
    if message {
        let arg = m.info(param.type_index as u32)?;
        if arg.by_ref || arg.kind != 28 {
            return None;
        }
    } else {
        w.system_exception(param.type_index as u32)?;
    }
    let ret = m.info(method.return_type as u32)?;
    let class = m.typedef(method.declaring_type);
    if method.flags & 0x817 != 0x16
        || method.generic_container != -1
        || ret.kind != 1
        || ret.by_ref
        || class.flags & 7 != 1
        || class.declaring_type != -1
        || class.generic_container != -1
        || class.namespace.is_empty()
        || ident(&method.name) != method.name
        || ident(&class.name) != class.name
        || class.namespace.split('.').any(|n| ident(n) != n)
    {
        return None;
    }
    initializer(w, pc, class.byval_type as u32, call)?;
    if op(6)? != 0xaa0003e0 | saved << 16 {
        return None;
    }
    Some((
        format!("global::{}.{}", class.namespace, class.name),
        method.name.to_string(),
        next,
    ))
}

#[cfg(test)]
mod tests {
    use super::*;
    const BODY: [u32; 7] = [
        0xa9bf4ffe, 0x94000100, 0x36000060, 0x52800021, 0x94000200, 0xa8c14ffe, RET,
    ];
    fn check(words: &[u32], calls: &[u64]) -> Option<Exit> {
        let bytes: Vec<u8> = words.iter().copied().flat_map(u32::to_le_bytes).collect();
        let g = Graph::build(0x1000, &bytes, |_| 0, 1).ok()?;
        protected(&g.steps, calls.iter().copied(), |_| Some(false))
    }

    #[test]
    fn every_effect_must_be_a_protected_call() {
        assert!(!pure(0x52c00000, 0));
        assert!(!pure(0x12e00000, 0));
        assert!(pure(0xd2c00000, 0));
        let calls = [0x1004, 0x1010];
        assert_eq!(check(&BODY, &calls).unwrap().join, 0x1014);
        for list in [&calls[..1], &calls[1..], &[0x1004, 0x100c, 0x1010]] {
            assert!(check(&BODY, list).is_none());
        }
        for op in [
            0xf9000020, 0xf9400020, 0xd63f0100, 0xaa0103fe, 0xaa0003f6, 0x910043ff,
        ] {
            let mut words = BODY;
            words[3] = op;
            assert!(check(&words, &calls).is_none());
        }
    }

    #[test]
    fn no_bypassed_restore_or_changed_frame() {
        for (i, w) in [
            (0, 0xa9be4ffe),
            (2, 0x36000080),
            (2, 0x36ffffe0),
            (5, 0xa8c153fe),
            (5, 0xa8c24ffe),
        ] {
            let mut words = BODY;
            words[i] = w;
            assert!(check(&words, &[0x1004, 0x1010]).is_none());
        }
    }

    #[test]
    fn exception_result_respects_return_abi() {
        assert_eq!(constant(0x12800000, 8, false).as_deref(), Some("-1"));
        assert_eq!(
            constant(0x12800000, 9, false).as_deref(),
            Some("uint.MaxValue")
        );
        assert_eq!(constant(0x52800020, 2, false).as_deref(), Some("true"));
        assert_eq!(constant(0xaa1f03e0, 0x12, true).as_deref(), Some("null"));
        for (w, t, r) in [
            (0x52800040, 2, false),
            (0x52800021, 8, false),
            (0x52800020, 0x12, true),
            (0x52800020, 10, false),
            (0x52800020, 12, false),
            (0x52a00020, 8, false),
        ] {
            assert!(constant(w, t, r).is_none());
        }
    }
}
#[test]
fn report_tail_needs_every_restore_and_exactly_one_hidden_clear() {
    let a = 0xa9414ff4;
    let b = 0xf84207fe;
    let zero = 0xaa1f03e1;
    for (ops, ok) in [
        ([zero, a, b], true),
        ([a, zero, b], true),
        ([a, b, zero], true),
        ([zero, b, a], false),
        ([a, b, 0xaa1f03e0], false),
        ([a, zero, zero], false),
        ([a, zero, b ^ 32], false),
    ] {
        assert_eq!(
            restored(0, &[a, b], Some(1), |pc| ops.get(pc as usize / 4).copied()) == Some(12),
            ok
        );
    }
}

#[test]
fn boolean_fallback_requires_stable_incoming_value_at_every_unwind() {
    const CALL: u32 = 0x94001000;
    for (index, word, mask, last, expected) in [
        (1, 0x2a0303f3, 1 << 19, 0x1010, Some(3)),
        (1, 0xaa0203f3, 1 << 19, 0x1010, Some(2)),
        (0, 0x2a0003e3, 1 << 19, 0x1010, None),
        (1, 0x2a0303f3, 0, 0x1010, None),
        (1, 0x2a0803f3, 1 << 19, 0x1010, None),
        (0, 0xb4000040, 1 << 19, 0x1010, None),
        (3, 0x2a0003f3, 1 << 19, 0x1010, None),
        (3, 0x2a0003f3, 1 << 19, 0x1008, Some(3)),
        (6, 0x12000660, 1 << 19, 0x1010, None),
        (6, 0x12000261, 1 << 19, 0x1010, None),
        (6, 0x12000260, 1 << 19, 0x101c, None),
        (5, 0x35ffffa0, 1 << 19, 0x1010, None),
        (4, 0xd503201f, 1 << 19, 0x1010, None),
    ] {
        let mut ops = [
            0xd503201f, 0x2a0303f3, CALL, 0xd503201f, CALL, 0x2a0003f3, 0x12000260, RET,
        ];
        ops[index] = word;
        let bytes = ops
            .into_iter()
            .flat_map(u32::to_le_bytes)
            .collect::<Vec<_>>();
        let g = Graph::build(0x1000, &bytes, |_| 0, 1).unwrap();
        assert_eq!(
            saved_bool(&g, 0x1018, last, mask),
            expected,
            "{index} {word:x}"
        );
    }
}

#[test]
fn fp_zero_requires_a_complete_lane_and_matching_destination() {
    assert_eq!(constant(0x2f00e400, 12, false).as_deref(), Some("0.0F"));
    assert_eq!(constant(0x2f00e400, 13, false).as_deref(), Some("0.0D"));
    for bad in [0x2f00e401, 0x2f00e420, 0xd2800000, 0x52800000] {
        assert_eq!(constant(bad, 12, false), None);
    }
    assert_eq!(constant(0x2f00e400, 8, false), None);
    assert_eq!(constant(0x2f00e400, 14, true), None);
}

#[test]
fn a_reporter_may_fall_through_to_the_exact_normal_default() {
    let make = |mov: u32| {
        let words = [mov, 0xa8c14ffe, 0xd65f03c0];
        Graph::build(
            0x1000,
            &words
                .into_iter()
                .flat_map(u32::to_le_bytes)
                .collect::<Vec<_>>(),
            |_| 0,
            0,
        )
        .unwrap()
    };
    let check = |op, p, j| fallback(&make(op), p, j, 29, true, |_| None);
    assert_eq!(check(0xaa1f03e0, 0x1000, 0x1004).as_deref(), Some("null"));
    assert_eq!(check(0xaa1f03e1, 0x1000, 0x1004), None);
    assert_eq!(check(0xaa1303e0, 0x1000, 0x1004), None);
    assert_eq!(check(0xaa1f03e0, 0x1000, 0x1008), None);
    assert_eq!(check(0xaa1f03e0, 0xffc, 0x1000), None);
    // Detached defaults must branch to the full epilogue.
    let detached = |branch| {
        fallback(&make(0xaa1f03e0), 0xff0, 0x1004, 29, true, |pc| match pc {
            0xff0 => Some(0xaa1f03e0),
            0xff4 => Some(branch),
            _ => None,
        })
    };
    assert_eq!(detached(0x14000004).as_deref(), Some("null"));
    assert_eq!(detached(0x14000005), None);
    assert_eq!(detached(0x94000004), None);
}

#[test]
fn fallback_requires_public_static_getter_and_unique_property_row() {
    let row = |name: &str, get: i32| crate::metadata::PropertyDef {
        name: name.into(),
        get,
        set: -1,
        attributes: 0,
        token: 0,
    };
    let name = "get_Default";
    assert_eq!(
        getter_name(name, 0x896, 3, &[row("Default", 3)]),
        Some("Default")
    );
    for (method, flags, index) in [
        (name, 0x806, 3),
        (name, 0x16, 3),
        (name, 0x856, 3),
        (name, 0x811, 3),
        (name, 0x816, 4),
        ("set_Default", 0x816, 3),
    ] {
        assert!(getter_name(method, flags, index, &[row("Default", 3)]).is_none());
    }
    for bad in [row("Default", 4), row("Other", 3)] {
        assert!(getter_name(name, 0x816, 3, &[row("Default", 3), bad]).is_none());
    }
}

#[test]
fn getter_tail_restores_the_frame_and_only_clears_x0_once() {
    let (a, b, zero, jump) = (0xa9414ff4, 0xa8c257fe, 0xaa1f03e0, 0x14000008);
    for (words, ok) in [
        ([a, zero, b, jump], true),
        ([zero, a, b, jump], true),
        ([a, b, zero, jump], true),
        ([a, zero + 1, b, jump], false),
        ([a, b, b, jump], false),
        ([a, zero, b, zero], false),
        ([b, zero, a, jump], false),
        ([a, zero, b, jump | 0x80000000], false),
    ] {
        let read = |p| words.get((p / 4) as usize).copied();
        let result =
            restored(0, &[a, b], Some(0), read).and_then(|p| destination(p, read(p)?, false));
        assert_eq!(result.is_some(), ok, "{words:x?}");
    }
}
