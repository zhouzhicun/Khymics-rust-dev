//! Non-return is inferred from a verified runtime contract, never merely
//! from a missing RET. Names of managed exceptions come from the factory's
//! System namespace and class string, not the helper's position in the file.
use super::{Helper, Native, branch, sites::*, word};
use std::collections::HashSet;

const RAISE: Helper = Helper::new("il2cpp_codegen_raise_exception", 2, false);
const RAISE_ONE: Helper = Helper::new("il2cpp_raise_exception", 1, false);
const NULL_MESSAGE: Helper = Helper::new(
    "il2cpp_codegen_throw_null_reference_exception_message",
    1,
    false,
);
const NULL: Helper = Helper::new("il2cpp_codegen_throw_null_reference_exception", 0, false);
const BOUNDS: Helper = Helper::new(
    "il2cpp_codegen_throw_index_out_of_range_exception",
    0,
    false,
);
const MISMATCH: Helper = Helper::new(
    "il2cpp_codegen_throw_array_type_mismatch_exception",
    0,
    false,
);
const ZERO_SLOT: u32 = 0xf90003ff;
const MSG_SP: u32 = 0x910003e0;
const AUTH: u32 = 0xd50323bf;

fn literal(n: &Native<'_>, a: u64, text: &str) -> bool {
    n.bytes_at(a, text.len() + 1)
        .is_some_and(|s| s.strip_suffix(&[0]) == Some(text.as_bytes()))
}

// The public FromNameMsg adapts its message argument to the VM string
// representation. Require the same call target and the three original
// name arguments, as well as the literal namespace and exception class.
fn factory_targets(n: &Native<'_>, known: &Known) -> HashSet<u64> {
    let mut result = HashSet::new();
    for (&a, h) in known {
        if h.name != "il2cpp_exception_from_name_msg" {
            continue;
        }
        result.insert(a);
        let Some(b) = Body::read(n, a, 96) else {
            continue;
        };
        for (i, ops) in b.ops.windows(4).enumerate() {
            if ops[..3] == [0xaa1503e0, 0xaa1403e1, 0xaa1303e2]
                && let Some(target) = b.call(n, i + 3)
            {
                result.insert(target);
            }
        }
    }
    result
}

fn exception_message(
    n: &Native<'_>,
    start: u64,
    known: &Known,
    factories: &HashSet<u64>,
) -> Option<Helper> {
    let mut body = Body::read(n, start, 16)?;
    // A stack-local empty string may be constructed by a separate wrapper.
    let empty = matches!(
        body.ops.as_slice(),
        [
            ALLOC,
            SPILL,
            MSG_SP,
            ZERO_SLOT,
            _,
            0xf9400bfe,
            0x910083ff,
            RET
        ]
    );
    if empty {
        body = Body::read(n, body.call(n, 4)?, 16)?;
    }
    let ops = body.ops.as_slice();
    let (call, has_message) = if ops.starts_with(&[ALLOC, SPILL, ZERO_SLOT]) {
        (3, false)
    } else if matches!(ops.first(), Some(&SAVE_A) | Some(&SAVE_B)) {
        (
            if ops.get(1) == Some(&0xaa0003f3) {
                2
            } else {
                1
            },
            true,
        )
    } else {
        return None;
    };
    let tail = ops.get(call + 5..)?;
    let target = if has_message {
        if !matches!(
            tail,
            [0xaa1303e3, 0xa8c14ffe | 0xa8c17bf3, _]
                | [0xaa1303e3, 0xa8c14ffe | 0xa8c17bf3, AUTH, _]
        ) {
            return None;
        }
        body.jump(n, ops.len() - 1)?
    } else {
        if !matches!(
            tail,
            [0x910003e3, _, 0xf9400bfe, 0x910083ff, RET]
                | [0x910003e3, _, 0xf9400bfe, 0x910083ff, AUTH, RET]
        ) {
            return None;
        }
        body.call(n, call + 6)?
    };
    if !factories.contains(&target) {
        return None;
    }
    if call == 1 {
        let thunk = Body::read(n, body.call(n, call)?, 2)?;
        if !matches!(thunk.ops.as_slice(), [0xaa0003f3, _])
            || !thunk.jumps(n, 1, known, "il2cpp_get_corlib")
        {
            return None;
        }
    } else if !body.calls(n, call, known, "il2cpp_get_corlib") {
        return None;
    }
    let pc = body.pc + 4 * (call + 1) as u64;
    let fields = &ops[call + 1..call + 5];
    if !literal(n, pointer(pc, fields, 1)?, "System") {
        return None;
    }
    let class = pointer(pc, fields, 2)?;
    match (has_message && !empty, class) {
        (true, a) if literal(n, a, "NullReferenceException") => Some(NULL_MESSAGE),
        (false, a) if literal(n, a, "NullReferenceException") => Some(NULL),
        (false, a) if literal(n, a, "IndexOutOfRangeException") => Some(BOUNDS),
        (false, a) if literal(n, a, "ArrayTypeMismatchException") => Some(MISMATCH),
        _ => None,
    }
}

// A factory returns an exception object. It does not throw on its own.
fn mismatch_factory(n: &Native<'_>, b: &Body, known: &Known) -> Option<Helper> {
    let ops = &b.ops;
    if !matches!(
        ops.get(6..)?,
        [0xaa1f03e3, POP_LR, _] | [0xaa1f03e3, POP_LR, AUTH, _]
    ) || !b.calls(n, 1, known, "il2cpp_get_corlib")
        || !b.jumps(n, ops.len() - 1, known, "il2cpp_exception_from_name_msg")
    {
        return None;
    }
    let fields = &ops[2..6];
    if !literal(n, pointer(b.pc + 8, fields, 1)?, "System")
        || !literal(
            n,
            pointer(b.pc + 8, fields, 2)?,
            "ArrayTypeMismatchException",
        )
    {
        return None;
    }
    Some(Helper::new(
        "il2cpp_codegen_get_array_type_mismatch_exception",
        0,
        true,
    ))
}

fn rethrow(n: &Native<'_>, b: &Body, known: &Known) -> Option<Helper> {
    // Rethrow allocates a C++ exception containing the original pointer.
    if !matches!(
        b.ops.as_slice(),
        [
            SAVE_A | SAVE_B,
            0xaa0003f3,
            0x52800100,
            _,
            _,
            _,
            0xaa1f03e2,
            0xf9000013,
            _
        ]
    ) || !b.calls(n, 3, known, "__cxa_allocate_exception")
        || !b.calls(n, 8, known, "__cxa_throw")
    {
        return None;
    }
    let info = pointer(b.pc + 16, &b.ops[4..6], 1)?;
    exception_wrapper(n, info).then_some(Helper::new("il2cpp_codegen_rethrow", 1, false))
}

pub(crate) fn exception_wrapper(n: &Native<'_>, info: u64) -> bool {
    info.checked_add(8)
        .and_then(|p| n.pointer(p))
        .is_some_and(|a| literal(n, a, "22Il2CppExceptionWrapper"))
}

/// Static libunwind builds may not export _Unwind_Resume. Require an
/// exact FDE and its own failure path, including both diagnostic strings
/// passed to fprintf and the terminal call to the imported abort.
/// Use only to validate a cleanup tail, never to infer general call effects.
pub(crate) fn unwind_resume(n: &Native<'_>, known: &Known, target: u64) -> bool {
    if let Some(h) = known.get(&target) {
        return h.name == "_Unwind_Resume";
    }
    let Some(b) = Body::read(n, target, 96) else {
        return false;
    };
    let Some(i) = b.ops.len().checked_sub(13) else {
        return false;
    };
    let pc = b.pc + 4 * i as u64;
    let tail = &b.ops[i..];
    b.calls(n, i + 12, known, "abort")
        && b.call(n, i + 9).is_some()
        && b.call(n, i + 11).is_some()
        && pointer(pc, &tail[..8], 1).is_some_and(|a| literal(n, a, "libunwind: %s - %s\n"))
        && pointer(pc, &tail[..8], 2).is_some_and(|a| literal(n, a, "_Unwind_Resume"))
        && pointer(pc, &tail[..8], 3)
            .is_some_and(|a| literal(n, a, "_Unwind_Resume() can't return"))
}

fn named_call(n: &Native<'_>, b: &Body, known: &Known, factories: &HashSet<u64>) -> Option<Helper> {
    match b.ops.as_slice() {
        [PUSH_LR, _, ZERO_X1, _] if known.get(&b.call(n, 3)?) == Some(&RAISE) => {
            exception_message(n, b.call(n, 1)?, known, factories)
        }
        [PUSH_LR, _, _] if known.get(&b.call(n, 2)?) == Some(&RAISE_ONE) => {
            exception_message(n, b.call(n, 1)?, known, factories)
        }
        [PUSH_LR, _, _]
            if b.calls(n, 1, known, "__cxa_begin_catch")
                && b.calls(n, 2, known, "std_terminate") =>
        {
            Some(Helper::new("cxa_terminate_caught", 1, false))
        }
        [PUSH_LR, store, _]
            if store & 0xffc07fff == 0xa9007c1f && known.get(&b.call(n, 2)?) == Some(&RAISE) =>
        {
            Some(Helper::new(
                "il2cpp_codegen_raise_exception_reset_trace",
                2,
                false,
            ))
        }
        _ => None,
    }
}

pub(super) fn collect(n: &Native<'_>, s: &Sites, known: &mut Known) {
    let exports: Vec<_> = known
        .iter()
        .filter_map(|(&a, &h)| (h == RAISE_ONE).then_some(a))
        .collect();
    for a in exports {
        if let Some(b) = Body::read(n, a, 3)
            && matches!(b.ops.as_slice(), [PUSH_LR, ZERO_X1, _])
            && let Some(target) = branch(n, b.pc + 8, true)
            && super::plausible_vm_exit(n, target)
        {
            known.entry(target).or_insert(RAISE);
        }
    }
    for &a in &s.no_method {
        if let Some(b) = Body::read(n, a, 2)
            && let Some(t) = b.jump(n, 1)
            && known.get(&t) == Some(&RAISE)
        {
            known.entry(a).or_insert(RAISE_ONE);
        }
    }
    for &a in &s.saved {
        if let Some(p) = head(n, a)
            && word(n, p + 8) == Some(0x52800100)
            && let Some(b) = Body::read(n, a, 9)
            && let Some(h) = rethrow(n, &b, known)
        {
            known.entry(a).or_insert(h);
        }
    }
    let factories = factory_targets(n, known);
    for &a in &s.calls {
        if let Some(p) = head(n, a)
            && let Some(target) = branch(n, p + 4, true)
            && known
                .get(&target)
                .is_some_and(|h| h.name == "il2cpp_get_corlib")
            && let Some(body) = Body::read(n, a, 10)
            && let Some(helper) = mismatch_factory(n, &body, known)
        {
            known.entry(a).or_insert(helper);
        }

        if let Some(p) = head(n, a)
            && word(n, p + 8).is_some_and(|w| w == ZERO_X1 || w >> 26 == 0x25)
            && let Some(b) = Body::read(n, a, 4)
            && let Some(h) = named_call(n, &b, known, &factories)
        {
            known.entry(a).or_insert(h);
        }
    }
    for &a in &s.empty_message {
        if let Some(b) = Body::read(n, a, 5)
            && matches!(b.ops.as_slice(), [ALLOC, SPILL, MSG_SP, ZERO_SLOT, _])
            && let Some(t) = b.call(n, 4)
            && known.get(&t) == Some(&NULL_MESSAGE)
        {
            known.entry(a).or_insert(NULL);
        }
    }
    for &a in &s.calls {
        if let Some(p) = head(n, a)
            && let Some(t) = branch(n, p + 4, true)
            && let Some(&h) = known.get(&t)
            && h.noreturn()
            && n.function_end(a) == Some(p + 8)
        {
            known.entry(a).or_insert(h);
        }
    }
    for &a in &s.guards {
        if let Some(p) = head(n, a)
            && word(n, p) == Some(0xb4000040)
            && let Some(b) = Body::read(n, a, 4)
            && matches!(b.ops.as_slice(), [0xb4000040, RET, PUSH_LR, _])
            && let Some(t) = b.call(n, 3)
            && known.get(&t) == Some(&NULL)
        {
            known
                .entry(a)
                .or_insert(Helper::new("il2cpp_codegen_null_check", 1, true));
        }
    }
}
