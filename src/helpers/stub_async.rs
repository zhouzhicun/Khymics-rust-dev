//! Runtime delegate entry points. Only accept a complete bounded thunk
//! and VM function called from a corresponding CLR delegate declaration.
//! Keep these as real runtime calls, including the EndInvoke exception arm.
use super::{
    Helper, Native,
    sites::{Body, Known},
    unwind_resume,
};
use crate::metadata::Metadata;

const BEGIN: Helper = Helper::new("il2cpp_codegen_delegate_begin_invoke", 4, true);
const END: Helper = Helper::new("il2cpp_codegen_delegate_end_invoke", 2, true);
const BL: u32 = 0x94000000;
const START: &[u32] = &[
    // Save frame, obtain delegate.method and its parameter count.
    0xd10143ff, 0xa9025ffe, 0xa90357f6, 0xa9044ff4, 0xf9401408, 0xaa0103f6, 0xaa0003f3, 0x52800101,
    0x39414917, 0xaa0303f4, 0xaa0203f5,
    // Allocate count + 2 pointers, copying the arguments in source order.
    0x91000ae8, 0xd37df100, 0xa90123e8, BL, 0xf90007e0, 0x34000157, 0x2a1703e9, 0xaa1f03e8,
    0xd37df129, 0xf8686aca, 0xf828680a, 0xf94007e0, 0x91002108, 0xeb08013f, 0x54ffff61,
    // Append callback and state. Dispatch with the same method and argv.
    0xf8377815, 0xf94007e8, 0x8b170d08, 0xf9000514, BL, 0xf9401662, 0xf94007e3, 0xaa1303e1, BL,
    // Free argv, preserving either the result or an exception for unwinding.
    0xaa0003f3, 0x910023e0, BL, 0xaa1303e0, 0xa9444ff4, 0xa94357f6, 0xa9425ffe, 0x910143ff,
    0xd65f03c0, 0xaa0003f3, 0x910023e0, BL, 0xaa1303e0, BL,
];
const FINISH: &[u32] = &[
    // Pass addresses of both byref results and the exception slot.
    0xd10183ff, 0xf9000bfe, 0xa90267fa, 0xa9035ff8, 0xa90457f6, 0xa9054ff4, 0xaa0103f3, 0x910063e1,
    0x910023e2, 0xaa0003f5, BL,
    // Rethrow before any output stores. Skip copy-back for null argv.
    0xf94007e8, 0xb5000568, 0xaa0003f4, 0xb4000433, 0xf94012a8, 0xf9401517, 0x39414ae8, 0x340003a8,
    0xf9400fe9, 0xaa1f03f8, 0xaa1f03f9, 0x9100813a,
    // Walk parameter metadata. Only a byref parameter advances the output index.
    0xf9401ae9, 0xf8797920, 0x39402c09, 0x36280249, BL, 0xb9402808, 0x37f800a8,
    // Store a reference directly, or unbox and copy the value's payload.
    0xf8787b48, 0xf8787a69, 0xf9000128, 0x14000009, 0xaa0003f5, 0xf8787b40, 0xf8787a76, BL,
    0xb9810aa2, 0xaa0003e1, 0xaa1603e0, BL, 0x39414ae8, 0x91000718, 0x91000739, 0xeb28033f,
    0x54fffd23,
    // Preserve the boxed result on success. The exception arm has no return.
    0xaa1403e0, 0xa9454ff4, 0xa94457f6, 0xa9435ff8, 0xa94267fa, 0xf9400bfe, 0x910183ff, 0xd65f03c0,
    0xaa0803e0, BL,
];
fn matches_body(ops: &[u32], pattern: &[u32]) -> bool {
    ops.len() == pattern.len()
        && ops.iter().zip(pattern).all(|(&op, &p)| {
            if p == BL {
                op >> 26 == BL >> 26
            } else {
                op == p
            }
        })
}

fn verify(n: &Native<'_>, known: &Known, addr: u64, kind: Helper) -> Option<()> {
    if n.function_range(addr)? != (addr..addr.checked_add(4)?) {
        return None;
    }
    let vm = super::branch(n, addr, false)?;
    if n.function_range(vm)?.start != vm {
        return None;
    }
    let pattern = if kind == BEGIN { START } else { FINISH };
    let b = Body::read(n, vm, pattern.len())?;
    if !matches_body(&b.ops, pattern) {
        return None;
    }
    for (i, &p) in pattern.iter().enumerate() {
        if p == BL {
            b.call(n, i)?;
        }
    }
    let verified = if kind == BEGIN {
        b.call(n, 37)? == b.call(n, 46)? && unwind_resume(n, known, b.call(n, 48)?)
    } else {
        b.calls(n, 27, known, "il2cpp_class_from_type")
            && b.calls(n, 37, known, "il2cpp_object_unbox")
            && b.calls(n, 41, known, "memcpy")
            && b.calls(n, 56, known, "il2cpp_raise_exception")
    };
    verified.then_some(())
}

fn family(md: &Metadata<'_>, n: &Native<'_>, owner: usize) -> Option<usize> {
    let d = md.types.get(owner)?;
    let start = d.method_start as usize;
    let [ctor, invoke, begin, end] = md.methods.get(start..start + d.method_count as usize)? else {
        return None;
    };
    if d.flags & 0x1a0 != 0x100 || d.bitfield & 3 != 0 || d.field_count != 0 {
        return None;
    }
    let named = |index: i32, name: &str| -> Option<()> {
        let t = n.type_info(index as u32)?;
        let id = t.definition?;
        let cls = md.types.get(id as usize)?;
        if !md.images.iter().any(|image| {
            matches!(
                image.name.as_str(),
                "mscorlib.dll" | "System.Private.CoreLib.dll"
            ) && id >= image.type_start
                && id - image.type_start < image.type_count
        }) {
            return None;
        }
        (t.kind == 0x12 && !t.by_ref && cls.name == name && cls.namespace == "System").then_some(())
    };
    named(d.parent_type, "MulticastDelegate")?;
    for (f, name, flags) in [
        (ctor, ".ctor", 0x1886),
        (invoke, "Invoke", 0x1c6),
        (begin, "BeginInvoke", 0x1c6),
        (end, "EndInvoke", 0x1c6),
    ] {
        if f.name != name
            || f.flags != flags
            || f.impl_flags != 3
            || f.declaring_type as usize != owner
            || f.generic_container != -1
        {
            return None;
        }
    }
    let [target, method] = ctor.parameters.as_slice() else {
        return None;
    };
    let [params @ .., callback, state] = begin.parameters.as_slice() else {
        return None;
    };
    let [refs @ .., result] = end.parameters.as_slice() else {
        return None;
    };
    named(callback.type_index, "AsyncCallback")?;
    named(begin.return_type, "IAsyncResult")?;
    for (id, kind) in [
        (target.type_index, 0x1c),
        (method.type_index, 0x18),
        (ctor.return_type, 1),
    ] {
        let t = n.type_info(id as u32)?;
        if t.by_ref || t.kind != kind {
            return None;
        }
    }
    if target.type_index != state.type_index
        || result.type_index != begin.return_type
        || invoke.return_type != end.return_type
        || !params
            .iter()
            .map(|p| p.type_index)
            .eq(invoke.parameters.iter().map(|p| p.type_index))
    {
        return None;
    }
    let mut outputs = refs.iter();
    for p in &invoke.parameters {
        if n.type_info(p.type_index as u32)?.by_ref && outputs.next()?.type_index != p.type_index {
            return None;
        }
    }
    outputs.next().is_none().then_some(start)
}

pub(crate) fn collect(
    md: &Metadata<'_>,
    n: &Native<'_>,
    addresses: &[Option<u64>],
    known: &mut Known,
) {
    if !matches!(md.version, 29 | 31) {
        return;
    }
    // A class name or shared preamble alone cannot identify the runtime ABI.
    let mut seen = std::collections::HashSet::new();
    for i in 0..md.types.len() {
        let Some(start) = family(md, n, i) else {
            continue;
        };
        for (index, kind) in [(start + 2, BEGIN), (start + 3, END)] {
            let Some(&Some(pc)) = addresses.get(index) else {
                continue;
            };
            if n.function_range(pc).is_none_or(|r| r.start != pc) {
                continue;
            }
            let Some(body) = Body::read(n, pc, 512) else {
                continue;
            };
            for i in 0..body.ops.len() {
                let Some(target) = body.call(n, i) else {
                    continue;
                };
                if !known.contains_key(&target)
                    && seen.insert((target, kind.args))
                    && verify(n, known, target, kind).is_some()
                {
                    known.insert(target, kind);
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn both_profiles_require_the_entire_argv_and_exception_paths() {
        for pattern in [START, FINISH] {
            let valid = pattern
                .iter()
                .map(|&op| if op == BL { 0x97ff1234 } else { op })
                .collect::<Vec<_>>();
            assert!(matches_body(&valid, pattern));
            assert!(!matches_body(&valid[..valid.len() - 1], pattern));
            for i in 0..valid.len() {
                let mut bad = valid.clone();
                // Wrong register/offset/edge, or tail transfer instead of BL.
                bad[i] ^= if pattern[i] == BL { 1 << 31 } else { 1 };
                assert!(!matches_body(&bad, pattern), "{i}");
            }
        }
        assert_eq!((BEGIN.args, END.args), (4, 2));
        assert!(!BEGIN.noreturn() && !END.noreturn());
    }
}
