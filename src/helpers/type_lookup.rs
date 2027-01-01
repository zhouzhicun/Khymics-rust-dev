//! Verify the IL2CPP typeof-by-name adapter. A second reflection invocation
//! is a null-result fallback only. Either exception skips directly to Raise.
use super::sites::{Body, Known};
use super::*;

fn adapter(words: &[u32]) -> bool {
    matches!(
        words,
        [
            0xd100c3ff,
            0xf9000bfe,
            0xa9024ff4,
            0xaa0103f3,
            0xaa0203e1,
            0xaa0003f4,
            _,
            0xf90007e0,
            0x910023e2,
            0x910063e3,
            0xaa1303e0,
            0xaa1f03e1,
            0xf9000fff,
            _,
            0xf9400fe8,
            0xb50001c8,
            0xb5000120,
            0x910023e2,
            0x910063e3,
            0xaa1303e0,
            0xaa1f03e1,
            0xf90007f4,
            _,
            0xf9400fe8,
            0xb50000a8,
            0xa9424ff4,
            0xf9400bfe,
            0x9100c3ff,
            0xd65f03c0,
            0xaa0803e0,
            0xaa1f03e1,
            _
        ]
    )
}

// The calling MethodInfo lives in X20 across the parser and string
// construction calls. W20 also destroys its high half. The fallback
// epilogue restores X20 and is not on the successful projection path.
fn preserves_caller(words: &[u32]) -> bool {
    words.iter().all(|&word| {
        let ins = crate::arm64::decode(word, 0x1000);
        ins.op != crate::arm64::Op::Opaque
            && ins.register_masks().1 & (1 << 20) == 0
            && matches!(
                ins.flow,
                crate::arm64::Flow::Next
                    | crate::arm64::Flow::Call(_)
                    | crate::arm64::Flow::Conditional(_)
                    | crate::arm64::Flow::Jump(_)
            )
    })
}

// Null bypass, parser failure and empty assembly test. The successful
// path appends ", " and callingMethod->klass->image->name.
fn qualified(n: &Native<'_>, pc: u64) -> Option<()> {
    if n.function_frame(pc)?.start != pc {
        return None;
    }
    let b = Body::read(n, pc, 256)?;
    let w = &b.ops;
    if w.get(8..14)?
        != [
            0xaa0003f3, 0xf900b7e8, 0xb4000620, 0xaa1303e0, 0xaa0103f4, 0x910203f5,
        ]
        || w.get(44..51)?
            != [
                0x360000e0, 0x3942c3e8, 0xf9405fe9, 0xd341fd0a, 0x7200011f, 0x9a890148, 0xb40002c8,
            ]
        || w.get(59) != Some(&0xaa1303f4)
        || w.get(64) != Some(&0xaa1403e0)
        || w.get(71) != Some(&0xd65f03c0)
    {
        return None;
    }
    b.call(n, 43)?;
    let (i, _) = w.windows(10).enumerate().skip(72).find(|(_, s)| {
        matches!(
            s,
            [
                _,
                _,
                0x910023e0,
                0x52800042,
                _,
                0xf9401288,
                0xf9400108,
                0xf9400101,
                0x910023e0,
                _
            ]
        )
    })?;
    if !preserves_caller(&w[13..=50]) || !preserves_caller(&w[72..i + 5]) {
        return None;
    }
    let sep = sites::pointer(b.pc.checked_add(4 * i as u64)?, &w[i..i + 2], 1)?;
    b.call(n, i + 4)?;
    b.call(n, i + 9)?;
    (n.bytes_at(sep, 2)? == b", ").then_some(())
}

pub(crate) fn verified(
    n: &Native<'_>,
    pc: u64,
    known: &Known,
    free: impl Fn(u64) -> bool,
) -> Option<()> {
    if !free(pc) || n.function_frame(pc)?.start != pc {
        return None;
    }
    let b = Body::read(n, pc, 32)?;
    if !adapter(&b.ops)
        || b.call(n, 13)? != b.call(n, 22)?
        || !b.calls(n, 13, known, "il2cpp_runtime_invoke")
        || !b.calls(n, 31, known, "il2cpp_codegen_raise_exception")
    {
        return None;
    }
    let inner = b.call(n, 6)?;
    if !free(inner) {
        return None;
    }
    qualified(n, inner)
}

#[test]
fn contextual_name_retry_and_both_exception_guards_are_mandatory() {
    let w = [
        0xd100c3ff, 0xf9000bfe, 0xa9024ff4, 0xaa0103f3, 0xaa0203e1, 0xaa0003f4, 0x94000001,
        0xf90007e0, 0x910023e2, 0x910063e3, 0xaa1303e0, 0xaa1f03e1, 0xf9000fff, 0x94000002,
        0xf9400fe8, 0xb50001c8, 0xb5000120, 0x910023e2, 0x910063e3, 0xaa1303e0, 0xaa1f03e1,
        0xf90007f4, 0x94000003, 0xf9400fe8, 0xb50000a8, 0xa9424ff4, 0xf9400bfe, 0x9100c3ff,
        0xd65f03c0, 0xaa0803e0, 0xaa1f03e1, 0x94000004,
    ];
    assert!(adapter(&w));
    for i in [3, 4, 5, 7, 9, 12, 14, 15, 16, 18, 21, 23, 24, 28, 29, 30] {
        let mut bad = w;
        bad[i] ^= 1;
        assert!(!adapter(&bad));
    }
}

#[test]
fn a_callers_assembly_cannot_be_inferred_after_replacing_the_method_info() {
    assert!(preserves_caller(&[0x94000001, 0x52800042, 0xf9401288]));
    for word in [0xaa1303f4, 0x2a1303f4, 0xf9401294, 0xd61f0080, 0x00000000] {
        assert!(!preserves_caller(&[word]));
    }
}
