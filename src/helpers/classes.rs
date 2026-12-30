//! Corroborate class and generic-context helpers with their full fast/slow
//! protocol. No inference from helper location or a guessed class layout.
use super::{Helper, Native, sites::*, word};
use std::collections::HashSet;

const CLASS: Helper = Helper::new("il2cpp_codegen_init_class", 1, true);
const CONTEXT: Helper = Helper::new("il2cpp_codegen_initialize_method_context", 1, true);
const ISINST: Helper = Helper::new("il2cpp_codegen_isinst", 2, true);

/// If obj is null, or IsAssignableFrom(klass,obj->klass) succeeds, the
/// method returns obj. The final failed type check selects null.
fn isinst(ops: &[u32]) -> bool {
    let Some(
        [
            0xaa0003f3,
            test,
            0xf9400275,
            0xaa0103f4,
            0xaa0103e0,
            0xaa1503e1,
            call,
            success,
        ],
    ) = ops.get(3..11)
    else {
        return false;
    };
    if test & 0xff00001f != 0xb4000000 || call >> 26 != 0x25 || success & 0xfff8001f != 0x37000000 {
        return false;
    }
    let target = 4 + ((test >> 5) & 0x7ffff) as usize;
    if target < 12 || target != 10 + ((success >> 5) & 0x3fff) as usize {
        return false;
    }
    matches!(ops.get(target-1..),
        Some([0x9a9f0273,0xaa1303e0,a,b,0x9100c3ff,RET]|
             [0x9a9f0273,0xaa1303e0,a,b,0x9100c3ff,0xd50323bf,RET])
        if a&0xffc003e0==0xa94003e0 && b&0xffc003e0==0xa94003e0)
}

fn class_slow(n: &Native<'_>, b: &Body, known: &Known, inits: &HashSet<u64>) -> bool {
    let [
        SAVE_A | SAVE_B,
        0xaa0003f3,
        _,
        error,
        test,
        0xaa1303e0,
        0xa8c14ffe | 0xa8c17bf3,
        rest @ ..,
    ] = b.ops.as_slice()
    else {
        return false;
    };
    if !matches!(
        (error & 0xffc003ff, *test & 0xffff001f),
        (0xb9400260, 0x35000000) | (0xf9400260, 0xb5000000)
    ) {
        return false;
    }
    let tail = rest.strip_prefix(&[0xd50323bf]).unwrap_or(rest);
    let raise = match tail {
        [RET, _, ZERO_X1, _] => "il2cpp_codegen_raise_exception",
        [RET, _, _] => "il2cpp_raise_exception",
        _ => return false,
    };
    let handler = b.ops.len() - tail.len() + 1;
    if 4 + ((test >> 5) & 0x7ffff) as usize != handler
        || b.ops[handler] >> 26 != 0x25
        || !b.calls(n, b.ops.len() - 1, known, raise)
    {
        return false;
    }
    b.call(n, 2).is_some_and(|t| inits.contains(&t))
}

/// Two checks around a synchronized lookup. The load-acquire and release
/// store must address the same field. The following member provides the
/// generic method needed to build this method's runtime generic context.
fn context_field(ops: &[u32]) -> Option<u32> {
    let &first = ops.get(2)?;
    if first & 0xffc003ff != 0xf9400014
        || ops.get(3) != Some(&0xd50339bf)
        || ops.get(4)? & 0xff00001f != 0xb5000014
    {
        return None;
    }
    let offset = first & 0x3ffc00;
    if offset == 0 || !ops[5..ops.len().min(9)].contains(&0xaa0003f3) {
        return None;
    }
    let second = ops.windows(3).position(|w| {
        w[0] == 0xf9400274 | offset
            && w[1] & 0xff00001f == 0xb5000014
            && w[2] & 0xffffffe0 == 0xf9400260 | (offset + 0x400)
    })?;
    if second <= 5
        || !ops[second + 3..].windows(3).any(|w| {
            (w[..2] == [DMB, 0xaa0003f4] || w[..2] == [0xaa0003f4, DMB])
                && w[2] == 0xf9000260 | offset
        })
    {
        return None;
    }
    Some(offset)
}

/// Reconstruct an Il2CppGenericMethod argument (definition, class_inst,
/// method_inst) from the virtual method and a second, inflated method.
/// An uninflated first method contributes a null class_inst.
fn generic_virtual(ops: &[u32]) -> bool {
    let [
        flags,
        0x37080068,
        0xaa1f03e8,
        0x14000003,
        class,
        0xa9402120,
        0xd100c3ff,
        method,
        0xa900a3e0,
        0x910023e0,
        0xf9400929,
        0xa901fbe9,
        call,
        0xf94013fe,
        0x9100c3ff,
        end @ ..,
    ] = ops
    else {
        return false;
    };
    let flags_offset = (flags >> 10) & 4095;
    let context_offset = ((class >> 10) & 4095) * 8;
    flags & 0xffc003ff == 0x39400008
        && class & 0xffc003ff == 0xf9400009
        && *method == *class | 0x20
        && flags_offset == context_offset + 19
        && call >> 26 == 0x25
        && matches!(end, [RET] | [0xd50323bf, RET])
}

pub(super) fn collect(n: &Native<'_>, s: &Sites, known: &mut Known, mut inits: HashSet<u64>) {
    // Corroborate the class bit guard with the exported readiness test.
    for &a in &s.guards {
        let Some(b) = Body::read(n, a, 4) else {
            continue;
        };
        if let [load, 0x37000048, _, RET] = b.ops.as_slice()
            && load & 0xffc003ff == 0x39400008
            && let Some(slow) = b.jump(n, 2)
            && let Some(body) = Body::read(n, slow, 12)
            && let Some(init) = body.call(n, 2)
            && let Some(p) = head(n, init)
            && word(n, p + 8) == Some(*load)
            && word(n, p + 12).is_some_and(|w| w & 0xfff8001f == 0x37080008)
            && known.iter().any(|(&start, h)| {
                h.name == "il2cpp_class_is_inited"
                    && Body::read(n, start, 3).is_some_and(|f| f.ops == [*load, 0x53010500, RET])
            })
        {
            inits.insert(init);
        }
    }
    let mut contexts = std::collections::HashMap::new();
    for &a in &s.saved {
        let Some(b) = Body::read(n, a, 12) else {
            continue;
        };
        if class_slow(n, &b, known, &inits) {
            known.entry(a).or_insert(CLASS);
        } else if matches!(
            b.ops.as_slice(),
            [
                SAVE_A | SAVE_B,
                0xaa0003f3,
                _,
                0xaa1303e0,
                0xa8c14ffe | 0xa8c17bf3,
                RET
            ] | [
                SAVE_A | SAVE_B,
                0xaa0003f3,
                _,
                0xaa1303e0,
                0xa8c14ffe | 0xa8c17bf3,
                0xd50323bf,
                RET
            ]
        ) && let Some(t) = b.call(n, 2)
            && let Some(core) = Body::read(n, t, 48)
            && let Some(field) = context_field(&core.ops)
        {
            known.entry(a).or_insert(CONTEXT);
            contexts.insert(a, field);
        }
    }
    for &a in &s.generic_lookup {
        if let Some(b) = Body::read(n, a, 17)
            && generic_virtual(&b.ops)
            && b.call(n, 12).is_some()
        {
            known.entry(a).or_insert(Helper::new(
                "il2cpp_codegen_get_generic_virtual_method",
                2,
                true,
            ));
        }
    }
    for &a in &s.isinst {
        if let Some(b) = Body::read(n, a, 128)
            && isinst(&b.ops)
            && b.calls(n, 9, known, "il2cpp_class_is_assignable_from")
        {
            known.entry(a).or_insert(ISINST);
        }
    }
    for &a in &s.guards {
        let Some(b) = Body::read(n, a, 4) else {
            continue;
        };
        match b.ops.as_slice() {
            [load, 0x37000048, _, RET]
                if load & 0xffc003ff == 0x39400008
                    && b.jump(n, 2).and_then(|t| known.get(&t)) == Some(&CLASS) =>
            {
                known.entry(a).or_insert(CLASS);
            }
            [load, 0xb4000048, RET, _]
                if b.jump(n, 3)
                    .and_then(|t| contexts.get(&t))
                    .is_some_and(|off| *load == 0xf9400008 | *off) =>
            {
                known.entry(a).or_insert(CONTEXT);
            }
            [load, 0x34000048, RET, _]
                if load & 0xffc003ff == 0xb9400008
                    && b.jumps(n, 3, known, "il2cpp_runtime_class_init") =>
            {
                known.entry(a).or_insert(Helper::new(
                    "il2cpp_codegen_runtime_class_init_guarded",
                    1,
                    false,
                ));
            }
            _ => {}
        }
    }
}

/// Exact pairs of (slow target, unsigned load encoding) and their guarded
/// entry point. A helper name alone does not prove the tested field, bit,
/// or fast-path result. Use only helpers retained by final symbol filtering.
pub(crate) fn guarded_initializers(
    n: &Native<'_>,
    known: &Known,
) -> std::collections::HashMap<(u64, u32), u64> {
    let mut entries = std::collections::HashMap::new();
    for (&pc, &h) in known {
        if !matches!(
            h.name,
            "il2cpp_codegen_init_class"
                | "il2cpp_codegen_initialize_method_context"
                | "il2cpp_codegen_runtime_class_init_guarded"
        ) {
            continue;
        }
        let Some(b) = Body::read(n, pc, 4) else {
            continue;
        };
        let Some((index, callee)) = guarded_target(h, &b.ops) else {
            continue;
        };
        if b.pc != pc {
            continue;
        }
        if let Some(slow) = b.jump(n, index)
            && slow != pc
            && known.get(&slow) == Some(&callee)
        {
            let key = (slow, b.ops[0] & 0xfffffc00);
            let p = entries.entry(key).or_insert(pc);
            *p = (*p).min(pc);
        }
    }
    entries
}

fn guarded_target(h: Helper, body: &[u32]) -> Option<(usize, Helper)> {
    let (index, callee) = match body {
        [load, 0x37000048, _, RET] if h == CLASS && load & 0xffc003ff == 0x39400008 => (2, CLASS),
        [load, 0xb4000048, RET, _] if h == CONTEXT && load & 0xffc003ff == 0xf9400008 => {
            (3, CONTEXT)
        }
        [load, 0x34000048, RET, _]
            if h == Helper::new("il2cpp_codegen_runtime_class_init_guarded", 1, false)
                && load & 0xffc003ff == 0xb9400008 =>
        {
            (3, Helper::new("il2cpp_runtime_class_init", 1, false))
        }
        _ => return None,
    };
    (body[index] >> 26 == 5).then_some((index, callee))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn guarded_entry_requires_the_complete_wrapper_and_signature() {
        let runtime = Helper::new("il2cpp_codegen_runtime_class_init_guarded", 1, false);
        let slow = Helper::new("il2cpp_runtime_class_init", 1, false);
        for (h, ops, branch, target) in [
            (CLASS, [0x3944d408, 0x37000048, 0x14000080, RET], 2, CLASS),
            (
                CONTEXT,
                [0xf9401808, 0xb4000048, RET, 0x14000080],
                3,
                CONTEXT,
            ),
            (runtime, [0xb940e008, 0x34000048, RET, 0x14000080], 3, slow),
        ] {
            assert_eq!(guarded_target(h, &ops), Some((branch, target)));
            assert_eq!(guarded_target(h, &ops[..3]), None);
            assert_eq!(
                guarded_target(h, &[ops[0], ops[1], ops[2], ops[3], RET]),
                None
            );
            assert_eq!(
                guarded_target(Helper::new(h.name, 1, !h.returns), &ops),
                None
            );
            for (i, delta) in [
                (0, 32),
                (0, 1),
                (1, 0x01000000),
                (1, 32),
                (branch, 0x80000000),
                (5 - branch, 1),
            ] {
                let mut bad = ops;
                bad[i] ^= delta;
                assert_eq!(guarded_target(h, &bad), None);
            }
        }
    }

    #[test]
    fn generic_method_requires_matching_context_offsets_and_both_arguments() {
        let ops = [
            0x39414c08, 0x37080068, 0xaa1f03e8, 0x14000003, 0xf9402009, 0xa9402120, 0xd100c3ff,
            0xf9402029, 0xa900a3e0, 0x910023e0, 0xf9400929, 0xa901fbe9, 0x94000001, 0xf94013fe,
            0x9100c3ff, RET,
        ];
        assert!(generic_virtual(&ops));
        for i in [0, 4, 7, 10] {
            let mut altered = ops;
            altered[i] ^= 0x400;
            assert!(!generic_virtual(&altered));
        }
        let mut tail = ops;
        tail[12] = 0x14000001;
        assert!(!generic_virtual(&tail));
        assert!(!generic_virtual(&ops[..15]));
    }

    #[test]
    fn repeated_loads_and_publish_must_use_the_same_context() {
        let ops = [
            0, 0, 0xf9401c14, 0xd50339bf, 0xb5000214, 0xaa0003f3, 0xf9401e74, 0xb50000f4,
            0xf9402260, DMB, 0xaa0003f4, 0xf9001e60,
        ];
        assert_eq!(context_field(&ops), Some(0x1c00));
        for i in [2, 6, 8, 11] {
            let mut altered = ops;
            altered[i] ^= 0x400;
            assert!(context_field(&altered).is_none());
        }
        assert!(context_field(&ops[..5]).is_none());
    }

    #[test]
    fn isinst_checks_both_branch_destinations_and_nullable_result() {
        let ops = [
            0xd100c3ff, 0xa90157fe, 0xa9024ff4, 0xaa0003f3, 0xb4000120, 0xf9400275, 0xaa0103f4,
            0xaa0103e0, 0xaa1503e1, 0x94000005, 0x37000060, 0xeb14011f, 0x9a9f0273, 0xaa1303e0,
            0xa9424ff4, 0xa94157fe, 0x9100c3ff, RET,
        ];
        assert!(isinst(&ops));
        for i in [4, 7, 8, 10, 12, 13] {
            let mut altered = ops;
            altered[i] ^= 32;
            assert!(!isinst(&altered));
        }
    }
}
