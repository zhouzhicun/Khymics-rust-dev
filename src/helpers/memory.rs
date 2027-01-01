//! Whole-body summaries for outlined memory operations. Only apply a
//! signature after checking the failure paths and all callees as well.
mod nullable;
use super::{DIRTY, Helper, Native, sites::*, word};
pub(crate) use nullable::UNBOX;

pub(crate) const FENCE: Helper = Helper::new("il2cpp_codegen_memory_barrier", 0, false);
pub(crate) const STORE: Helper = Helper::new("il2cpp_codegen_array_store_ref", 3, false);
pub(crate) const CHECK: Helper = Helper::new("il2cpp_codegen_array_store_check", 2, false);
pub(crate) const LOAD: Helper = Helper::new("il2cpp_codegen_array_load_u64", 2, true);
pub(crate) const SLOT: Helper = Helper::new("il2cpp_codegen_array_address_8", 2, true);
pub(crate) const CAS: Helper = Helper::new("il2cpp_codegen_compare_exchange_ref", 3, true);
const FIELD: Helper = Helper::new("il2cpp_codegen_instance_field_address", 2, true);
const LENGTH: u32 = 0xb9401808;
const CMP: u32 = 0x6b08003f;
const BOUNDS: u32 = 0x540000a2;

pub(super) fn candidate(a: u32, b: u32, c: u32) -> bool {
    exclusive_prefix(a, b, c)
        || matches!(
            (a, b, c),
            (0xa9be57fe, 0xa9014ff4, 0xf9404028)
                | (DMB, RET, _)
                | (LENGTH, CMP, BOUNDS)
                | (PUSH_LR, LENGTH, CMP)
                | (PUSH_LR, 0xb40000e1, 0xf9400008)
                | (0xf81e0ffe, 0xa9014ff4, 0xaa0003f4)
                | (0xf9400829, 0xb980182a, 0x928001e8)
                | (0xf9400828, 0xb9801829, 0xb9402908)
        )
}

// An inlined LL/SC compare-exchange can implement the same helper as
// the outlined LSE/LL-SC dispatch below. Derive the scratch registers
// from the producer, then check their dataflow through both exits.
// x0 = address, x1 = replacement, x2 = expected. Only caller-saved
// temporaries may be clobbered; the old value survives dirty marking.
fn exclusive_prefix(save: u32, read: u32, cmp: u32) -> bool {
    let old = read & 31;
    let spill = (save >> 10) & 31;
    (19..=28).contains(&spill)
        && save == 0xa9bf03fe | spill << 10
        && (3..=17).contains(&old)
        && read == 0xc85ffc00 | old
        && cmp == 0xeb02001f | old << 5
}

fn exclusive_cas(ops: &[u32]) -> bool {
    let [
        save,
        read,
        cmp,
        0x540000a1,
        store,
        retry,
        yes,
        0x14000003,
        0xd5033f5f,
        no,
        DMB,
        test,
        select,
        call,
        result,
        pop,
        RET,
    ] = *ops
    else {
        return false;
    };
    let status = (store >> 16) & 31;
    let spill = (save >> 10) & 31;
    let old = read & 31;
    let flag = yes & 31;
    exclusive_prefix(save, read, cmp)
        && (3..=17).contains(&status)
        && status != old
        && store == 0xc800fc01 | status << 16
        // Failed exclusive store must retry from the acquire load.
        && retry == 0x35ffff80 | status
        && (3..=17).contains(&flag)
        && flag != old
        && yes == 0x52800020 | flag
        && matches!(no & !31, 0x2a1f03e0 | 0x52800000)
        && no & 31 == flag
        && test == 0x7100001f | flag << 5
        && select == 0x9a801040 | old << 16 | spill
        && call >> 26 == 0x25
        && result == 0xaa0003e0 | spill << 16
        && pop == 0xa8c103fe | spill << 10
}

// Both the LSE and exclusive paths must implement exactly
// old = *x2; if (old == x0) *x2 = x1; return old.
// The dispatch byte only selects between equivalent implementations.
fn cas_leaf(ops: &[u32]) -> bool {
    matches!(ops, [page,flag,0x34000070,0xc8e0fc41,RET,
        0xaa0003f0,0xc85ffc40,0xeb10001f,0x54000061,0xc811fc41,0x35ffff91,RET]
        if page & 0x9f00001f == 0x90000010 && flag & 0xffc003ff == 0x39400210)
}

fn classify(
    ops: &[u32],
    target: impl Fn(usize, bool) -> Option<Helper>,
    atomic: impl Fn(usize) -> bool,
) -> Option<Helper> {
    let bounds =
        |i| target(i, true).and_then(Helper::exception) == Some("IndexOutOfRangeException");
    match ops {
        [DMB, RET] => Some(FENCE),
        code if exclusive_cas(code) && target(13, true) == Some(DIRTY) => Some(CAS),
        // Load FieldInfo.parent, sign-extend FieldInfo.offset and subtract
        // the boxed header only for a value-type owner. Neither form loads
        // the field value. The result is an interior address.
        [
            0xf9400829,
            0xb980182a,
            0x928001e8,
            0xb9402929,
            0x7100013f,
            0x8b0a0009,
            0x9a9fb108,
            0x8b080120,
            RET,
        ]
        | [
            0xf9400828,
            0xb9801829,
            0xb9402908,
            0x8b090009,
            0xd100412a,
            0x7100011f,
            0x9a8aa120,
            RET,
        ] => Some(FIELD),
        // Unsigned W1 check, full X1 scale, pre-indexed store. Only the
        // failure arm may have a PAC prologue (the fast exit is a tail).
        [
            LENGTH,
            CMP,
            BOUNDS,
            0x8b010c00,
            0xaa0203e1,
            0xf8020c02,
            _,
            rest @ ..,
        ] if matches!(rest, [PUSH_LR, _] | [0xd503233f, PUSH_LR, _])
            && target(6, false) == Some(DIRTY)
            && bounds(ops.len() - 1) =>
        {
            Some(STORE)
        }
        [PUSH_LR, LENGTH, CMP, BOUNDS, 0x8b010c08, op, POP_LR, RET, _] if bounds(8) => match op {
            0xf9401100 => Some(LOAD),
            0x91008100 => Some(SLOT),
            _ => None,
        },
        // Null succeeds without dereferencing the array. On a failed
        // isinst, construct the right exception and raise with no method.
        [
            PUSH_LR,
            0xb40000e1,
            0xf9400008,
            0xaa0103e0,
            0xf9402108,
            0xaa0803e1,
            _,
            0xb4000060,
            POP_LR,
            RET,
            _,
            ZERO_X1,
            _,
        ] if target(6, true)?.name == "il2cpp_codegen_isinst"
            && target(10, true)?.name == "il2cpp_codegen_get_array_type_mismatch_exception"
            && matches!(
                target(12, true)?.name,
                "il2cpp_codegen_raise_exception_reset_trace" | "il2cpp_codegen_raise_exception"
            ) =>
        {
            Some(CHECK)
        }
        // The select returns the observed old value in both arms. The
        // fence and GC dirty marking are unconditional, even on mismatch.
        [
            0xf81e0ffe,
            0xa9014ff4,
            0xaa0003f4,
            0xaa0203f3,
            0xaa0203e0,
            0xaa1403e2,
            _,
            0xeb13001f,
            DMB,
            0x9a800273,
            0xaa1403e0,
            _,
            0xaa1303e0,
            0xa9414ff4,
            0xf84207fe,
            RET,
        ] if target(11, true) == Some(DIRTY) && atomic(6) => Some(CAS),
        _ => None,
    }
}

fn read(n: &Native<'_>, start: u64, max: usize) -> Option<Body> {
    let b = Body::read(n, start, max)?;
    // head() can skip PACIASP, but these forms do not authenticate
    // their return address on the fast path.
    if b.pc != start && word(n, b.pc - 4)? == 0xd503233f {
        return None;
    }
    Some(b)
}

pub(super) fn collect(n: &Native<'_>, sites: &Sites, known: &mut Known) {
    for &start in &sites.memory {
        if known.contains_key(&start) {
            continue;
        }
        let Some(b) = read(n, start, 17) else {
            continue;
        };
        let leaf = |i, link| {
            let a = if link { b.call(n, i)? } else { b.jump(n, i)? };
            known.get(&a).copied()
        };
        let atomic = |i| {
            b.call(n, i)
                .and_then(|a| read(n, a, 12))
                .is_some_and(|l| cas_leaf(&l.ops))
        };
        if let Some(h) = classify(&b.ops, leaf, atomic) {
            known.insert(start, h);
        }
    }
    nullable::collect(n, sites, known);
}

#[cfg(test)]
mod tests {
    use super::*;
    const NOP: u32 = 0xd503201f;
    const FAIL: Helper = Helper::new(
        "il2cpp_codegen_throw_index_out_of_range_exception",
        0,
        false,
    );
    fn plain(ops: &[u32]) -> Option<Helper> {
        classify(ops, |_, _| None, |_| false)
    }
    #[test]
    fn fence_is_a_full_barrier_and_only_a_barrier() {
        assert_eq!(plain(&[DMB, RET]), Some(FENCE));
        for w in [0xd50339bf, 0xd5033abf, NOP, 0xd5033b9f] {
            assert_eq!(plain(&[w, RET]), None);
        }
        assert_eq!(plain(&[DMB, 0xd65f0000]), None);
        assert_eq!(plain(&[DMB, RET, NOP]), None);
    }
    #[test]
    fn reference_store_requires_unsigned_bounds_preindex_and_both_exits() {
        let ops = [
            LENGTH, CMP, BOUNDS, 0x8b010c00, 0xaa0203e1, 0xf8020c02, 0x14000012, PUSH_LR,
            0x94000014,
        ];
        let bind = |body: &[u32], dirty, fail| {
            classify(
                body,
                |i, link| match (i, link) {
                    (6, false) => dirty,
                    (8 | 9, true) => fail,
                    _ => None,
                },
                |_| false,
            )
        };
        assert_eq!(bind(&ops, Some(DIRTY), Some(FAIL)), Some(STORE));
        let mut pac = ops.to_vec();
        pac.insert(7, 0xd503233f);
        assert_eq!(bind(&pac, Some(DIRTY), Some(FAIL)), Some(STORE));
        for (i, word) in [(2, BOUNDS ^ 1), (3, 0x8b010800), (5, 0xf9001002), (7, NOP)] {
            let mut bad = ops;
            bad[i] = word;
            assert_eq!(bind(&bad, Some(DIRTY), Some(FAIL)), None);
        }
        assert_eq!(bind(&ops, None, Some(FAIL)), None);
        assert_eq!(bind(&ops, Some(super::super::BARRIER), Some(FAIL)), None);
        assert_eq!(bind(&ops, Some(DIRTY), Some(FENCE)), None);
        let mut load = [
            PUSH_LR, LENGTH, CMP, BOUNDS, 0x8b010c08, 0xf9401100, POP_LR, RET, 0x94000020,
        ];
        assert_eq!(bind(&load, None, Some(FAIL)), Some(LOAD));
        load[5] = 0x91008100;
        assert_eq!(bind(&load, None, Some(FAIL)), Some(SLOT));
        load[5] = 0x2d040500; // stp s0,s1 has a different calling convention
        assert_eq!(bind(&load, None, Some(FAIL)), None);
    }
    #[test]
    fn array_type_check_needs_both_null_branches_factory_and_raise() {
        let ops = [
            PUSH_LR, 0xb40000e1, 0xf9400008, 0xaa0103e0, 0xf9402108, 0xaa0803e1, 0x94000020,
            0xb4000060, POP_LR, RET, 0x94000030, ZERO_X1, 0x94000040,
        ];
        let test = |ops: &[u32], skip| {
            classify(
                ops,
                |i, link| {
                    if !link || i == skip {
                        return None;
                    }
                    Some(match i {
                        6 => Helper::new("il2cpp_codegen_isinst", 2, true),
                        10 => {
                            Helper::new("il2cpp_codegen_get_array_type_mismatch_exception", 0, true)
                        }
                        12 => Helper::new("il2cpp_codegen_raise_exception", 2, false),
                        _ => return None,
                    })
                },
                |_| false,
            )
        };
        assert_eq!(test(&ops, 0), Some(CHECK));
        for i in [6, 10, 12] {
            assert_eq!(test(&ops, i), None);
        }
        for i in [1, 4, 7, 11] {
            let mut changed = ops;
            changed[i] ^= 32;
            assert_eq!(test(&changed, 0), None);
        }
    }
    #[test]
    fn compare_exchange_requires_both_atomic_paths_and_the_gc_effect() {
        let ops = [
            0x90000010, 0x39400210, 0x34000070, 0xc8e0fc41, RET, 0xaa0003f0, 0xc85ffc40,
            0xeb10001f, 0x54000061, 0xc811fc41, 0x35ffff91, RET,
        ];
        assert!(cas_leaf(&ops));
        for i in 0..ops.len() {
            let mut bad = ops;
            bad[i] = NOP;
            assert!(!cas_leaf(&bad));
        }
        let call = [
            0xf81e0ffe, 0xa9014ff4, 0xaa0003f4, 0xaa0203f3, 0xaa0203e0, 0xaa1403e2, 0x94000010,
            0xeb13001f, DMB, 0x9a800273, 0xaa1403e0, 0x94000020, 0xaa1303e0, 0xa9414ff4,
            0xf84207fe, RET,
        ];
        let check = |code: &[u32], dirty: bool, cas: bool| {
            classify(
                code,
                |i, link| (link && i == 11 && dirty).then_some(DIRTY),
                |i| i == 6 && cas,
            )
        };
        assert_eq!(check(&call, true, true), Some(CAS));
        assert_eq!(check(&call, false, true), None);
        assert_eq!(check(&call, true, false), None);
        for i in [3, 4, 5, 8, 9, 10, 12] {
            let mut bad = call;
            bad[i] = NOP;
            assert_eq!(check(&bad, true, true), None);
        }
    }
    #[test]
    fn field_address_is_not_a_load_and_requires_signed_offset_and_box_test() {
        let mut form = [
            0xf9400828, 0xb9801829, 0xb9402908, 0x8b090009, 0xd100412a, 0x7100011f, 0x9a8aa120, RET,
        ];
        assert_eq!(plain(&form), Some(FIELD));
        for (i, word) in [(1, 0xb9401829), (4, 0xd100212a), (6, 0x9a8ab120)] {
            let old = form[i];
            form[i] = word;
            assert_eq!(plain(&form), None);
            form[i] = old;
        }
    }
}

#[cfg(test)]
mod exclusive_tests {
    use super::*;
    // Vary every scratch register independently. Keep both possible
    // outcomes and the exclusive retry edge in the verified body.
    fn sequence(old: u32, status: u32, flag: u32, saved: u32) -> [u32; 17] {
        [
            0xa9bf03fe | saved << 10,
            0xc85ffc00 | old,
            0xeb02001f | old << 5,
            0x540000a1,
            0xc800fc01 | status << 16,
            0x35ffff80 | status,
            0x52800020 | flag,
            0x14000003,
            0xd5033f5f,
            0x2a1f03e0 | flag,
            DMB,
            0x7100001f | flag << 5,
            0x9a801040 | old << 16 | saved,
            0x94000100,
            0xaa0003e0 | saved << 16,
            0xa8c103fe | saved << 10,
            RET,
        ]
    }
    fn recognize(ops: &[u32], barrier: Helper) -> Option<Helper> {
        classify(
            ops,
            |i, link| (i == 13 && link).then_some(barrier),
            |_| false,
        )
    }
    #[test]
    fn exclusive_retry_needs_old_value_and_unconditional_gc_mark() {
        for mut ops in [
            sequence(8, 9, 9, 19),
            sequence(16, 11, 10, 28),
            sequence(4, 3, 8, 26),
        ] {
            assert!(candidate(ops[0], ops[1], ops[2]));
            assert_eq!(recognize(&ops, DIRTY), Some(CAS));
            assert_eq!(recognize(&ops, CHECK), None);
            for i in 0..ops.len() {
                let mut broken = ops;
                broken[i] = 0xd503201f;
                assert_eq!(recognize(&broken, DIRTY), None, "word {i}");
            }
            ops[9] = 0x52800000 | (ops[9] & 31);
            assert_eq!(recognize(&ops, DIRTY), Some(CAS));
        }
    }
    #[test]
    fn exclusive_retry_rejects_aliases_truncation_and_weaker_ordering() {
        for bad in [
            sequence(2, 9, 9, 19),
            sequence(8, 8, 9, 19),
            sequence(8, 9, 8, 19),
            sequence(8, 9, 9, 18),
            sequence(8, 9, 19, 19),
            sequence(18, 9, 9, 19),
        ] {
            assert_eq!(recognize(&bad, DIRTY), None);
        }
        for (index, bit) in [
            (1, 15),
            (1, 30),
            (2, 16),
            (3, 0),
            (4, 15),
            (4, 5),
            (5, 5),
            (7, 0),
            (10, 8),
            (12, 12),
            (12, 5),
            (14, 16),
            (15, 10),
        ] {
            let mut wrong = sequence(8, 9, 9, 19);
            wrong[index] ^= 1 << bit;
            assert_eq!(recognize(&wrong, DIRTY), None, "word {index}");
        }
        let mut words = sequence(8, 9, 9, 19).to_vec();
        words.push(RET);
        assert_eq!(recognize(&words, DIRTY), None);
        assert_eq!(recognize(&words[..16], DIRTY), None);
    }
}
