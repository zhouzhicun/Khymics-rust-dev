//! Summaries for fully shared IL2CPP helpers. Match the complete bounded
//! function including both exception arms, and verify all external edges
//! against independent runtime and libc identities. A match establishes
//! only the ABI, never the type parameter or the lifetime of a buffer.
use super::{
    Helper, Native,
    sites::{Body, Known, Sites},
};

pub(crate) const UNBOX_ANY: Helper = Helper::new("il2cpp_codegen_unbox_any", 3, true);
pub(crate) const WRITE: Helper = Helper::new("il2cpp_codegen_write_instance_field_data", 4, false);
pub(crate) const CONSTRAINED: Helper =
    Helper::new("il2cpp_codegen_runtime_constrained_call", 6, false);

pub(super) fn candidate(a: u32, b: u32, c: u32) -> bool {
    matches!(
        (a, b, c),
        (0xa9be57fe, 0xa9014ff4, 0xb9402828 | 0xaa0203f3) | (0xa9bd5ffe, 0xa90157f6, 0xa9024ff4)
    )
}

// X0 box, X1 expected class, X2 scratch. The result is not a value:
// ordinary structs return the box payload address. Reference types and
// Nullable<T> write scratch and return its address.
fn unbox(ops: &[u32], leaf: &impl Fn(usize, bool) -> Option<Helper>) -> bool {
    matches!(
        ops,
        [
            0xa9be57fe,
            0xa9014ff4,
            0xb9402828,
            0xaa0203f5,
            0xaa0103f3,
            0xaa0003f4,
            // valuetype bit. For references, null skips isinst and joins the store.
            0x37f800e8,
            0xb4000294,
            0xaa1403e0,
            0xaa1303e1,
            _,
            0xb5000220,
            0x1400001f,
            // generic class + nullable flag; otherwise require non-null and
            // compare element_class before a tail jump to object_unbox.
            0xf9403268,
            0xb4000068,
            0x3944d668,
            0x37180228,
            0xb40003b4,
            0xf9400288,
            0xf9402269,
            0xf9402108,
            0xeb09011f,
            0x540002a1,
            0xaa1403e0,
            0xa9414ff4,
            0xa8c257fe,
            _,
            // Null reference and normal reference store, common pointer return.
            0xaa1f03e0,
            0xf90002a0,
            0xa9414ff4,
            0xaa1503e0,
            0xa8c257fe,
            0xd65f03c0,
            // Nullable accepts null or a box of the exact underlying class.
            0xb40000b4,
            0xf9400288,
            0xf9402261,
            0xeb01011f,
            0x54000141,
            0xaa1403e0,
            0xaa1303e1,
            0xaa1503e2,
            _,
            0x17fffff3,
            // Invalid box (two expected class forms) and null value-type trap.
            0xaa1403e0,
            0xaa1303e1,
            _,
            _,
            0xaa1403e0,
            _
        ]
    ) && leaf(10, true) == Some(Helper::new("il2cpp_codegen_isinst", 2, true))
        && leaf(26, false) == Some(Helper::new("il2cpp_object_unbox", 1, true))
        && leaf(41, true) == Some(super::memory::UNBOX)
        && leaf(45, true)
            == Some(Helper::new(
                "il2cpp_codegen_raise_invalid_cast_exception",
                2,
                false,
            ))
        && leaf(46, true)
            .is_some_and(|h| h.exception() == Some("NullReferenceException") && h.args == 0)
        && leaf(48, true) == leaf(45, true)
}

fn write(ops: &[u32], leaf: &impl Fn(usize, bool) -> Option<Helper>) -> bool {
    // The copy length is W3, not X3. Dirty marking observes the copied
    // destination exactly once after the copy, even for a null payload.
    matches!(
        ops,
        [
            0xa9be57fe,
            0xa9014ff4,
            0xaa0203f3,
            0x2a0303f4,
            _,
            0xaa1303e1,
            0xaa1403e2,
            0xaa0003f5,
            _,
            0xa9414ff4,
            0xaa1503e0,
            0xa8c257fe,
            _
        ]
    ) && leaf(4, true)
        == Some(Helper::new(
            "il2cpp_codegen_instance_field_address",
            2,
            true,
        ))
        && leaf(8, true) == Some(Helper::new("memcpy", 3, true))
        && leaf(12, false) == Some(super::DIRTY)
}

fn constrained(ops: &[u32], leaf: &impl Fn(usize, bool) -> Option<Helper>) -> bool {
    // Six-register ABI. All paths tail-dispatch through the descriptor's
    // invoker with exactly the incoming argv and result pointers.
    matches!(
        ops,
        [
            0xa9bd5ffe,
            0xa90157f6,
            0xa9024ff4,
            0xb9402808,
            0xaa0503f3,
            0xaa0403f4,
            0xaa0303f6,
            0xaa0103f5,
            // Reference receiver: dereference once, null check, virtual lookup.
            0x37f80148,
            0xf94002d6,
            0xb4000736,
            0xaa1603e0,
            0xaa1503e1,
            _,
            0xaa0003e1,
            0xa9409400,
            0xaa1603e2,
            0x14000012,
            // Exact value type, default interface implementation, or fake box.
            0xf94012a8,
            0xeb00011f,
            0x540002a0,
            0x39446109,
            0x372800c9,
            0x3940a908,
            0x7100791f,
            0x54000060,
            0x71004d1f,
            0x540002a1,
            0xaa1603e1,
            _,
            0xf94002a8,
            0xf9400aa5,
            0xaa0003e2,
            0xaa1503e1,
            0xaa0803e0,
            // Shared invoker tail. No direct result in X0.
            0xaa1403e3,
            0xaa1303e4,
            0xa9424ff4,
            0xa94157f6,
            0xa8c35ffe,
            0xd61f00a0,
            // Unboxed value implementation: run the cctor before invoking.
            0xb940e008,
            0x35000048,
            _,
            0xf9400aa5,
            0xf94002a0,
            0xaa1503e1,
            0x17ffffe1,
            // Nullable class test, hasValue and null throw before fake boxing.
            0xf9403008,
            0xaa0203f7,
            0xb40000c8,
            0x3944d408,
            0x36180088,
            0x394002c8,
            0x340001a8,
            0xf9402000,
            0x92800008,
            0xa90022e0,
            0xb940fc02,
            0x910042e0,
            0xaa1603e1,
            _,
            0xf9400aa5,
            0xf94002a0,
            0xaa1503e1,
            0xaa1703e2,
            0x17ffffe1,
            _
        ]
    ) && leaf(13, true) == Some(Helper::new("il2cpp_object_get_virtual_method", 2, true))
        && leaf(29, true) == Some(Helper::new("il2cpp_value_box", 2, true))
        && leaf(43, true) == Some(Helper::new("il2cpp_runtime_class_init", 1, false))
        && leaf(61, true) == Some(Helper::new("memcpy", 3, true))
        && leaf(67, true)
            .is_some_and(|h| h.exception() == Some("NullReferenceException") && h.args == 0)
}

fn classify(ops: &[u32], leaf: impl Fn(usize, bool) -> Option<Helper>) -> Option<Helper> {
    let [a, b, c, ..] = *ops else { return None };
    if !candidate(a, b, c) {
        return None;
    }
    match ops.len() {
        49 => unbox(ops, &leaf).then_some(UNBOX_ANY),
        13 => write(ops, &leaf).then_some(WRITE),
        68 => constrained(ops, &leaf).then_some(CONSTRAINED),
        _ => None,
    }
}

pub(super) fn collect(n: &Native<'_>, sites: &Sites, known: &mut Known) {
    for &start in &sites.shared {
        if known.contains_key(&start) {
            continue;
        }
        let Some(b) = Body::read(n, start, 68) else {
            continue;
        };
        let leaf = |i, link| {
            let pc = if link { b.call(n, i)? } else { b.jump(n, i)? };
            known.get(&pc).copied()
        };
        if let Some(h) = classify(&b.ops, leaf) {
            known.insert(start, h);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn check<const N: usize>(
        mut body: [u32; N],
        expected: Helper,
        edges: &[(usize, bool, Helper)],
    ) {
        let link = |i, l| {
            edges
                .iter()
                .find(|&&(n, b, _)| (i, l) == (n, b))
                .map(|t| t.2)
        };
        assert_eq!(classify(&body, link), Some(expected));
        assert_eq!(classify(&body[..N - 1], link), None);
        for i in 0..N {
            if edges.iter().any(|e| e.0 == i) {
                assert_eq!(
                    classify(&body, |n, l| if i == n { None } else { link(n, l) }),
                    None
                );
            } else {
                body[i] ^= 1;
                assert_eq!(classify(&body, link), None);
                body[i] ^= 1;
            }
        }
    }

    #[test]
    fn require_all_paths_and_leaf_identities() {
        let null = Helper::new("il2cpp_codegen_throw_null_reference_exception", 0, false);
        let cast = Helper::new("il2cpp_codegen_raise_invalid_cast_exception", 2, false);
        let copy = Helper::new("memcpy", 3, true);
        check(
            [
                0xa9be57fe, 0xa9014ff4, 0xb9402828, 0xaa0203f5, 0xaa0103f3, 0xaa0003f4, 0x37f800e8,
                0xb4000294, 0xaa1403e0, 0xaa1303e1, 0, 0xb5000220, 0x1400001f, 0xf9403268,
                0xb4000068, 0x3944d668, 0x37180228, 0xb40003b4, 0xf9400288, 0xf9402269, 0xf9402108,
                0xeb09011f, 0x540002a1, 0xaa1403e0, 0xa9414ff4, 0xa8c257fe, 0, 0xaa1f03e0,
                0xf90002a0, 0xa9414ff4, 0xaa1503e0, 0xa8c257fe, 0xd65f03c0, 0xb40000b4, 0xf9400288,
                0xf9402261, 0xeb01011f, 0x54000141, 0xaa1403e0, 0xaa1303e1, 0xaa1503e2, 0,
                0x17fffff3, 0xaa1403e0, 0xaa1303e1, 0, 0, 0xaa1403e0, 0,
            ],
            UNBOX_ANY,
            &[
                (10, true, Helper::new("il2cpp_codegen_isinst", 2, true)),
                (26, false, Helper::new("il2cpp_object_unbox", 1, true)),
                (41, true, crate::helpers::memory::UNBOX),
                (45, true, cast),
                (46, true, null),
                (48, true, cast),
            ],
        );
        check(
            [
                0xa9be57fe, 0xa9014ff4, 0xaa0203f3, 0x2a0303f4, 0, 0xaa1303e1, 0xaa1403e2,
                0xaa0003f5, 0, 0xa9414ff4, 0xaa1503e0, 0xa8c257fe, 0,
            ],
            WRITE,
            &[
                (
                    4,
                    true,
                    Helper::new("il2cpp_codegen_instance_field_address", 2, true),
                ),
                (8, true, copy),
                (12, false, crate::helpers::DIRTY),
            ],
        );
        check(
            [
                0xa9bd5ffe, 0xa90157f6, 0xa9024ff4, 0xb9402808, 0xaa0503f3, 0xaa0403f4, 0xaa0303f6,
                0xaa0103f5, 0x37f80148, 0xf94002d6, 0xb4000736, 0xaa1603e0, 0xaa1503e1, 0,
                0xaa0003e1, 0xa9409400, 0xaa1603e2, 0x14000012, 0xf94012a8, 0xeb00011f, 0x540002a0,
                0x39446109, 0x372800c9, 0x3940a908, 0x7100791f, 0x54000060, 0x71004d1f, 0x540002a1,
                0xaa1603e1, 0, 0xf94002a8, 0xf9400aa5, 0xaa0003e2, 0xaa1503e1, 0xaa0803e0,
                0xaa1403e3, 0xaa1303e4, 0xa9424ff4, 0xa94157f6, 0xa8c35ffe, 0xd61f00a0, 0xb940e008,
                0x35000048, 0, 0xf9400aa5, 0xf94002a0, 0xaa1503e1, 0x17ffffe1, 0xf9403008,
                0xaa0203f7, 0xb40000c8, 0x3944d408, 0x36180088, 0x394002c8, 0x340001a8, 0xf9402000,
                0x92800008, 0xa90022e0, 0xb940fc02, 0x910042e0, 0xaa1603e1, 0, 0xf9400aa5,
                0xf94002a0, 0xaa1503e1, 0xaa1703e2, 0x17ffffe1, 0,
            ],
            CONSTRAINED,
            &[
                (
                    13,
                    true,
                    Helper::new("il2cpp_object_get_virtual_method", 2, true),
                ),
                (29, true, Helper::new("il2cpp_value_box", 2, true)),
                (43, true, Helper::new("il2cpp_runtime_class_init", 1, false)),
                (61, true, copy),
                (67, true, null),
            ],
        );
    }
}
