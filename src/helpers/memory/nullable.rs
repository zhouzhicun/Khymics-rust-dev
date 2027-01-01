//! The caller checks the box type. This internal routine writes only
//! the payload and hasValue byte, leaving any alignment padding intact.
use super::*;
pub(crate) const UNBOX: Helper = Helper::new("il2cpp_codegen_unbox_nullable", 3, false);

fn verified(ops: &[u32], target: impl Fn(usize) -> Option<Helper>) -> bool {
    matches!(
        ops,
        [
            0xa9be57fe,
            0xa9014ff4,
            // field_address(out, klass->fields + 1)
            0xf9404028,
            0xaa0103f5,
            0xaa0003f4,
            0xaa0203e0,
            0x91008101,
            0xaa0203f3,
            _,
            // element_class->instance_size minus the object header
            0xf94022a8,
            0xb940f908,
            0x51004108,
            0xb40000d4,
            // non-null: source = box + 16, copy size bytes, flag = 1
            0x91004281,
            0x2a0803e2,
            _,
            0x52800028,
            0x14000005,
            // null: zero the same number of bytes, flag = 0
            0x2a0803e2,
            0x2a1f03e1,
            _,
            0x2a1f03e8,
            0x39000268,
            0xa9414ff4,
            0xa8c257fe,
            RET
        ]
    ) && target(8) == Some(FIELD)
        && target(15) == Some(Helper::new("memcpy", 3, true))
        && target(20) == Some(Helper::new("memset", 3, true))
}

pub(super) fn collect(n: &Native<'_>, sites: &Sites, known: &mut Known) {
    for &start in &sites.memory {
        if !known.contains_key(&start)
            && let Some(b) = read(n, start, 26)
            && verified(&b.ops, |i| known.get(&b.call(n, i)?).copied())
        {
            known.insert(start, UNBOX);
        }
    }
}

#[test]
fn both_payload_paths_and_byte_commit_need_exact_leaves() {
    let ops = [
        0xa9be57fe, 0xa9014ff4, 0xf9404028, 0xaa0103f5, 0xaa0003f4, 0xaa0203e0, 0x91008101,
        0xaa0203f3, 0x94000004, 0xf94022a8, 0xb940f908, 0x51004108, 0xb40000d4, 0x91004281,
        0x2a0803e2, 0x94000010, 0x52800028, 0x14000005, 0x2a0803e2, 0x2a1f03e1, 0x94000020,
        0x2a1f03e8, 0x39000268, 0xa9414ff4, 0xa8c257fe, RET,
    ];
    let leaf = |i| match i {
        8 => Some(FIELD),
        15 => Some(Helper::new("memcpy", 3, true)),
        20 => Some(Helper::new("memset", 3, true)),
        _ => None,
    };
    assert!(verified(&ops, leaf));
    for i in 0..ops.len() {
        if [8, 15, 20].contains(&i) {
            assert!(!verified(&ops, |j| if i == j { None } else { leaf(j) }));
            continue;
        }
        let mut changed = ops;
        changed[i] ^= 1;
        assert!(!verified(&changed, leaf));
    }
    assert!(!verified(&ops, |i| leaf(if i == 20 { 15 } else { i })));
}
