//! A metadata resolver tests the low bit of an encoded usage, extracts the
//! kind and index, and publishes the resolved pointer back to the input slot.
use super::{Helper, Native, branch, sites::*, word};

const RESOLVE: Helper = Helper::new("il2cpp_codegen_initialize_runtime_metadata_inline", 1, true);
const PUBLISH: Helper = Helper::new("il2cpp_codegen_initialize_runtime_metadata", 1, true);

fn resolver(ops: &[u32]) -> bool {
    let head = &ops[..ops.len().min(32)];
    let Some(&save) = head.iter().find(|&&w| w & 0xffff_ffe0 == 0xaa00_03e0) else {
        return false;
    };
    let slot = save & 31;
    if !(19..=29).contains(&slot) {
        return false;
    }
    let Some((i, &test)) = head
        .iter()
        .enumerate()
        .find(|(_, w)| **w & 0xfef80000 == 0x36000000)
    else {
        return false;
    };
    let reg = test & 31;
    let read = &head[..i];
    // Either LDAXR directly from this slot or the result of an outlined
    // atomic read called with the slot in x1.
    let loaded = read.contains(&(0xc85ffc00 | (slot << 5) | reg))
        || read.windows(3).any(|w| {
            w[0] == 0xaa0003e1 | (slot << 16) && w[1] >> 26 == 0x25 && w[2] == 0xaa0003e0 | reg
        });
    let fields = &head[i + 1..];
    let extracts = |pattern| {
        fields
            .iter()
            .any(|&w| w & 0x7fbfffe0 == pattern | (reg << 5))
    };
    // UBFX tag [31:29], UBFX index [28:1], both from the word tested above.
    loaded
        && read.contains(&DMB)
        && extracts(0x531d7c00)
        && extracts(0x53017000)
        && ops
            .windows(2)
            .any(|w| w[0] == DMB && w[1] & 0xffff_ffe0 == 0xf9000000 | (slot << 5))
}

pub(super) fn collect(n: &Native<'_>, s: &Sites, known: &mut Known) {
    for &a in &s.metadata {
        if let Some(b) = Body::read(n, a, 2)
            && let Some(t) = b.jump(n, 1)
            && let Some(core) = Body::read(n, t, 180)
            && resolver(&core.ops)
        {
            known.entry(a).or_insert(RESOLVE);
        }
    }
    for &a in &s.calls {
        if let Some(pc) = head(n, a)
            && word(n, pc + 8) == Some(DMB)
            && let Some(t) = branch(n, pc + 4, true)
            && known.get(&t) == Some(&RESOLVE)
            && let Some(b) = Body::read(n, a, 6)
            && matches!(
                b.ops.as_slice(),
                [PUSH_LR, _, DMB, POP_LR, RET] | [PUSH_LR, _, DMB, POP_LR, 0xd50323bf, RET]
            )
        {
            known.entry(a).or_insert(PUBLISH);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn tag_test_unpack_and_publish_must_agree() {
        let ops = [
            0xaa0003f3, 0xc85ffe68, DMB, 0x37000068, 0xd35d7d09, 0x53017114, DMB, 0xf9000260,
        ];
        assert!(resolver(&ops));
        for i in 0..ops.len() {
            let mut altered = ops;
            altered[i] = 0xd503201f;
            assert!(!resolver(&altered));
        }
        let mut wrong = ops;
        wrong[4] ^= 32;
        assert!(!resolver(&wrong));
        wrong = ops;
        wrong[7] ^= 32;
        assert!(!resolver(&wrong));
    }
}
