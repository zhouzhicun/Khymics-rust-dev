//! IL2CPP interface invoke-data fallback. Match the object -> class lookup,
//! both paths' register protocol, and the diagnostic of the failed lookup.
use super::{Helper, Native, sites::*, word};
use std::collections::HashSet;

const LOOKUP: Helper = Helper::new("il2cpp_codegen_get_interface_invoke_data", 3, true);

fn diagnostic(n: &Native<'_>, start: u64) -> bool {
    let Some(b) = Body::read(n, start, 320) else {
        return false;
    };
    let mut method = false;
    let mut owner = false;
    for (i, ops) in b.ops.windows(2).enumerate() {
        let r = ops[0] & 31;
        if !matches!(r, 1 | 2) {
            continue;
        }
        if let Some(addr) = pointer(b.pc + i as u64 * 4, ops, r) {
            let literal = |s: &[u8]| n.bytes_at(addr, s.len()) == Some(s);
            method |= literal(b"Attempt to access method '\0");
            owner |= literal(b"' on type '\0");
        }
    }
    method && owner
}

fn lookup(b: &Body) -> Option<(usize, usize)> {
    let ops = &b.ops;
    // Save object, interface and slot. The first call receives (*object,
    // interface,slot), then branches directly to the return on success.
    if ops.len() < 30
        || ops.get(3..8)? != [0xf9400015, 0xaa0003f6, 0x2a0203f3, 0xaa0103f4, 0xaa1503e0]
        || ops[8] >> 26 != 0x25
        || ops[9] != 0xaa0003f7
        || ops[10] & 0xff00001f != 0xb5000000
    {
        return None;
    }
    let ret = ops.iter().position(|&w| w == RET)?;
    if ret + 5 != ops.len()
        || ops[ret + 1..ret + 4] != [0xaa1503e0, 0xaa1403e1, 0x2a1303e2]
        || ops[ret + 4] >> 26 != 0x25
    {
        return None;
    }
    let success = 10 + ((ops[10] >> 5) & 0x7ffff) as usize;
    if !(11..ret).contains(&success) || !ops[success..ret].contains(&0xaa1703e0) {
        return None;
    }
    // A second path receives the original object, interface, slot. Its
    // VirtualInvokeData result supplies MethodInfo at +8, then the class.
    let check = ops
        .windows(3)
        .position(|w| w == [0xaa1603e0, 0xaa1403e1, 0x2a1303e2])?;
    let fallback = ops.get(check + 3..success)?;
    if !matches!(fallback,[call,invalid,0xf9400408,0xaa0003f7,0xf9401100,init]
        if call>>26==0x25 && invalid&0xff00001f==0xb4000000 && init>>26==0x25)
    {
        return None;
    }
    Some((success - 1, ret + 4))
}

pub(super) fn collect(n: &Native<'_>, s: &Sites, known: &mut Known) -> HashSet<u64> {
    let mut class_initializers = HashSet::new();
    for &a in &s.interface {
        if let Some(p) = head(n, a)
            && word(n, p + 12) == Some(0xf9400015)
            && let Some(b) = Body::read(n, a, 40)
            && let Some((init, failure)) = lookup(&b)
            && let Some(fail) = b.call(n, failure)
            && diagnostic(n, fail)
            && let Some(initialize) = b.call(n, init)
        {
            known.entry(a).or_insert(LOOKUP);
            class_initializers.insert(initialize);
        }
    }
    class_initializers
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn invocation_lookup_preserves_slot_and_original_object() {
        let mut b = Body {
            pc: 0,
            ops: vec![
                0xa9bd5ffe, 0xa90157f6, 0xa9024ff4, 0xf9400015, 0xaa0003f6, 0x2a0203f3, 0xaa0103f4,
                0xaa1503e0, 0x94000012, 0xaa0003f7, 0xb50001c0, 0x3944cea8, 0x36200228, 0xf9400ac8,
                0xb40001e8, 0xaa1603e0, 0xaa1403e1, 0x2a1303e2, 0x94000010, 0xb4000140, 0xf9400408,
                0xaa0003f7, 0xf9401100, 0x94000003, 0xa9427bf3, 0xa94153f5, 0xaa1703e0, 0xa8c35bf7,
                RET, 0xaa1503e0, 0xaa1403e1, 0x2a1303e2, 0x94000005,
            ],
        };
        assert_eq!(lookup(&b), Some((23, 32)));
        for i in [3, 5, 15, 17, 20, 26, 31] {
            b.ops[i] ^= 32;
            assert_eq!(lookup(&b), None);
            b.ops[i] ^= 32;
        }
        b.ops[32] = 0xd65f03c0;
        assert_eq!(lookup(&b), None);
    }
}
