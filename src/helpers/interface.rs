//! IL2CPP interface invoke-data fallback. Match the object -> class lookup,
//! both paths' register protocol, and the diagnostic of the failed lookup.
use super::{Helper, Native, sites::*, word};
use std::collections::{HashMap, HashSet};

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
        // Also enforce the entry filter when rechecking propagated helpers.
        // Only frame saves may precede the argument setup and first BL.
        || ops[0] & 0xffc003e0 != 0xa98003e0
        || ops[1] & 0xffc003e0 != 0xa90003e0
        || ops[2] & 0xffc003e0 != 0xa90003e0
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

/// Only an independently identified lookup can establish class layout.
/// Propagated aliases may be tiny thunks, so require the actual adapter
/// before following its first BL. Never scan an arbitrary callee for LDRH.
pub(crate) fn interface_count_offset(
    native: &Native<'_>,
    known: &HashMap<u64, Helper>,
) -> Option<i64> {
    let lookups = known.iter().filter_map(|(&pc, h)| {
        if *h != LOOKUP {
            return None;
        }
        let adapter = Body::read(native, pc, 40)?;
        lookup(&adapter)?;
        Some(adapter)
    });
    consistent(lookups.map(|adapter| {
        let body = Body::read(native, adapter.call(native, 8)?, 256)?;
        count_displacement(&body.ops)
    }))
}

fn consistent(mut evidence: impl Iterator<Item = Option<i64>>) -> Option<i64> {
    let first = evidence.next()??;
    evidence.all(|d| d == Some(first)).then_some(first)
}

fn mov(dst: u32, src: u32) -> u32 {
    0xaa0003e0 | src << 16 | dst
}

fn add(dst: u32, src: u32, imm: u32) -> u32 {
    0x91000000 | imm << 10 | src << 5 | dst
}

fn preserved(regs: &[u32]) -> bool {
    regs.iter()
        .enumerate()
        .all(|(i, r)| (19..=28).contains(r) && !regs[..i].contains(r))
}

// K is the class originally passed in X0. The first count is either read
// directly from X0 or via the saved K in a loop with a shared header.
fn count_displacement(ops: &[u32]) -> Option<i64> {
    let first = ops
        .iter()
        .take(16)
        .position(|w| w & 0xffc00000 == 0x79400000)?;
    let load = ops[first];
    let count = load & 31;
    let base = load >> 5 & 31;
    let offset = i64::from(load >> 10 & 0xfff) * 2;
    // The trailing count fields must follow the +176 table pointer.
    if !(3..=17).contains(&count) || offset < 184 {
        return None;
    }
    let (prefix, body) = ops.split_at(first);
    let setup = if base == 0 {
        first
    } else {
        first.checked_sub(5)?
    };
    // Permit either ordering of the frame saves and the early null exit.
    // In particular, X0 must still be the incoming class at the first load.
    for (i, &w) in prefix[..setup].iter().enumerate() {
        match w {
            0xd503233f | 0xf81c0ffe => {}
            _ if w & 0xffc003e0 == 0xa90003e0 || w & 0xffc003ff == 0xd10003ff => {}
            _ if w & !31 == mov(0, 1) && preserved(&[w & 31]) => {}
            _ if w & !31 == 0xf9403020 && w & 31 != 0 => {}
            _ if w & 0xff000000 == 0xb4000000
                && ops.get(i + ((w >> 5) & 0x7ffff) as usize) == Some(&mov(0, 31)) => {}
            _ => return None,
        }
    }
    let valid = if base != 0 {
        shared_header(&prefix[setup..], body, base, count)
    } else {
        let class = *body.get(1)? & 31;
        if body[1] != mov(class, 0) || *body.get(2)? & 0xff00001f != 0x34000000 | count {
            return None;
        }
        let miss = 2 + ((body[2] >> 5) & 0x7ffff) as usize;
        if body.get(miss) != Some(&mov(0, 31)) {
            return None;
        }
        let reload = load | class << 5;
        ordinary(body, class, count, reload, miss) || inlined(body, class, count, reload, miss)
    };
    valid.then_some(offset)
}

// A separate byte offset and element index advance together. The unsigned
// comparison must branch back to the actual +176 table load.
fn ordinary(b: &[u32], k: u32, count: u32, reload: u32, miss: usize) -> bool {
    if miss != 18 || b.len() < 19 {
        return false;
    }
    let [slot, iface, bytes, index, table] = [3, 4, 5, 6, 7].map(|i| b[i] & 31);
    let hit = 12 + ((b[12] >> 5) & 0x3fff) as usize;
    preserved(&[k, slot, iface, bytes, index, table])
        && b[3] == 0x2a0203e0 | slot
        && b[4] == mov(iface, 1)
        && b[5] == mov(bytes, 31)
        && b[6] == mov(index, 31)
        && b[7] == 0xf9405800 | k << 5 | table
        && b[8] == mov(0, iface)
        && b[9] == mov(2, k)
        && b[10] == 0xf8606801 | bytes << 16 | table << 5
        && b[11] >> 26 == 0x25
        && b[12] & 0xfff8001f == 0x37000000
        && hit > miss
        && b.get(hit)
            .is_some_and(|w| w & !31 == 0x8b000000 | bytes << 16 | table << 5)
        && b[13] == reload
        && b[14] == add(index, index, 1)
        && b[15] == add(bytes, bytes, 16)
        && b[16] == 0xeb00001f | count << 16 | index << 5
        && b[17] == 0x54fffec3 // b.lo -10
}

// The same LDRH may be executed at entry and on each unsuccessful probe.
// The next byte offset must survive BL, then feed the next indexed load.
fn shared_header(init: &[u32], b: &[u32], k: u32, count: u32) -> bool {
    if b.len() < 19 {
        return false;
    }
    let [slot, iface, bytes, index] = [0, 1, 3, 4].map(|i| init[i] & 31);
    let table = b[4] & 31;
    let next = b[7] & 31;
    let miss = 3 + ((b[3] >> 5) & 0x7ffff) as usize;
    preserved(&[slot, iface, k, index, table, next])
        && (3..=17).contains(&bytes) && bytes != count
        && init[0] == 0x2a0203e0 | slot
        && init[1] == mov(iface, 1)
        && init[2] == mov(k, 0)
        && init[3] == mov(bytes, 31)
        && init[4] == 0x92800000 | index // mov Xindex, #-1
        && b[1] == add(index, index, 1)
        && b[2] == 0xeb00001f | count << 16 | index << 5
        && b[3] & 0xff00001f == 0x54000002 // b.hs miss
        && miss > 11 && b.get(miss) == Some(&mov(0, 31))
        && b[4] == 0xf9405800 | k << 5 | table
        && b[5] == mov(0, iface)
        && b[6] == mov(2, k)
        && b[7] == add(next, bytes, 16)
        && b[8] == 0xf8606801 | bytes << 16 | table << 5
        && b[9] >> 26 == 0x25
        && b[10] == mov(bytes, next)
        && b[11] == 0x3607fea0 // tbz w0,#0,-11
}

// Inlined comparison: the early null test reuses the initial count. Later
// mismatches branch to the reload because the comparator clobbers it.
fn inlined(b: &[u32], k: u32, count: u32, reload: u32, miss: usize) -> bool {
    if miss < 16 || miss >= b.len() {
        return false;
    }
    let index = b[3] & 31;
    let table = b[5] & 31;
    let tmp = b[6] & 31;
    let again = miss - 6;
    let tail = &b[again..miss];
    let back = (tail[5] << 6) as i32 >> 6;
    let protected = (1u128 << index) | (1u128 << k) | (1u128 << table);
    preserved(&[index, k, table])
        && (3..=17).contains(&tmp)
        && tmp != count
        && b[3] == mov(index, 31)
        && b[4] & 0xffc003ff == 0xb90003e2 // save slot on stack
        && b[5] == 0xf9405800 | k << 5 | table
        && b[6] == 0xd37cec00 | index << 5 | tmp // lsl #4
        && b[7] == 0xf8606800 | tmp << 16 | table << 5 | tmp
        && b[8] == 0xf9403000 | tmp << 5 | tmp
        && b[9] == 0xb4000000 | ((again + 1 - 9) as u32) << 5 | tmp
        && b[10..again].iter().enumerate().any(|(i, &op)| {
            op & 0xff00001f == 0x54000001 && 10 + i + ((op >> 5) & 0x7ffff) as usize == again
        })
        && tail[0] == reload
        && tail[1] == add(index, index, 1)
        && tail[2] == 0xeb20201f | count << 16 | index << 5 // cmp Xindex, Wcount, uxth
        && tail[3] == 0x54000062 // b.hs miss
        && tail[4] & 0xfffffc1f == 0xf9403001
        && tail[5] >> 26 == 5 && miss as i32 - 1 + back == 5
        && b[10..again].iter().all(|&w| {
            use crate::arm64::{decode, Flow};
            let ins = decode(w, 0);
            ins.mnemonic != ".word"
                && !matches!(ins.flow, Flow::Return | Flow::Trap)
                && ins.register_masks().1 & protected == 0
        })
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn count_requires_a_matched_class_table_and_probe_backedge() {
        let mut ops = [
            0x79425c08, 0xaa0003f4, 0x34000208, 0x2a0203f3, 0xaa0103f5, 0xaa1f03f6, 0xaa1f03f7,
            0xf9405a98, 0xaa1503e0, 0xaa1403e2, 0xf8766b01, 0x94000015, 0x37000140, 0x79425e88,
            0x910006f7, 0x910042d6, 0xeb0802ff, 0x54fffec3, 0xaa1f03e0, 0x14000008, 0xaa1f03e0,
            RET, 0x8b160308, 0xb9400908,
        ];
        assert_eq!(count_displacement(&ops), Some(302));
        // Use another temporary and another class layout.
        ops[0] = 0x7942640b;
        ops[2] = 0x3400020b;
        ops[13] = 0x7942668b;
        ops[16] = 0xeb0b02ff;
        assert_eq!(count_displacement(&ops), Some(306));
        for (i, mask) in [
            (0, 1 << 26),
            (1, 1 << 16),
            (2, 1),
            (7, 1 << 10),
            (7, 1 << 5),
            (10, 1 << 16),
            (13, 1 << 10),
            (13, 1 << 5),
            (14, 1 << 10),
            (15, 1 << 10),
            (16, 1 << 16),
            (17, 1 << 5),
        ] {
            ops[i] ^= mask;
            assert_eq!(count_displacement(&ops), None, "instruction {i}");
            ops[i] ^= mask;
        }
        assert_eq!(count_displacement(&[&[mov(0, 2)][..], &ops].concat()), None);
        for len in 0..=22 {
            assert_eq!(count_displacement(&ops[..len]), None);
        }
    }

    #[test]
    fn inlined_probe_reloads_the_count_after_the_comparison() {
        // Shortened comparator. CBZ can bypass the reload, but B.NE must
        // reach it before comparing the incremented index with UXTH.
        let mut ops = [
            0x79425408, 0xaa0003f4, 0x34000208, 0xaa1f03fa, 0xb9000fe2, 0xf9405a93, 0xd37cef49,
            0xf8696a69, 0xf9403129, 0xb4000089, 0xeb0b015f, 0x54000021, 0x79425688, 0x9100075a,
            0xeb28235f, 0x54000062, 0xf94032a1, 0x17fffff4, 0xaa1f03e0,
        ];
        assert_eq!(count_displacement(&ops), Some(298));
        for (i, bad) in [
            (6, 0xd37df349),
            (10, mov(20, 2)),
            (11, 0x54000041),
            (12, 0x79425e88),
            (14, 0xeb29235f),
            (17, 0x17fffff5),
        ] {
            let old = std::mem::replace(&mut ops[i], bad);
            assert_eq!(count_displacement(&ops), None, "instruction {i}");
            ops[i] = old;
        }
    }

    #[test]
    fn loop_header_must_reread_count_on_every_retry() {
        let mut ops = [
            0x2a0203f3, 0xaa0103f5, 0xaa0003f4, 0xaa1f03e8, 0x92800016, 0x79425e89, 0x910006d6,
            0xeb0902df, 0x540001e2, 0xf9405a97, 0xaa1503e0, 0xaa1403e2, 0x91004118, 0xf8686ae1,
            0x9400000d, 0xaa1803e8, 0x3607fea0, 0x8b1802e8, 0xb85f8108, 0x0b332108, 0x8b28d288,
            0x9104e100, 0x14000002, 0xaa1f03e0,
        ];
        assert_eq!(count_displacement(&ops), Some(302));
        ops[16] += 1 << 5;
        assert_eq!(count_displacement(&ops), None);
    }

    #[test]
    fn interface_layout_must_be_unambiguous() {
        let a = Some(302);
        assert_eq!(consistent([a, a].into_iter()), a);
        assert_eq!(consistent([a, Some(298)].into_iter()), None);
        assert_eq!(consistent([a, None].into_iter()), None);
        assert_eq!(consistent(std::iter::empty()), None);
    }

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
        for i in [0, 1, 2, 3, 5, 15, 17, 20, 26, 31] {
            b.ops[i] ^= 32;
            assert_eq!(lookup(&b), None);
            b.ops[i] ^= 32;
        }
        b.ops[32] = 0xd65f03c0;
        assert_eq!(lookup(&b), None);
    }
}
