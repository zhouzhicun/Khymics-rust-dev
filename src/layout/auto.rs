//! Verify field order in an auto-layout generic value using a
//! registered native constructor. Canonical sharing may replace a managed
//! reference with System.Object but never a value type with a placeholder.
use super::*;
mod references;
use crate::arm64::{Flow, decode};
pub(crate) use references::reference_record;

pub(super) fn confirmed(m: &Model<'_>, t: TypeInfo, members: &[Field], bytes: i64) -> bool {
    if members.len() == 3 {
        mixed_record(m, t, members, bytes).is_some()
    } else {
        witness(m, t, members, bytes, false).is_some()
    }
}

// A constructor can establish an integer/reference pair's field offsets
// without extending the ABI rules for returning such an aggregate.
pub(super) fn storage_order(m: &Model<'_>, t: TypeInfo, members: &[Field], bytes: i64) -> bool {
    if members.len() == 2 {
        witness(m, t, members, bytes, true).is_some()
    } else {
        confirmed(m, t, members, bytes)
    }
}

fn witness(m: &Model<'_>, t: TypeInfo, members: &[Field], bytes: i64, storage: bool) -> Option<()> {
    let [a, b] = members else { return None };
    let owner = t.definition?;
    let d = m.md.types.get(owner as usize)?;
    let [left, right] = *arguments(m, t, d)?.as_slice() else {
        return None;
    };
    let first = m.info(left as u32)?;
    let second = m.info(right as u32)?;
    if a.ty != left
        || b.ty != right
        || a.offset != HEADER
        || b.offset != HEADER + 8
        || a.width > 8
        || b.width + 8 != bytes
        || pack(d)? != 8
        || !(first.kind == 2
            || reference(m, first)
            || storage && matches!(first.kind, 8 | 9) && a.width == 4 && reference(m, second))
        || !(reference(m, second)
            || (second.kind == 0x11
                && b.width > 16
                && indirect_size(m, second).map(i64::from) == Some(b.width)))
    {
        return None;
    }
    let pc = pair_constructor(m, owner, a, b, first, second)?;
    let code = m.native.bytes_at(pc, 64)?;
    writes(code, pc, a.width, b.width, |to| {
        m.helpers
            .get(&to)
            .is_some_and(|h| h.name == "il2cpp_codegen_write_barrier_dirty")
    })
    .then_some(())
}

/// Width of two equally sized fields with constructor-proven order.
/// References reuse the two-register proof. Integer fields share one
/// register and require STP W1,W2,[X0] in this closed constructor.
pub(crate) fn input_width(m: &Model<'_>, ty: i32) -> Option<u8> {
    let t = m.info(ty as u32)?;
    if t.kind != 0x15 || t.by_ref {
        return None;
    }
    let owner = t.definition?;
    let d = m.md.types.get(owner as usize)?;
    if d.bitfield & 3 != 1
        || d.flags & 0x18 != 0
        || d.field_count != 2
        || !m.layout_ctors.contains_key(&owner)
        || pack(d)? != 8
        || !closed_element(m, t)
    {
        return None;
    }
    let [a, b] = fields(m, ty)? else { return None };
    let first = m.info(a.ty as u32)?;
    let second = m.info(b.ty as u32)?;
    if reference(m, first) && reference(m, second) && auto_return(m, t) == Some(16) {
        return Some(8);
    }
    if !matches!(first.kind, 8 | 9)
        || !matches!(second.kind, 8 | 9)
        || first.by_ref
        || second.by_ref
        || [a.ty, b.ty] != arguments(m, t, d)?.as_slice()
        || [a.width, b.width] != [4, 4]
        || [a.offset, b.offset] != [HEADER, HEADER + 4]
    {
        return None;
    }
    let pc = pair_constructor(m, owner, a, b, first, second)?;
    integer_pair(m.native.bytes_at(pc, 8)?).then_some(4)
}
fn integer_pair(code: &[u8]) -> bool {
    code.get(..4) == Some(&0x29000801u32.to_le_bytes())
        && code.get(4..8) == Some(&0xd65f03c0u32.to_le_bytes())
}

// A float and a reference are passed in different banks to the constructor.
// The resulting mixed record is not an HFA. Check both exact stores and
// the branch carrying the second field's address to the write barrier.
fn float_stores(words: [u32; 3], pc: u64, kind: u8, barrier: impl Fn(u64) -> bool) -> bool {
    let store = match kind {
        12 => 0xbd00_0000, // str s0, [x0]
        13 => 0xfd00_0000, // str d0, [x0]
        _ => return false,
    };
    words[0] == store
        && words[1] == 0xf800_8c01 // str x1, [x0, #8]!
        && pc.checked_add(8)
            .and_then(|at| crate::helpers::destination(at, words[2], false))
            .is_some_and(barrier)
}

pub(super) fn float_reference(
    m: &Model<'_>,
    t: TypeInfo,
    members: &[Field],
    bytes: i64,
) -> Option<()> {
    let [a, b] = members else { return None };
    let owner = t.definition?;
    let d = m.md.types.get(owner as usize)?;
    let first = m.info(a.ty as u32)?;
    let second = m.info(b.ty as u32)?;
    if bytes != 16
        || pack(d)? != 8
        || first.by_ref
        || !matches!(first.kind, 12 | 13)
        || !reference(m, second)
        || [a.ty, b.ty] != arguments(m, t, d)?.as_slice()
        || [a.offset, b.offset] != [HEADER, HEADER + 8]
        || [a.width, b.width] != [if first.kind == 12 { 4 } else { 8 }, 8]
    {
        return None;
    }
    let pc = pair_constructor(m, owner, a, b, first, second)?;
    let words: [[u8; 4]; 3] = m
        .native
        .bytes_at(pc, 12)?
        .as_chunks::<4>()
        .0
        .try_into()
        .ok()?;
    float_stores(words.map(u32::from_le_bytes), pc, first.kind, |to| {
        m.helpers
            .get(&to)
            .is_some_and(|h| h.name == "il2cpp_codegen_write_barrier_dirty")
    })
    .then_some(())
}

fn pair_constructor(
    m: &Model<'_>,
    owner: u32,
    a: &Field,
    b: &Field,
    first: TypeInfo,
    second: TypeInfo,
) -> Option<u64> {
    let ctors = m.layout_ctors.get(&owner)?;
    let mut found = None;
    // Check the exact MethodSpec or the canonical reference-sharing form.
    // Reject conflicting registrations, independent of iteration order.
    for &(spec, pc) in ctors {
        let mid = m.native.method_spec(spec)? as usize;
        let method = m.md.methods.get(mid)?;
        let [x, y] = method.parameters.as_slice() else {
            return None;
        };
        let same = |field: &Field, parameter: i32, position: u16| {
            let ty = m.info(m.md.fields.get(field.number)?.type_index as u32)?;
            let arg = m.info(parameter as u32)?;
            Some(
                ty.kind == 0x13
                    && m.md.generic_parameters.get(ty.data as usize)?.number == position
                    && !ty.by_ref
                    && arg.kind == ty.kind
                    && !arg.by_ref
                    && arg.data == ty.data,
            )
        };
        if !same(a, x.type_index, 0)? || !same(b, y.type_index, 1)? {
            continue;
        }
        let actual = m.native.owner_arguments(spec, 2)?;
        let matches = |ty: TypeInfo, addr: u64| {
            let raw = m.native.type_at(addr)?;
            Some(
                !raw.by_ref
                    && ((raw.kind == ty.kind && raw.data == ty.data)
                        || (reference(m, ty) && raw.kind == 0x1c)),
            )
        };
        if !matches(first, *actual.first()?)? || !matches(second, *actual.get(1)?)? {
            continue;
        }
        if found.replace(pc).is_some_and(|old| old != pc) {
            return None;
        }
    }
    found
}

/// A two-parameter generic may place a large indirect record before
/// an integer. Do not infer the order of an auto-layout instantiation
/// from its size. Require its closed constructor to prove both offsets.
pub(crate) fn indirect_prefix(
    m: &Model<'_>,
    ty: i32,
    result: TypeInfo,
    bytes: i64,
) -> Option<usize> {
    let t = m.info(ty as u32)?;
    let owner = t.definition?;
    let d = m.md.types.get(owner as usize)?;
    if t.by_ref
        || t.kind != 0x15
        || d.flags & 0x18 != 0
        || d.bitfield & 3 != 1
        || d.field_count != 2
        || pack(d)? != 8
        || !closed_element(m, t)
        || !m.layout_ctors.contains_key(&owner)
        || !(24..=64).contains(&bytes)
        || bytes % 8 != 0
    {
        return None;
    }
    let [a, b] = fields(m, ty)? else { return None };
    let first = m.info(a.ty as u32)?;
    let second = m.info(b.ty as u32)?;
    let raw = m.info(m.md.fields.get(a.number)?.type_index as u32)?;
    if first.kind != 0x11
        || first.by_ref
        || result.by_ref
        || result.kind != first.kind
        || result.data != first.data
        || first.definition != result.definition
        || !complete_value(m, first, bytes)
        || !matches!(second.kind, 8 | 9)
        || second.by_ref
        || raw.attributes & 0x57 != 6
        || [a.ty, b.ty] != arguments(m, t, d)?.as_slice()
        || [a.width, b.width] != [bytes, 4]
        || [a.offset, b.offset] != [HEADER, HEADER + bytes]
    {
        return None;
    }
    let pc = pair_constructor(m, owner, a, b, first, second)?;
    let code = m.native.bytes_at(pc, 96)?;
    prefix_writes(code, pc, bytes, |to| {
        m.helpers
            .get(&to)
            .is_some_and(|h| h.name == "il2cpp_codegen_write_barrier_dirty")
    })
    .then_some(a.number)
}

// The constructor receives a copy in X1 and the scalar in W2. Track
// register identity through scheduling, and match every destination
// byte exactly once. A barrier may separate the two member stores.
fn prefix_writes(code: &[u8], pc: u64, bytes: i64, barrier: impl Fn(u64) -> bool) -> bool {
    use Value::*;
    let mut regs = [Unknown; 64];
    regs[0] = This(0);
    regs[1] = First;
    regs[2] = Second;
    let mut words = 0u16;
    let mut scalar = false;
    for (i, w) in code.as_chunks::<4>().0.iter().take(24).enumerate() {
        let word = u32::from_le_bytes(*w);
        let ins = decode(word, pc + 4 * i as u64);
        let rd = (word & 31) as usize;
        let rn = ((word >> 5) & 31) as usize;
        let rm = ((word >> 16) & 31) as usize;
        let rt2 = ((word >> 10) & 31) as usize;
        match ins.flow {
            Flow::Return if word == 0xd65f03c0 => return scalar && words == (1 << (bytes / 8)) - 1,
            Flow::Call(to) if barrier(to) && regs[0] == This(0) => {
                regs[..19].fill(Unknown);
                regs[30..].fill(Unknown);
            }
            Flow::Next if word & 0xffe0_ffe0 == 0xaa00_03e0 && rd != 31 => regs[rd] = regs[rm],
            Flow::Next if word & 0xffe0_ffe0 == 0x2a00_03e0 && rd != 31 && regs[rm] == Second => {
                regs[rd] = Second
            }
            Flow::Next
                if rn == 31
                    && ins.memory.is_some()
                    && ins.operands.first().is_some_and(|s| s.starts_with('x'))
                    && matches!(ins.mnemonic.as_str(), "str" | "stp" | "ldr" | "ldp") =>
            {
                if ins.mnemonic.starts_with('l') {
                    regs[rd] = Unknown;
                    if ins.mnemonic == "ldp" {
                        regs[rt2] = Unknown;
                    }
                }
            }
            Flow::Next => {
                let Some(mem) = ins.memory.as_ref() else {
                    return false;
                };
                if mem.index.is_some() || mem.writeback || mem.post_index || mem.offset < 0 {
                    return false;
                }
                if word & 0xffc0_0000 == 0xb900_0000
                    && regs[rn] == This(0)
                    && regs[rd] == Second
                    && mem.offset == bytes
                    && !scalar
                {
                    scalar = true;
                    continue;
                }
                let Some((width, n)) = crate::stack::layout(&ins) else {
                    return false;
                };
                let load = matches!(ins.mnemonic.as_str(), "ldr" | "ldp");
                if !load && !matches!(ins.mnemonic.as_str(), "str" | "stp")
                    || regs[rn] != if load { First } else { This(0) }
                    || mem.offset % 8 != 0
                    || mem.offset + width * n as i64 > bytes
                    || n == 2 && rd == rt2
                {
                    return false;
                }
                for (j, &r) in [rd, rt2].iter().take(n).enumerate() {
                    let r = match (width, ins.operands[j].as_bytes().first()) {
                        (8, Some(b'x')) if r < 31 && r != rn => r,
                        (16, Some(b'q')) => 32 + r,
                        _ => return false,
                    };
                    let off = mem.offset + j as i64 * width;
                    if load {
                        regs[r] = Chunk(off);
                    } else {
                        let mask = ((1u16 << (width / 8)) - 1) << (off / 8);
                        if regs[r] != Chunk(off) || words & mask != 0 {
                            return false;
                        }
                        words |= mask;
                    }
                }
            }
            _ => return false,
        }
    }
    false
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Value {
    Unknown,
    This(i64),
    First,
    Second,
    Chunk(i64),
}

// Bounded straight-line proof, independent of the caller's SSA. Stores of
// a large by-copy parameter may arrive out of order. Every chunk must map
// to the same relative byte offset and occur exactly once.
fn writes(code: &[u8], pc: u64, left: i64, right: i64, barrier: impl Fn(u64) -> bool) -> bool {
    let mut regs = [Value::Unknown; 64];
    regs[0] = Value::This(0);
    regs[1] = Value::First;
    regs[2] = Value::Second;
    let mut first = false;
    let mut seen = 0u16;
    let mut count = 0;
    for (n, bytes) in code.as_chunks::<4>().0.iter().take(16).enumerate() {
        let word = u32::from_le_bytes(*bytes);
        let ins = decode(word, pc + 4 * n as u64);
        let rd = (word & 31) as usize;
        let rn = ((word >> 5) & 31) as usize;
        let rm = ((word >> 16) & 31) as usize;
        let rt2 = ((word >> 10) & 31) as usize;
        match ins.flow {
            Flow::Return if word == 0xd65f03c0 => return first && count == right,
            Flow::Jump(to) if barrier(to) => return first && count == right,
            Flow::Call(to) if barrier(to) => {
                regs[..19].fill(Value::Unknown);
                regs[30..].fill(Value::Unknown);
            }
            Flow::Next if word & 0xffe0_ffe0 == 0xaa00_03e0 => regs[rd] = regs[rm],
            Flow::Next
                if word & 0xffff_fc00 == 0x1200_0000 && left == 1 && regs[rn] == Value::First =>
            {
                regs[rd] = Value::First
            }
            Flow::Next if word & 0xffc0_0000 == 0x9100_0000 => {
                let Value::This(offset) = regs[rn] else {
                    return false;
                };
                regs[rd] = Value::This(offset + i64::from(word >> 10 & 4095));
            }
            Flow::Next
                if rn == 31
                    && ins.operands.first().is_some_and(|x| x.starts_with('x'))
                    && matches!(ins.mnemonic.as_str(), "str" | "stp" | "ldr" | "ldp") =>
            {
                if ins.mnemonic.starts_with('l') {
                    regs[rd] = Value::Unknown;
                    if ins.mnemonic == "ldp" {
                        regs[rt2] = Value::Unknown
                    }
                }
            }
            Flow::Next => {
                let Some(mem) = ins.memory else { return false };
                if mem.index.is_some() || mem.post_index || rn == 31 || rd == 31 {
                    return false;
                }
                if word & 0xffc0_0000 == 0xad40_0000
                    && regs[rn] == Value::Second
                    && right > 16
                    && rd != rt2
                {
                    regs[32 + rd] = Value::Chunk(mem.offset);
                    regs[32 + rt2] = Value::Chunk(mem.offset + 16);
                    continue;
                }
                let Value::This(base) = regs[rn] else {
                    return false;
                };
                let offset = base + mem.offset;
                match (word & 0xffc0_0000, regs[rd]) {
                    (0x3900_0000, Value::First) if left == 1 && offset == 0 && !first => {
                        first = true
                    }
                    (0xb900_0000, Value::First) if left == 4 && offset == 0 && !first => {
                        first = true
                    }
                    (0xf900_0000, Value::First) if left == 8 && offset == 0 && !first => {
                        first = true
                    }
                    (_, Value::Second)
                        if word & 0xffe0_0c00 == 0xf800_0c00
                            && offset == 8
                            && right == 8
                            && count == 0
                            && rd != rn =>
                    {
                        count = 8
                    }
                    _ if word & 0xffe0_0c00 == 0x3c80_0000 && right > 16 => {
                        let Value::Chunk(at) = regs[32 + rd] else {
                            return false;
                        };
                        if at < 0
                            || at + 16 > right
                            || at % 16 != 0
                            || offset != 8 + at
                            || seen & (1 << (at / 16)) != 0
                        {
                            return false;
                        }
                        seen |= 1 << (at / 16);
                        count += 16;
                    }
                    _ => return false,
                }
                if mem.writeback {
                    regs[rn] = Value::This(offset)
                }
            }
            _ => return false,
        }
        regs[31] = Value::Unknown;
    }
    false
}

#[cfg(test)]
mod tests {
    #[test]
    fn mixed_pair_requires_the_fp_bank_reference_address_and_barrier() {
        let valid = [0xbd00_0000, 0xf800_8c01, 0x1400_0002];
        let check = |w, kind| super::float_stores(w, 0x1000, kind, |to| to == 0x1010);
        assert!(check(valid, 12));
        assert!(check([0xfd00_0000, valid[1], valid[2]], 13));
        assert!(!check(valid, 13));
        assert!(!check(valid, 8));
        for (i, word) in [
            (0, 0xbd00_0001), // s1
            (0, 0xbd00_0400), // offset 4
            (0, 0xb900_0001), // integer bank
            (1, 0xf800_8c02), // x2
            (1, 0xf900_0401), // no writeback
            (1, 0xf800_4c01), // offset 4
            (1, 0xb800_8c01), // truncated
            (2, 0x9400_0002), // BL
            (2, 0x1400_0001), // wrong helper
        ] {
            let mut invalid = valid;
            invalid[i] = word;
            assert!(!check(invalid, 12), "{word:x}");
        }
    }

    use super::writes;
    #[test]
    fn integer_pair_uses_both_original_sources_in_order() {
        let check = |store: u32, ret: u32| {
            super::integer_pair(&[store.to_le_bytes(), ret.to_le_bytes()].concat())
        };
        let ret = 0xd65f03c0;
        assert!(check(0x29000801, ret));
        for word in [0x29000402, 0x29000821, 0x29008801, 0xa9000801, 0x29400801] {
            assert!(!check(word, ret));
        }
        assert!(!check(0x29000801, 0x14000001));
        assert!(!super::integer_pair(&0x29000801u32.to_le_bytes()));
    }
    fn check(words: &[u32], l: i64, r: i64) -> bool {
        let code: Vec<_> = words.iter().flat_map(|w| w.to_le_bytes()).collect();
        writes(&code, 0x1000, l, r, |pc| pc == 0x1400)
    }
    #[test]
    fn order_requires_distinct_full_width_stores_and_verified_calls() {
        let pair = [0x39000001, 0xaa0203e1, 0xf8008c02, 0x140000fd];
        assert!(check(&pair, 1, 8));
        let mut integer = pair;
        integer[0] = 0xb9000001; // STR W1,[X0]
        assert!(check(&integer, 4, 8));
        assert!(!check(&integer, 1, 8));
        for op in [0xb9000002, 0xb9000401, 0xf9000001, 0xbd000001, 0x39000001] {
            integer[0] = op;
            assert!(!check(&integer, 4, 8));
        }
        for (i, w) in [
            (0, 0x39000002),
            (0, 0x39000401),
            (1, 0xaa0303e2),
            (2, 0xf8004c02),
            (2, 0xb8008c02),
            (3, 0x140000fe),
        ] {
            let mut bad = pair;
            bad[i] = w;
            assert!(!check(&bad, 1, 8));
        }
        let refs = [
            0xaa0203f3, 0xaa0003f4, 0xf9000001, 0x940000fd, 0xf8008e93, 0x140000fb,
        ];
        assert!(check(&refs, 8, 8));
        let mut bad = refs;
        bad[4] = 0xf8008e82;
        assert!(!check(&bad, 8, 8));
    }
    #[test]
    fn copy_checks_every_chunk_by_offset_and_source() {
        let words = [
            0x12000028, 0x39000008, 0xad400041, 0x3c818000, 0x3c808001, 0xd65f03c0,
        ];
        assert!(check(&words, 1, 32));
        assert!(!check(&words, 1, 48));
        for (i, w) in [
            (0, 0x12000048),
            (2, 0xad400061),
            (3, 0x3c818001),
            (4, 0x3c818000),
            (5, 0x14000001),
        ] {
            let mut bad = words;
            bad[i] = w;
            assert!(!check(&bad, 1, 32));
        }
    }
}

// A mixed two-word record can carry two 32-bit scalars in its first word
// and a managed reference in the second. Neither the size nor an open
// definition's offsets establish that ordering. Require the actual stores
// in an exact or reference-shared constructor, including the card mark.
fn mixed_record(m: &Model<'_>, t: TypeInfo, fields: &[Field], bytes: i64) -> Option<()> {
    let [a, b, c] = fields else { return None };
    let owner = t.definition?;
    let d = m.md.types.get(owner as usize)?;
    if bytes != 16
        || pack(d)? != 8
        || [a.offset, b.offset, c.offset] != [HEADER, HEADER + 4, HEADER + 8]
        || [a.width, b.width, c.width] != [4, 4, 8]
    {
        return None;
    }
    let args = arguments(m, t, d)?;
    if [a.ty, b.ty, c.ty] != args.as_slice() {
        return None;
    }
    let scalar = |index| {
        let f = m.info(index as u32)?;
        (!f.by_ref && matches!(f.kind, 8 | 9 | 12)).then_some(f.kind)
    };
    let first = scalar(a.ty)?;
    let second = scalar(b.ty)?;
    if !reference(m, m.info(c.ty as u32)?) {
        return None;
    }
    let pc = ordered_constructor(m, t, fields, Some(2))?;
    let code = m.native.bytes_at(pc, 16)?;
    mixed_stores(code, pc, [first, second], |to| {
        m.helpers
            .get(&to)
            .is_some_and(|h| h.name == "il2cpp_codegen_write_barrier_dirty")
    })
    .then_some(())
}

fn mixed_stores(code: &[u8], pc: u64, kinds: [u8; 2], barrier: impl Fn(u64) -> bool) -> bool {
    let (mut gpr, mut fp) = (1u32, 0u32);
    let scalar = kinds.map(|k| {
        if k == 12 {
            let i = fp;
            fp += 1;
            (true, i)
        } else {
            let i = gpr;
            gpr += 1;
            (false, i)
        }
    });
    let mut mask = 0;
    let mut card = false;
    for (i, bytes) in code.as_chunks::<4>().0.iter().take(4).enumerate() {
        let word = u32::from_le_bytes(*bytes);
        if card {
            return matches!(decode(word,pc+4*i as u64).flow, Flow::Jump(t) if barrier(t));
        }
        let rd = word & 31;
        if (word >> 5) & 31 != 0 {
            return false;
        }
        match word & 0xffc0_0000 {
            // STP S,S or W,W with signed offset zero and no writeback.
            0x2d00_0000 | 0x2900_0000 if mask == 0 && (word >> 15) & 127 == 0 => {
                let vector = word & (1 << 26) != 0;
                if scalar != [(vector, rd), (vector, (word >> 10) & 31)] {
                    return false;
                }
                mask = 3;
            }
            // STR S or W in either order.
            0xbd00_0000 | 0xb900_0000 => {
                let n = ((word >> 10) & 4095) as usize;
                if n > 1 || mask & (1 << n) != 0 || scalar[n] != (word & (1 << 26) != 0, rd) {
                    return false;
                }
                mask |= 1 << n;
            }
            // STR X,[X0,#8]! also forms the exact barrier address.
            0xf800_0000 if mask == 3 && (word & 0x003f_ffff) == (0x8c00 | gpr) => card = true,
            _ => return false,
        }
    }
    false
}

#[cfg(test)]
#[test]
fn mixed_records_follow_the_abi_and_require_the_reference_store() {
    let check = |ops: &[u32], kinds| {
        let bytes: Vec<_> = ops.iter().flat_map(|op| op.to_le_bytes()).collect();
        mixed_stores(&bytes, 0x1000, kinds, |pc| pc == 0x1100)
    };
    let both = [0x2d000400, 0xf8008c01, 0x1400003e];
    assert!(check(&both, [12, 12]));
    for (n, invalid) in [
        (0, 0x2d000001),
        (0, 0x2d008400),
        (0, 0x2d000420),
        (1, 0xf8008c02),
        (1, 0xf8000c01),
        (1, 0xf9000401),
        (2, 0x1400003f),
        (2, 0xd65f03c0),
    ] {
        let mut words = both;
        words[n] = invalid;
        assert!(!check(&words, [12, 12]));
    }
    assert!(!check(&both, [8, 12]));
    assert!(check(
        &[0xb9000401, 0xbd000000, 0xf8008c02, 0x1400003d],
        [12, 8]
    ));
    assert!(!check(
        &[0xbd000000, 0xbd000000, 0xf8008c02, 0x1400003d],
        [12, 8]
    ));
    assert!(check(&[0x29000801, 0xf8008c03, 0x1400003e], [9, 8]));
}

#[test]
fn indirect_prefix_requires_exact_chunk_map_and_trailing_scalar() {
    let words = [
        0xad400021, 0x2a0203f3, 0xf9401028, 0xaa1f03e1, 0xaa0003f4, 0xf9001008, 0xad000001,
        0x94000001, 0xb9002a93, 0xd65f03c0,
    ];
    let check = |ops: &[u32], bytes, allowed| {
        let code = ops.iter().flat_map(|w| w.to_le_bytes()).collect::<Vec<_>>();
        prefix_writes(&code, 0x1000, bytes, |_| allowed)
    };
    assert!(check(&words, 40, true));
    assert!(!check(&words, 32, true));
    assert!(!check(&words, 40, false));
    for (i, w) in [
        (0, 0xad400401),
        (1, 0x2a0303f3),
        (2, 0xf9400c28),
        (4, 0xaa0103f4),
        (5, 0xf9000c08),
        (6, 0xad000400),
        (8, 0xb9002693),
    ] {
        let mut bad = words;
        bad[i] = w;
        assert!(!check(&bad, 40, true), "{w:x}");
    }
}

// Require each declared type variable in the same field and argument
// position. A canonical Object is admissible only at a separately
// proven reference slot. Conflicting MethodSpecs invalidate the proof.
fn ordered_constructor(
    m: &Model<'_>,
    t: TypeInfo,
    fields: &[Field],
    shared: Option<usize>,
) -> Option<u64> {
    let owner = t.definition?;
    let d = m.md.types.get(owner as usize)?;
    let mut found = None;
    for &(spec, pc) in m.layout_ctors.get(&owner)? {
        let mid = m.native.method_spec(spec)? as usize;
        let method = m.md.methods.get(mid)?;
        if method.declaring_type != owner
            || method.parameters.len() != fields.len()
            || method.flags & 0x2450 != 0
            || m.info(method.return_type as u32)?.kind != 1
        {
            continue;
        }
        let actual = m.native.owner_arguments(spec, fields.len() as u32)?;
        let matches = fields
            .iter()
            .zip(&method.parameters)
            .enumerate()
            .all(|(i, (f, p))| {
                let check = || {
                    let field = m.info(m.md.fields.get(f.number)?.type_index as u32)?;
                    let param = m.info(p.type_index as u32)?;
                    let var = m.md.generic_parameters.get(field.data as usize)?;
                    let instantiated = m.info(f.ty as u32)?;
                    let raw = m.native.type_at(*actual.get(i)?)?;
                    Some(
                        field.kind == 0x13
                            && field.attributes & 0x50 == 0
                            && var.owner as i32 == d.generic_container
                            && usize::from(var.number) == i
                            && !field.by_ref
                            && !param.by_ref
                            && field.kind == param.kind
                            && field.data == param.data
                            && !raw.by_ref
                            && ((raw.kind == instantiated.kind && raw.data == instantiated.data)
                                || (Some(i) == shared && raw.kind == 0x1c)),
                    )
                };
                check() == Some(true)
            });
        if matches && found.replace(pc).is_some_and(|prev| prev != pc) {
            return None;
        }
    }
    found
}
/// A field's offset in a closed auto-layout record cannot be derived
/// from the metadata order alone. Require that every public scalar has
/// one matching parameter and the exact native store at that offset.
/// This verifies the slots, not the amount of tail padding.
pub(crate) fn scalar_record(m: &Model<'_>, ty: i32, bytes: i64) -> Option<()> {
    let t = m.info(ty as u32)?;
    let d = m.md.types.get(t.definition? as usize)?;
    if t.kind != 0x15
        || t.by_ref
        || d.bitfield & 3 != 1
        || d.flags & 0x18 != 0
        || !(2..=7).contains(&d.field_count)
        || pack(d)? != 8
        || !closed_element(m, t)
    {
        return None;
    }
    let members = fields(m, ty)?;
    if members.len() != d.field_count as usize {
        return None;
    }
    let args = arguments(m, t, d)?;
    if !members.iter().map(|f| f.ty).eq(args) {
        return None;
    }
    let mut kinds = [0u8; 7];
    for (i, f) in members.iter().enumerate() {
        let leaf = m.info(f.ty as u32)?;
        let declared = m.md.fields.get(f.number)?;
        let attr = m.info(declared.type_index as u32)?.attributes;
        if f.is_static
            || f.number != d.field_start as usize + i
            || leaf.by_ref
            || attr & 0x57 != 6
            || declared.name.is_empty()
            || crate::model::ident(&declared.name) != declared.name
            || members[..i]
                .iter()
                .any(|prev| m.md.fields[prev.number].name == declared.name)
        {
            return None;
        }
        kinds[i] = leaf.kind;
    }
    let pc = ordered_constructor(m, t, members, None)?;
    let limit = constructor_window(pc, members.len(), m.native.function_end(pc), |at| {
        m.unregistered(at)
    })?;
    let code = m.native.bytes_at(pc, limit)?;
    scalar_stores(code, members, &kinds[..members.len()], bytes).then_some(())
}

// Cap even the shortest straight-line witness at every known start
// (including helpers and MethodSpecs) and the exclusive DWARF end.
fn constructor_window(
    pc: u64,
    fields: usize,
    end: Option<u64>,
    unregistered: impl Fn(u64) -> bool,
) -> Option<usize> {
    if !pc.is_multiple_of(4)
        || !(2..=7).contains(&fields)
        || end.is_some_and(|p| p <= pc || !p.is_multiple_of(4))
    {
        return None;
    }
    for n in 1..=fields + 1 {
        let at = pc.checked_add(n as u64 * 4)?;
        if end == Some(at) || n == fields + 1 || !unregistered(at) {
            return Some(4 * n);
        }
    }
    None
}

/// Require a permutation of immediate STR/STP to X0 followed by RET.
/// GPR and SIMD argument allocation advance independently under AAPCS64.
fn scalar_stores(code: &[u8], fields: &[Field], kinds: &[u8], bytes: i64) -> bool {
    if fields.len() != kinds.len() || !(2..=7).contains(&fields.len()) {
        return false;
    }
    let Some(limit) = HEADER.checked_add(bytes) else {
        return false;
    };
    let mut previous = HEADER;
    let mut wanted = [(0u32, 0u32, 0i64); 7];
    let (mut gpr, mut fp) = (1, 0);
    for (i, (f, kind)) in fields.iter().zip(kinds).enumerate() {
        let (op, width, reg) = match kind {
            2 | 5 => (0x39000000, 1, &mut gpr),
            8 | 9 => (0xb9000000, 4, &mut gpr),
            10 | 11 => (0xf9000000, 8, &mut gpr),
            12 => (0xbd000000, 4, &mut fp),
            13 => (0xfd000000, 8, &mut fp),
            _ => return false,
        };
        if f.width != width
            || f.offset < previous
            || f.offset % width != 0
            || f.offset.checked_add(width).is_none_or(|end| end > limit)
        {
            return false;
        }
        previous = f.offset + width;
        wanted[i] = (op, *reg, f.offset - HEADER);
        *reg += 1;
    }
    let mut remaining = (1u8 << fields.len()) - 1;
    for b in code.as_chunks::<4>().0 {
        let w = u32::from_le_bytes(*b);
        if w == 0xd65f03c0 {
            return remaining == 0;
        }
        if w & 0x3e0 != 0 {
            return false;
        }
        let opcode = w & 0xffc00000;
        let (op, width, count) = match opcode {
            0x39000000 => (opcode, 1, 1),
            0xb9000000 | 0xbd000000 => (opcode, 4, 1),
            0xf9000000 | 0xfd000000 => (opcode, 8, 1),
            0x29000000 => (0xb9000000, 4, 2),
            0xa9000000 => (0xf9000000, 8, 2),
            0x2d000000 => (0xbd000000, 4, 2),
            0x6d000000 => (0xfd000000, 8, 2),
            _ => return false,
        };
        let offset = if count == 1 {
            ((w >> 10) & 4095) as i64
        } else {
            ((w as i32) << 10 >> 25) as i64
        };
        for n in 0..count {
            let register = if n == 0 { w & 31 } else { (w >> 10) & 31 };
            let Some(i) = wanted
                .iter()
                .position(|&slot| slot == (op, register, width * (offset + n)))
            else {
                return false;
            };
            if remaining & (1 << i) == 0 {
                return false;
            }
            remaining &= !(1 << i);
        }
    }
    false
}

#[cfg(test)]
mod scalar_tests {
    use super::*;

    #[test]
    fn scalar_member_stores_require_exact_register_lane_and_all_fields() {
        fn check(kinds: &[u8], offsets: &[i64], code: &[u32]) -> bool {
            let fields: Vec<_> = offsets
                .iter()
                .zip(kinds)
                .enumerate()
                .map(|(number, (&offset, &kind))| Field {
                    number,
                    ty: number as i32,
                    offset: HEADER + offset,
                    width: match kind {
                        2 => 1,
                        10 | 13 => 8,
                        _ => 4,
                    },
                    is_static: false,
                })
                .collect();
            let bytes: Vec<_> = code.iter().flat_map(|x| x.to_le_bytes()).collect();
            scalar_stores(&bytes, &fields, kinds, 32)
        }
        const RET: u32 = 0xd65f03c0;
        let mixed = [0xb9000001, 0x2d008400, 0xb9000c02, RET];
        let accepts = |code: &[u32]| check(&[8, 12, 12, 8], &[0, 4, 8, 12], code);
        assert!(accepts(&mixed));
        assert!(accepts(&[mixed[2], mixed[1], mixed[0], RET]));
        for (index, replacement) in [
            (0, 0xb9000021),
            (0, 0xb9000002),
            (0, 0xf9000001),
            (0, 0xb9000c02),
            (1, 0x2d008001),
            (1, 0x29008400),
            (1, 0x2d808400),
            (1, 0x2d000400),
            (1, 0xd503201f),
            (2, RET),
            (3, 0x14000001),
        ] {
            let mut bad = mixed;
            bad[index] = replacement;
            assert!(!accepts(&bad));
        }
        assert!(!accepts(&mixed[..3]));
        assert!(!check(&[8, 12, 12, 8], &[0, 4, 12, 16], &mixed));
        assert!(check(
            &[2, 2, 12, 2, 12],
            &[0, 1, 4, 8, 12],
            &[
                0x39000001, 0x39000402, 0xbd000400, 0x39002003, 0xbd000c01, RET
            ]
        ));
        assert!(check(&[10, 10], &[0, 8], &[0xa9000801, RET]));
        assert!(check(&[13, 13], &[0, 8], &[0x6d000400, RET]));
        assert!(!check(&[8, 8], &[0, 4], &[0x29000801, 0x29000801, RET]));
        assert!(!check(&[8, 8], &[0, 4], &[0x29000801, 0x94000000, RET]));
    }
}

#[test]
fn scalar_constructor_stays_inside_known_function_and_record() {
    let pc = 0x1234_u64;
    let window = |end, next| constructor_window(pc, 4, end, |p| p != next);
    assert_eq!(window(Some(pc + 16), 0), Some(16));
    assert_eq!(window(Some(pc + 16), pc + 8), Some(8));
    assert_eq!(window(Some(pc + 8), pc + 12), Some(8));
    assert_eq!(window(None, pc + 4), Some(4));
    assert_eq!(window(None, 0), Some(20));
    assert!(window(Some(pc - 4), 0).is_none());
    assert!(window(Some(pc + 7), 0).is_none());
    assert!(constructor_window(u64::MAX - 3, 4, None, |_| true).is_none());
    let pair = [0x29000801u32, 0xd65f03c0]
        .into_iter()
        .flat_map(u32::to_le_bytes)
        .collect::<Vec<_>>();
    let field = |offset| Field {
        offset,
        width: 4,
        ty: 0,
        number: 0,
        is_static: false,
    };
    let check = |bytes, offset, limit| {
        scalar_stores(&pair[..limit], &[field(16), field(offset)], &[8, 8], bytes)
    };
    assert!(check(8, 20, 8));
    assert!(!check(7, 20, 8));
    assert!(!check(8, 18, 8));
    assert!(!check(8, 20, window(None, pc + 4).unwrap()));
    assert!(!check(i64::MAX, 20, 8));
}
