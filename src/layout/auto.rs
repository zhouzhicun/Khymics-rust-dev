//! Verify the order of two fields in an auto-layout generic value using a
//! registered native constructor. Canonical sharing may replace a managed
//! reference with System.Object but never a value type with a placeholder.
use super::*;
use crate::arm64::{Flow, decode};

pub(super) fn confirmed(m: &Model<'_>, t: TypeInfo, members: &[Field], bytes: i64) -> bool {
    witness(m, t, members, bytes).is_some()
}

fn witness(m: &Model<'_>, t: TypeInfo, members: &[Field], bytes: i64) -> Option<()> {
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
        || !(first.kind == 2 || reference(m, first))
        || !(reference(m, second)
            || (second.kind == 0x11
                && b.width > 16
                && indirect_size(m, second).map(i64::from) == Some(b.width)))
    {
        return None;
    }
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
    let pc = found?;
    let code = m.native.bytes_at(pc, 64)?;
    writes(code, pc, a.width, b.width, |to| {
        m.helpers
            .get(&to)
            .is_some_and(|h| h.name == "il2cpp_codegen_write_barrier_dirty")
    })
    .then_some(())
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
    use super::writes;
    fn check(words: &[u32], l: i64, r: i64) -> bool {
        let code: Vec<_> = words.iter().flat_map(|w| w.to_le_bytes()).collect();
        writes(&code, 0x1000, l, r, |pc| pc == 0x1400)
    }
    #[test]
    fn order_requires_distinct_full_width_stores_and_verified_calls() {
        let pair = [0x39000001, 0xaa0203e1, 0xf8008c02, 0x140000fd];
        assert!(check(&pair, 1, 8));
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
