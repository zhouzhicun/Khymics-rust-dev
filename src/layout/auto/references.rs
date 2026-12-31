//! Verify the storage of a closed auto-layout value made of references.
//! The constructor must store each argument into its own slot and pass
//! that same address and value to a recognized write barrier.
use super::*;

pub(crate) fn reference_record(m: &Model<'_>, index: i32, bytes: i64) -> Option<()> {
    let ty = m.info(index as u32)?;
    let owner = ty.definition?;
    let d = m.md.types.get(owner as usize)?;
    let n = d.field_count;
    if ty.kind != 0x15
        || ty.by_ref
        || d.bitfield & 3 != 1
        || d.flags & 0x18 != 0
        || !(2..=7).contains(&n)
        || bytes != 8 * i64::from(n)
        || pack(d)? != 8
    {
        return None;
    }
    let args = arguments(m, ty, d)?;
    let members = fields(m, index)?;
    if members.len() != n as usize || args.len() != members.len() {
        return None;
    }
    for (i, field) in members.iter().enumerate() {
        let var = m.info(m.md.fields.get(field.number)?.type_index as u32)?;
        let param = m.md.generic_parameters.get(var.data as usize)?;
        if field.is_static
            || field.width != 8
            || field.offset != HEADER + 8 * i as i64
            || field.ty != args[i]
            || !reference(m, m.info(field.ty as u32)?)
            || var.kind != 0x13
            || var.by_ref
            || var.attributes & 0x57 != 6
            || param.owner as i32 != d.generic_container
            || param.number as usize != i
        {
            return None;
        }
    }
    let mut ctor = None;
    for &(spec, pc) in m.layout_ctors.get(&owner)? {
        let method = m.md.methods.get(m.native.method_spec(spec)? as usize)?;
        if method.declaring_type != owner
            || method.parameters.len() != members.len()
            || method.flags & 0x2450 != 0
            || m.info(method.return_type as u32)?.kind != 1
        {
            continue;
        }
        let actual = m.native.owner_arguments(spec, n)?;
        if actual.len() != members.len() {
            return None;
        }
        let mut matches = true;
        for ((f, p), addr) in members.iter().zip(&method.parameters).zip(actual) {
            let formal = m.info(p.type_index as u32)?;
            let raw = m.info(m.md.fields.get(f.number)?.type_index as u32)?;
            let arg = m.info(f.ty as u32)?;
            let inst = m.native.type_at(addr)?;
            if formal.by_ref
                || formal.kind != raw.kind
                || formal.data != raw.data
                || inst.by_ref
                || !(inst.kind == 0x1c || inst.kind == arg.kind && inst.data == arg.data)
            {
                matches = false;
                break;
            }
        }
        if matches && ctor.replace(pc).is_some_and(|old| old != pc) {
            return None;
        }
    }
    let pc = ctor?;
    let code = m.native.bytes_at(pc, 192)?;
    stores(code, pc, n as usize, |to| {
        m.helpers
            .get(&to)
            .is_some_and(|h| h.name == "il2cpp_codegen_write_barrier_dirty")
    })
    .then_some(())
}

#[derive(Clone, Copy, PartialEq)]
enum Source {
    Unknown,
    Address(i64),
    Argument(usize),
}
fn stores(code: &[u8], pc: u64, n: usize, barrier: impl Fn(u64) -> bool) -> bool {
    use Source::*;
    let mut regs = [Unknown; 32];
    regs[0] = Address(0);
    for (i, r) in regs.iter_mut().enumerate().take(n + 1).skip(1) {
        *r = Argument(i);
    }
    let mut seen = 0u8;
    let mut pending = None;
    for (i, bytes) in code.as_chunks::<4>().0.iter().take(48).enumerate() {
        let word = u32::from_le_bytes(*bytes);
        let ins = decode(word, pc + 4 * i as u64);
        let rd = (word & 31) as usize;
        let rn = ((word >> 5) & 31) as usize;
        let rm = ((word >> 16) & 31) as usize;
        let rt2 = ((word >> 10) & 31) as usize;
        match ins.flow {
            Flow::Next if word & 0xffe0_ffe0 == 0xaa00_03e0 && rd != 31 => regs[rd] = regs[rm],
            Flow::Next if word & 0xffc0_0000 == 0x9100_0000 && rd != 31 => {
                let Address(off) = regs[rn] else { return false };
                regs[rd] = Address(off + i64::from(word >> 10 & 4095));
            }
            // SP-relative saves do not alias the receiver. A reload
            // kills the prior value, even for a callee-saved register.
            Flow::Next
                if rn == 31
                    && matches!(ins.mnemonic.as_str(), "stp" | "ldp" | "str" | "ldr")
                    && ins.operands.first().is_some_and(|x| x.starts_with('x'))
                    && ins.memory.as_ref().is_some_and(|a| a.index.is_none()) =>
            {
                if ins.mnemonic.starts_with('l') {
                    regs[rd] = Unknown;
                    if ins.mnemonic == "ldp" {
                        regs[rt2] = Unknown
                    }
                }
            }
            Flow::Next
                if word & 0xffc0_0000 == 0xf900_0000 || word & 0xffe0_0c00 == 0xf800_0c00 =>
            {
                let (Address(base), Argument(arg)) = (regs[rn], regs[rd]) else {
                    return false;
                };
                let Some(mem) = ins.memory else { return false };
                let offset = base + mem.offset;
                let bit = 1 << (arg - 1);
                if pending.is_some() || offset != 8 * (arg as i64 - 1) || seen & bit != 0 {
                    return false;
                }
                seen |= bit;
                pending = Some((Address(offset), Argument(arg)));
                if mem.writeback {
                    regs[rn] = Address(offset);
                }
            }
            Flow::Call(to) | Flow::Jump(to) if barrier(to) => {
                if pending.take() != Some((regs[0], regs[1])) {
                    return false;
                }
                if matches!(ins.flow, Flow::Jump(_)) {
                    return seen == (1 << n) - 1;
                }
                regs[..19].fill(Unknown);
                regs[30] = Unknown;
            }
            Flow::Return if word == 0xd65f03c0 => return seen == (1 << n) - 1 && pending.is_none(),
            _ => return false,
        }
    }
    false
}

#[cfg(test)]
mod tests {
    use super::stores;
    fn check(words: &[u32], n: usize) -> bool {
        let code: Vec<_> = words.iter().flat_map(|v| v.to_le_bytes()).collect();
        stores(&code, 0x1000, n, |target| target == 0x1400)
    }
    #[test]
    fn reference_fields_require_matching_value_address_and_barrier() {
        // Save the other arguments in nonvolatile registers across BL.
        let words = [
            0xaa0303f3, 0xaa0203f4, 0xaa0003f5, 0xf9000001, 0x940000fc, 0xaa1503e0, 0xaa1403e1,
            0xf8008c14, 0x940000f8, 0xf8010eb3, 0xaa1303e1, 0xaa1503e0, 0x140000f4,
        ];
        assert!(check(&words, 3));
        assert!(!check(&words, 4));
        for (i, w) in [
            (0, 0xaa0203f3),  // two identical sources
            (3, 0xb9000001),  // not a whole reference
            (4, 0x940000fd),  // unknown call
            (5, 0xaa0003e0),  // X0 clobbered by BL
            (6, 0xaa1303e1),  // wrong barrier value
            (7, 0xf9000414),  // store without adjusting barrier address
            (9, 0xf8008eb3),  // overlapping destination
            (10, 0x2a1303e1), // truncated argument
            (12, 0xd65f03c0), // missing barrier
        ] {
            let mut bad = words;
            bad[i] = w;
            assert!(!check(&bad, 3), "{i}");
        }
    }
    #[test]
    fn tail_and_regular_barriers_both_require_all_arguments() {
        let mut words = vec![
            0xaa0003f3, 0xaa0203f4, 0xf9000001, 0x940000fd, 0x91002260, 0xaa1403e1, 0xf9000001,
            0x940000f9, 0xd65f03c0,
        ];
        assert!(check(&words, 2));
        words.truncate(8);
        assert!(!check(&words, 2));
        words[7] = 0x140000f9;
        assert!(check(&words, 2));
        assert!(!check(&words, 3));
    }
}
