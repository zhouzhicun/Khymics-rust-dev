//! An open definition with VAR fields has no single ABI. Prove a flat
//! floating-point record from one exact closed constructor, without
//! traversing its callees or reentering the recursive layout cache.
use super::{Hfa, Model, TypeInfo};

pub(super) fn shape(m: &Model<'_>, t: TypeInfo) -> Option<Hfa> {
    let owner = t.definition?;
    let ctors = m.layout_ctors.get(&owner)?;
    let d = m.md.types.get(owner as usize)?;
    let n = d.field_count;
    let gc = m.md.generic_containers.get(d.generic_container as usize)?;
    if !(2..=4).contains(&n)
        || gc.owner != owner
        || gc.is_method
        || gc.parameter_count != n
        || d.bitfield & 3 != 1
        || d.flags & 0x18 != 0
        || crate::layout::pack(d)? != 8
    {
        return None;
    }
    let args = m.native.class_arguments(t, n)?;
    let first = m.native.type_at(*args.first()?)?;
    let bits = match first.kind {
        12 => 32,
        13 => 64,
        _ => return None,
    };
    if args.iter().any(|&a| a != args[0]) || first.by_ref {
        return None;
    }
    let fields =
        m.md.fields
            .get(d.field_start as usize..d.field_start.checked_add(n)? as usize)?;
    for (i, field) in fields.iter().enumerate() {
        let f = m.info(field.type_index as u32)?;
        let id = gc.parameter_start.checked_add(i as u32)?;
        let gp = m.md.generic_parameters.get(id as usize)?;
        if f.by_ref
            || f.kind != 0x13
            || f.data != u64::from(id)
            || f.attributes & 0x57 != 6
            || gp.owner != d.generic_container as u32
            || gp.number as usize != i
        {
            return None;
        }
    }
    let mut found = None;
    for &(spec, pc) in ctors {
        if m.native.owner_arguments(spec, n)? != args {
            continue;
        }
        let method = m.md.methods.get(m.native.method_spec(spec)? as usize)?;
        for (field, p) in fields.iter().zip(&method.parameters) {
            let a = m.info(p.type_index as u32)?;
            if a.by_ref
                || a.kind != 0x13
                || a.data != m.info(field.type_index as u32)?.data
                || !field.name.eq_ignore_ascii_case(&p.name)
            {
                return None;
            }
        }
        if found.replace(pc).is_some_and(|prev| prev != pc) {
            return None;
        }
    }
    let pc = found?;
    let frame = m.native.function_range(pc)?;
    let bytes = frame.end.checked_sub(pc)?;
    if frame.start != pc || bytes > 20 {
        return None;
    }
    stores(m.native.bytes_at(pc, bytes as usize)?, bits, n).then_some((bits, n as u8))
}

// Accept only an entire leaf constructor consisting of STR/STP (unsigned
// or signed offset, no writeback) to x0 and RET. Each parameter must be
// written once to the corresponding lane. Store order is immaterial.
fn stores(code: &[u8], bits: u8, n: u32) -> bool {
    let Some(body) = code.strip_suffix(&0xd65f03c0u32.to_le_bytes()) else {
        return false;
    };
    let (words, rest) = body.as_chunks::<4>();
    if !rest.is_empty() {
        return false;
    }
    let (single, pair) = match bits {
        32 => (0xbd000000, 0x2d000000),
        64 => (0xfd000000, 0x6d000000),
        _ => return false,
    };
    let mut written = 0u32;
    for &bytes in words {
        let word = u32::from_le_bytes(bytes);
        let lane = word & 31;
        if lane >= n {
            return false;
        }
        let mask = if word == single | (lane << 10) | lane {
            1
        } else if lane + 1 < n && word == pair | (lane << 15) | ((lane + 1) << 10) | lane {
            3
        } else {
            return false;
        } << lane;
        if written & mask != 0 {
            return false;
        }
        written |= mask;
    }
    written == (1 << n) - 1
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn exact_float_stores_require_all_lanes_and_no_other_effects() {
        let check = |bits, n, words: &[u32]| {
            stores(
                &words
                    .iter()
                    .flat_map(|w| w.to_le_bytes())
                    .collect::<Vec<_>>(),
                bits,
                n,
            )
        };
        let ret = 0xd65f03c0;
        let pair = 0x2d000400;
        let last = 0xbd000802;
        assert!(check(32, 2, &[pair, ret]));
        assert!(check(32, 3, &[last, pair, ret]));
        assert!(check(32, 4, &[pair, 0x2d010c02, ret]));
        assert!(check(64, 3, &[0x6d000400, 0xfd000802, ret]));
        for invalid in [
            vec![pair, last],
            vec![pair, ret],
            vec![pair, last, last, ret],
            vec![pair, last + 32, ret],
            vec![0x2d000001, last, ret],
            vec![pair, last + 1024, ret],
            vec![pair, 0xfd000802, ret],
            vec![pair, last, 0x94000001, ret],
            vec![pair, 0x2d010c02, ret],
        ] {
            assert!(!check(32, 3, &invalid));
        }
        assert!(!check(64, 2, &[pair, ret]));
    }
}
