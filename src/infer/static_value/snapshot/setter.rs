//! A backing-field name alone is not a proof that invoking its setter
//! preserves effects. Check its declaration and complete native body.
use super::*;

fn stores(code: &[u8], offset: i64, size: i64) -> bool {
    // A full float HFA occupies S0:S1 or S0:S3. Require one STP per
    // consecutive pair, no writeback or other instructions, then RET.
    if !matches!(size, 8 | 16) || offset < 16 || offset % 4 != 0 || offset > 252 - (size - 8) {
        return false;
    }
    let pairs = size as usize / 8;
    code.len() == (pairs + 1) * 4
        && code.ends_with(&0xd65f03c0u32.to_le_bytes())
        && (0..pairs).all(|i| {
            let first = 2 * i as u32;
            let index = offset as u32 / 4 + first;
            let stp = 0x2d000000 | index << 15 | (first + 1) << 10 | first;
            code[i * 4..i * 4 + 4] == stp.to_le_bytes()
        })
}

// A bool setter can canonicalize W1 with AND #1. Caller stores are
// restricted to proven 0/1, so the mask cannot change the stored byte.
fn boolean_store(code: &[u8], offset: i64) -> bool {
    if !(16..4096).contains(&offset) || code.len() != 12 {
        return false;
    }
    let r = u32::from(code[0] & 31);
    r != 31
        && code[..4] == (0x12000020 | r).to_le_bytes()
        && code[4..8] == (0x39000000 | (offset as u32) << 10 | r).to_le_bytes()
        && code[8..] == 0xd65f03c0u32.to_le_bytes()
}

impl Analysis {
    pub(crate) fn bool_setter<'a>(
        &self,
        m: &'a Model<'_>,
        caller: usize,
        s: &Step,
    ) -> Option<&'a str> {
        let f = m.md.methods.get(caller)?;
        let d = m.typedef(f.declaring_type);
        let Access::Member(root, part) = self.access(m, s, 0, 1)? else {
            return None;
        };
        let ty = m.info(part.ty as u32)?;
        if root != 0
            || f.flags & 16 != 0
            || d.generic_container >= 0
            || d.flags & 0x30 != 0
            || self.ty(root) != Some(d.byval_type)
            || m.info(d.byval_type as u32)?.kind != 0x12
            || part.number < d.field_start as usize
            || part.number >= d.field_start.checked_add(d.field_count)? as usize
            || part.is_static
            || part.width != 1
            || ty.by_ref
            || ty.kind != 2
            || ty.attributes & 0x77 != 1
            || s.ins.word & 0xffc00000 != 0x39000000
            || s.ins.memory.as_ref()?.offset != part.offset
        {
            return None;
        }
        Some(&m.md.properties[property(m, caller, part)?].name)
    }
}

pub(super) fn property(m: &Model<'_>, caller: usize, part: Field) -> Option<usize> {
    let field = m.md.fields.get(part.number)?;
    let name = field
        .name
        .strip_prefix('<')?
        .strip_suffix(">k__BackingField")?;
    if name.is_empty()
        || crate::model::ident(name) != name
        || m.info(part.ty as u32)?.attributes & 7 != 1
    {
        return None;
    }
    let definition = m.md.methods.get(caller)?.declaring_type;
    let d = m.typedef(definition);
    let start = d.property_start as usize;
    let mut props =
        m.md.properties
            .get(start..start.checked_add(d.property_count as usize)?)?
            .iter()
            .enumerate()
            .filter(|(_, p)| p.name == name);
    let (i, p) = props.next()?;
    let rel = u32::try_from(p.set).ok()?;
    if props.next().is_some() || rel >= d.method_count {
        return None;
    }
    let setter = d.method_start.checked_add(rel)? as usize;
    let f = m.md.methods.get(setter)?;
    let [v] = f.parameters.as_slice() else {
        return None;
    };
    let ty = m.info(v.type_index as u32)?;
    let result = m.info(f.return_type as u32)?;
    if setter == caller
        || f.declaring_type != definition
        || f.name.strip_prefix("set_") != Some(name)
        || f.flags & 0xc50 != 0x800
        || f.impl_flags & 0x20 != 0
        || f.generic_container != -1
        || result.kind != 1
        || result.by_ref
        || ty.by_ref
        || ty.kind != m.info(part.ty as u32)?.kind
        || !match ty.kind {
            2 => part.width == 1,
            0x11 => {
                ty.definition == m.info(part.ty as u32)?.definition
                    && m.hfa(v.type_index) == Some((32, u8::try_from(part.width / 4).ok()?))
            }
            _ => false,
        }
    {
        return None;
    }
    let body = m.body_with_frame(setter, 3).ok()?;
    let frame = body.frame.ok()?;
    (m.unique(body.start) == Some(setter)
        && frame.start == body.start
        && frame.end == body.start + body.bytes.len() as u64
        && !frame.has_lsda()
        && if ty.kind == 2 {
            boolean_store(body.bytes, part.offset)
        } else {
            stores(body.bytes, part.offset, part.width)
        })
    .then_some(start + i)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn bool_mask_and_store_must_use_the_same_register_and_field() {
        let check = |a: u32, b: u32, ret: u32, offset| {
            boolean_store(
                &[a, b, ret]
                    .into_iter()
                    .flat_map(u32::to_le_bytes)
                    .collect::<Vec<_>>(),
                offset,
            )
        };
        let a = 0x12000028;
        let b = 0x3901d008;
        let ret = 0xd65f03c0;
        assert!(check(a, b, ret, 116));
        assert!(check(a + 1, b + 1, ret, 116));
        for (aa, bb, cc, off) in [
            (a, b, ret, 117),
            (a, b, ret, 4212),
            (a ^ 32, b, ret, 116),
            (a, b ^ 32, ret, 116),
            (a, b + 1, ret, 116),
            (a, b, 0x94000000, 116),
            (a | 31, b | 31, ret, 116),
            (a ^ 1024, b, ret, 116),
        ] {
            assert!(!check(aa, bb, cc, off));
        }
    }

    #[test]
    fn setter_must_store_every_lane_and_nothing_else() {
        let body = |words: &[u32]| {
            words
                .iter()
                .flat_map(|v| v.to_le_bytes())
                .collect::<Vec<_>>()
        };
        let pair = 0x2d0b0400; // stp s0,s1,[x0,#88]
        let next = 0x2d0c0c02; // stp s2,s3,[x0,#96]
        let ret = 0xd65f03c0;
        let code = body(&[pair, ret]);
        assert!(stores(&code, 88, 8));
        assert!(stores(&body(&[pair, next, ret]), 88, 16));
        for (offset, size) in [
            (84, 8),
            (89, 8),
            (88, 16),
            (88, 12),
            (344, 8),
            (i64::MAX, 8),
        ] {
            assert!(!stores(&code, offset, size));
        }
        for word in [
            pair ^ 32,
            pair ^ 1,
            pair ^ (1 << 10),
            pair ^ (1 << 23),
            0x94000000,
        ] {
            assert!(!stores(&body(&[word, ret]), 88, 8));
        }
        assert!(!stores(&body(&[pair, pair, ret]), 88, 16));
        assert!(!stores(&body(&[pair, 0x94000000, ret]), 88, 8));
    }
}
