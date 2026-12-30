//! A load or store to one complete leaf of an inline value field.
//! Never treat the bits of a value in a register as a pointer to its copy.
use super::*;

pub(super) fn container(fields: &[Field], start: i64, bytes: i64) -> Option<Field> {
    let end = start.checked_add(bytes)?;
    let mut owner = None;
    for &f in fields {
        if f.is_static || f.offset >= end {
            continue;
        }
        if f.width <= 0 {
            return None;
        }
        let limit = f.offset.checked_add(f.width)?;
        if limit > start {
            if owner.is_some() || f.offset > start || limit < end {
                return None;
            }
            owner = Some(f);
        }
    }
    owner
}

pub(super) fn member(
    m: &Model<'_>,
    root: Id,
    ty: i32,
    start: i64,
    bytes: i64,
    load: bool,
) -> Option<Access> {
    let object = m.info(ty as u32)?;
    let class = m.md.types.get(object.definition? as usize)?;
    if start < 16
        || !matches!(bytes, 1 | 2 | 4 | 8)
        || !matches!(object.kind, 0x12 | 0x15)
        || !reference(m, object)
        || class.flags & 0x30 != 0
        || class.bitfield & 1 != 0
    {
        return None;
    }
    let parent = container(fields(m, ty)?, start, bytes)?;
    if bytes >= parent.width || !crate::layout::closed_element(m, object) {
        return None;
    }
    let inner = m.info(parent.ty as u32)?;
    if !matches!(inner.kind, 0x11 | 0x15) || inner.by_ref {
        return None;
    }
    let record = m.md.types.get(inner.definition? as usize)?;
    if record.bitfield & 3 != 1
        || record.flags & 0x18 != 8
        || !crate::layout::closed_element(m, inner)
    {
        return None;
    }
    let offset = start.checked_sub(parent.offset)?.checked_add(16)?;
    let leaf = container(fields(m, parent.ty)?, offset, bytes)?;
    let value = m.info(leaf.ty as u32)?;
    if leaf.offset != offset
        || leaf.width != bytes
        || value.by_ref
        || !(matches!(value.kind, 2..=13)
            || reference(m, value) && crate::layout::closed_element(m, value))
    {
        return None;
    }
    // A readonly outer struct may be copied by C# on mutation. Never
    // synthesize a write through a path that cannot denote mutable storage.
    if !load {
        for index in [parent.number, leaf.number] {
            let declared = m.md.fields.get(index)?.type_index;
            if m.info(declared as u32)?.attributes & 0x20 != 0 {
                return None;
            }
        }
    }
    Some(Access::Nested(root, parent.number, leaf))
}

#[test]
fn one_container_rejects_overlaps_gaps_and_unknown_storage() {
    let field = |offset, width| Field {
        offset,
        width,
        number: 0,
        ty: 0,
        is_static: false,
    };
    let a = field(16, 12);
    assert!(container(&[a], 20, 4).is_some());
    for b in [field(20, 4), field(16, 8), field(16, 0)] {
        assert!(container(&[a, b], 20, 4).is_none());
    }
    assert!(container(&[a, field(28, 4)], 24, 8).is_none());
    assert!(container(&[a], 28, 4).is_none());
    assert!(container(&[a], i64::MAX, 4).is_none());
}
