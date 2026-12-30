use super::*;

/// An open type variable can only be counted as one pointer when every
/// permitted instantiation must be a reference. An interface constraint
/// alone still admits unboxed value types.
fn variable_is_reference(m: &Model<'_>, d: &TypeDef, t: TypeInfo) -> Option<bool> {
    let owner = u32::try_from(d.generic_container).ok()?;
    let c = m.md.generic_containers.get(owner as usize)?;
    let index = u32::try_from(t.data).ok()?;
    let p = m.md.generic_parameters.get(index as usize)?;
    if p.owner != owner
        || u32::from(p.number) >= c.parameter_count
        || c.parameter_start.checked_add(u32::from(p.number))? != index
        || p.flags & 8 != 0
    {
        return None;
    }
    if p.flags & 4 != 0 {
        return Some(true);
    }
    for i in 0..p.constraint_count {
        let bound = *m
            .md
            .generic_constraints
            .get(p.constraint_start.checked_add(i)? as usize)?;
        let t = m.info(bound as u32)?;
        if !matches!(t.kind, 0x12 | 0x15) || t.by_ref {
            continue;
        }
        let target = m.md.types.get(t.definition? as usize)?;
        if target.flags & 0x20 == 0
            && target.bitfield & 1 == 0
            && !(target.namespace == "System"
                && matches!(target.name.as_str(), "Object" | "Enum" | "ValueType"))
        {
            return Some(true);
        }
    }
    Some(false)
}

/// Some generic classes have all-zero registration offsets. Reconstruct
/// only invariant scalar members in the prefix preceding an unknown field.
/// A nontrivial base, explicit offset, or ambiguous prefix stops the proof.
pub(crate) fn generic_reference_field(m: &Model<'_>, ty: i32, target: i64) -> Option<Field> {
    let t = m.info(ty as u32)?;
    let class = t.definition?;
    let d = m.md.types.get(class as usize)?;
    if t.kind != 0x12
        || t.by_ref
        || d.flags & 0x30 != 0
        || d.bitfield & 1 != 0
        || d.generic_container < 0
        || target < HEADER
    {
        return None;
    }
    let c = m.md.generic_containers.get(d.generic_container as usize)?;
    let parent = m.info(d.parent_type as u32)?;
    if c.is_method || c.owner != class || parent.kind != 0x1c || parent.by_ref {
        return None;
    }
    if d.field_count > 4096 || fields(m, ty)?.iter().any(|f| !f.is_static) {
        return None;
    }
    let mut end = HEADER;
    let pack = pack(d)?;
    for i in 0..d.field_count {
        let number = d.field_start.checked_add(i)? as usize;
        let ty = m.md.fields.get(number)?.type_index;
        let info = m.info(ty as u32)?;
        if info.attributes & 0x50 != 0 {
            continue;
        }
        if info.by_ref {
            return None;
        }
        let storage = if info.kind == 0x13 && variable_is_reference(m, d, info)? {
            Storage { bytes: 8, align: 8 }
        } else {
            scalar(m, info)?
        };
        let offset = align_up(end, storage.align.min(pack))?;
        let actual = m.native.field_offset(class, i)?;
        if actual != 0 && i64::from(actual) != offset {
            return None;
        }
        end = offset.checked_add(storage.bytes)?;
        if target < end {
            return (offset == target && actual == 0 && closed_element(m, info)).then_some(Field {
                number,
                ty,
                offset,
                width: storage.bytes,
                is_static: false,
            });
        }
    }
    None
}
