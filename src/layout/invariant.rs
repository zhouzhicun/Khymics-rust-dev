use super::*;

// Reject an unrelated variable even if its ordinal is in range.
fn possible_reference<'a>(
    m: &'a Model<'_>,
    d: &TypeDef,
    t: TypeInfo,
) -> Option<&'a crate::metadata::GenericParameter> {
    if t.kind != 0x13 || t.by_ref {
        return None;
    }
    variable(m, d.generic_container, t)
}

fn variable<'a>(
    m: &'a Model<'_>,
    container: i32,
    t: TypeInfo,
) -> Option<&'a crate::metadata::GenericParameter> {
    let owner = u32::try_from(container).ok()?;
    let c = m.md.generic_containers.get(owner as usize)?;
    let index = u32::try_from(t.data).ok()?;
    let p = m.md.generic_parameters.get(index as usize)?;
    if c.is_method != (t.kind == 0x1e)
        || p.owner != owner
        || u32::from(p.number) >= c.parameter_count
        || c.parameter_start.checked_add(u32::from(p.number))? != index
        || p.flags & 8 != 0
    {
        return None;
    }
    Some(p)
}

/// An open type variable can only be counted as one pointer when every
/// permitted instantiation must be a reference. An interface constraint
/// alone still admits unboxed value types.
fn variable_is_reference(m: &Model<'_>, d: &TypeDef, t: TypeInfo) -> Option<bool> {
    reference_constraint(m, possible_reference(m, d, t)?)
}

pub(crate) fn method_reference(m: &Model<'_>, container: i32, t: TypeInfo) -> Option<bool> {
    if t.kind != 0x1e || t.by_ref {
        return None;
    }
    reference_constraint(m, variable(m, container, t)?)
}

fn reference_constraint(m: &Model<'_>, p: &crate::metadata::GenericParameter) -> Option<bool> {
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

/// These fields describe only the incoming receiver of the selected
/// shared body. Keep the declared type variable rather than substituting
/// Object or publishing this layout in the open type's global cache.
pub(crate) fn shared_fields(m: &Model<'_>, method: usize, entry: u64) -> Option<Vec<Field>> {
    let arity = *m.reference_owners.get(method)?;
    if !(1..=32).contains(&arity) || m.addresses.get(method)? != &Some(entry) {
        return None;
    }
    let sig = m.md.methods.get(method)?;
    let d = m.md.types.get(sig.declaring_type as usize)?;
    let c = m.md.generic_containers.get(d.generic_container as usize)?;
    let info = m.info(d.byval_type as u32)?;
    if sig.flags & 16 != 0
        || sig.generic_container != -1
        || info.kind != 0x12
        || info.by_ref
        || info.definition != Some(sig.declaring_type)
        || c.parameter_count != u32::from(arity)
    {
        return None;
    }
    let mut fields = Vec::new();
    extent(m, sig.declaring_type, 0, &mut fields)?;
    Some(fields)
}

// All generic arguments of this class are known references. Validate
// that property again at each generic base. Its last field's actual
// end, without tail padding, is where the derived layout begins.
fn extent(m: &Model<'_>, class: u32, depth: u8, out: &mut Vec<Field>) -> Option<i64> {
    let d = m.md.types.get(class as usize)?;
    let c = m.md.generic_containers.get(d.generic_container as usize)?;
    if depth >= 8
        || d.flags & 0x30 != 0
        || d.bitfield & 1 != 0
        || c.owner != class
        || c.is_method
        || !(1..=32).contains(&c.parameter_count)
        || d.field_count > 256
    {
        return None;
    }
    let parent = m.info(d.parent_type as u32)?;
    if parent.by_ref {
        return None;
    }
    let mut end = match parent.kind {
        0x1c => HEADER,
        0x15 => {
            let base = parent.definition?;
            let parent_def = m.md.types.get(base as usize)?;
            let count =
                m.md.generic_containers
                    .get(parent_def.generic_container as usize)?
                    .parameter_count;
            if !(1..=32).contains(&count) {
                return None;
            }
            for addr in m.native.class_arguments(parent, count)? {
                let arg = m.native.type_at(addr)?;
                if arg.kind == 0x13 && !arg.by_ref {
                    possible_reference(m, d, arg)?;
                } else if !reference(m, arg) || !closed_element(m, arg) {
                    return None;
                }
            }
            extent(m, base, depth + 1, out)?
        }
        _ => return None,
    };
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
        let storage = if info.kind == 0x13 {
            // Owner and ordinal must be valid. An absent reference
            // constraint is fine only under the MethodSpec proof above.
            possible_reference(m, d, info)?;
            Storage { bytes: 8, align: 8 }
        } else {
            scalar(m, info)?
        };
        let offset = align_up(end, storage.align.min(pack))?;
        let stored = m.native.field_offset(class, i)?;
        if stored != 0 && i64::from(stored) != offset {
            return None;
        }
        end = offset.checked_add(storage.bytes)?;
        if depth == 0 && stored == 0 && expressible(m, d, info).is_some() {
            out.push(Field {
                number,
                ty,
                offset,
                width: storage.bytes,
                is_static: false,
            });
        }
    }
    Some(end)
}

// A reference field such as T[] or Container<T> has a stable storage
// width. Its open argument must still belong to the current class.
fn expressible(m: &Model<'_>, d: &TypeDef, t: TypeInfo) -> Option<()> {
    if t.kind == 0x13 || closed_element(m, t) {
        return Some(());
    }
    if !reference(m, t) || !matches!(t.kind, 0x15 | 0x1d) {
        return None;
    }
    let args = expression(m, t)?;
    if args.is_empty() || args.len() > 32 {
        return None;
    }
    for arg in args {
        let info = m.info(arg as u32)?;
        if info.kind == 0x13 {
            possible_reference(m, d, info)?;
        } else if info.by_ref || !closed_element(m, info) {
            return None;
        }
    }
    Some(())
}

/// For a shared reference body the generic environment, not the open
/// definition, proves the size of the two fields. Do not cache this as a
/// layout of the type index: a different specialization may pass it indirectly.
pub(crate) fn shared_reference_pair(
    m: &Model<'_>,
    method: usize,
    entry: u64,
) -> Option<[(i32, String); 2]> {
    let count = *m.reference_owners.get(method)?;
    if !(1..=32).contains(&count) || m.addresses.get(method)? != &Some(entry) {
        return None;
    }
    let f = m.md.methods.get(method)?;
    let [p] = f.parameters.as_slice() else {
        return None;
    };
    let owner = m.md.types.get(f.declaring_type as usize)?;
    let context =
        m.md.generic_containers
            .get(owner.generic_container as usize)?;
    if f.flags & 16 != 0
        || f.generic_container != -1
        || context.is_method
        || context.owner != f.declaring_type
        || context.parameter_count != u32::from(count)
        || owner.bitfield & 1 != 0
        || owner.flags & 0x20 != 0
    {
        return None;
    }
    let t = m.info(p.type_index as u32)?;
    let id = t.definition?;
    let d = m.md.types.get(id as usize)?;
    if t.kind != 0x15
        || t.by_ref
        || d.bitfield & 3 != 1
        || d.flags & 0x18 != 8
        || d.field_count != 2
        || d.bitfield & 0xc00 != 0xc00
        || pack(d)? != 8
    {
        return None;
    }
    let bcl = d.namespace == "System.Collections.Generic"
        && d.name == "KeyValuePair`2"
        && matches!(
            m.md.images
                .get(*m.image_of_type.get(id as usize)?)?
                .name
                .as_str(),
            "mscorlib.dll" | "System.Private.CoreLib.dll"
        );
    let args: [i32; 2] = arguments(m, t, d)?.try_into().ok()?;
    let word = |i: usize| {
        let f = m.md.fields.get((d.field_start as usize).checked_add(i)?)?;
        let raw = m.info(f.type_index as u32)?;
        // Field VAR[i] is substituted in the record's environment. The
        // resulting VAR must belong to this method's declaring class.
        let ordinal = usize::from(possible_reference(m, d, raw)?.number);
        let arg = *args.get(ordinal)?;
        possible_reference(m, owner, m.info(arg as u32)?)?;
        let name = if bcl {
            if raw.attributes & 0x77 != 0x21 || ordinal != i || f.name != ["key", "value"][i] {
                return None;
            }
            ["Key", "Value"][i].to_owned()
        } else {
            if raw.attributes & 0x57 != 6
                || f.name.is_empty()
                || crate::model::ident(&f.name) != f.name
            {
                return None;
            }
            f.name.to_string()
        };
        Some((arg, name))
    };
    let pair = [word(0)?, word(1)?];
    (pair[0].1 != pair[1].1).then_some(pair)
}
