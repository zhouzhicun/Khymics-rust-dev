//! AArch64 IL2CPP object layouts. Registration offsets on values include
//! the object header; their storage size and alignment as members do not.
//! Generic definitions frequently have only zero placeholders in both tables.
use crate::{
    infer::{Field, reference},
    metadata::TypeDef,
    model::Model,
    native::TypeInfo,
};

const HEADER: i64 = 16;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Storage {
    bytes: i64,
    align: i64,
}

fn scalar(m: &Model<'_>, t: TypeInfo) -> Option<Storage> {
    let bytes = if reference(m, t) || t.by_ref {
        8
    } else {
        match t.kind {
            2 | 4 | 5 => 1,
            3 | 6 | 7 => 2,
            8 | 9 | 12 => 4,
            10 | 11 | 13 | 0xf | 0x10 | 0x18 | 0x19 | 0x1b => 8,
            _ => return None,
        }
    };
    Some(Storage {
        bytes,
        align: bytes,
    })
}

fn registered_size(m: &Model<'_>, id: u32) -> Option<i64> {
    let boxed = i64::from(m.boxed_size(id)?);
    // An uninflated size slot can be -1 or a header with no payload.
    (boxed > HEADER && boxed <= i64::from(i32::MAX)).then_some(boxed - HEADER)
}

pub(crate) fn width(m: &Model<'_>, t: TypeInfo) -> Option<i64> {
    if let Some(s) = scalar(m, t) {
        return Some(s.bytes);
    }
    let id = t.definition?;
    let d = m.md.types.get(id as usize)?;
    if t.kind == 0x11
        && d.generic_container < 0
        && d.bitfield & 3 == 1
        && let Some(bytes) = registered_size(m, id)
    {
        return Some(bytes);
    }
    Walker::new(m).measure(t, None).map(|s| s.bytes)
}

/// Only declared fields. Callers walk parents separately. No recursive
/// measurement ever calls fields(), including for malformed self references.
pub(crate) fn fields<'a>(m: &'a Model<'_>, ty: i32) -> Option<&'a [Field]> {
    let t = m.info(ty as u32)?;
    let id = t.definition?;
    let d = m.md.types.get(id as usize)?;
    // A generic reference still has ordinary registered members and parents.
    // Empty lists must let the caller continue to its base (e.g. delegates).
    if d.bitfield & 1 != 0 && (d.generic_container >= 0 || t.kind == 0x15) {
        // Never reuse a definition's field types/offsets for another instantiation.
        return m
            .instantiated_fields
            .get(ty as usize)?
            .get_or_init(|| {
                let mut result = Vec::new();
                Walker::new(m).measure(t, Some(&mut result))?;
                Some(result.into_boxed_slice())
            })
            .as_deref();
    }
    Some(m.fields.get(id as usize)?.get_or_init(|| {
        (0..d.field_count)
            .filter_map(|i| {
                let number = d.field_start.checked_add(i)? as usize;
                let ty = m.md.fields.get(number)?.type_index;
                let info = m.info(ty as u32)?;
                if info.attributes & 0x40 != 0 {
                    return None;
                }
                let offset = i64::from(m.native.field_offset(id, i)?);
                let is_static = info.attributes & 0x10 != 0;
                if offset < 0 || (!is_static && offset < HEADER) {
                    return None;
                }
                Some(Field {
                    number,
                    ty,
                    offset,
                    is_static,
                    width: width(m, info).unwrap_or(0),
                })
            })
            .collect()
    }))
}

fn align_up(value: i64, alignment: i64) -> Option<i64> {
    Some(value.checked_add(alignment - 1)? & -alignment)
}

fn pack(d: &TypeDef) -> Option<i64> {
    match (d.bitfield >> 6) & 15 {
        0 => Some(8),
        n @ 1..=8 => Some(1 << (n - 1)),
        _ => None,
    }
}

fn arguments(m: &Model<'_>, t: TypeInfo, d: &TypeDef) -> Option<Vec<i32>> {
    if t.kind != 0x15 {
        // Open definitions may have an invariant layout, e.g. T* followed by int.
        return Some(Vec::new());
    }
    let c = m.md.generic_containers.get(d.generic_container as usize)?;
    if c.is_method || Some(c.owner) != t.definition {
        return None;
    }
    let addresses = m.native.class_arguments(t, c.parameter_count)?;
    let ids = m.type_ids.get_or_init(|| m.native.type_indices());
    addresses
        .into_iter()
        .map(|p| ids.get(&p).copied())
        .collect()
}

// Lookup keys use runtime identities, not rendered names. The table is needed
// only when a field itself has a type expression such as Inner<T> or T[].
pub(crate) type Constructed = std::collections::HashMap<(Option<u32>, Vec<i32>), i32>;
pub(crate) type FieldCache = std::sync::OnceLock<Option<Box<[Field]>>>;

fn expression(m: &Model<'_>, t: TypeInfo) -> Option<Vec<i32>> {
    match t.kind {
        0x15 => arguments(m, t, m.md.types.get(t.definition? as usize)?),
        0x1d => Some(vec![
            *m.type_ids
                .get_or_init(|| m.native.type_indices())
                .get(&t.data)?,
        ]),
        _ => None,
    }
}

/// Only a fully closed element can be named at a specialized call site.
/// Share a budget across siblings so malformed generic graphs stay bounded.
pub(crate) fn closed_element(m: &Model<'_>, t: TypeInfo) -> bool {
    fn check(m: &Model<'_>, t: TypeInfo, depth: u8, budget: &mut usize) -> Option<()> {
        *budget = budget.checked_sub(1)?;
        if depth > 12 || (depth > 0 && t.by_ref) {
            return None;
        }
        match t.kind {
            2..=14 | 0x18 | 0x19 | 0x1c => Some(()),
            0x11 | 0x12 => {
                (m.md.types.get(t.definition? as usize)?.generic_container == -1).then_some(())
            }
            0x15 if depth < 5 => {
                let parts = expression(m, t)?;
                if parts.is_empty() || parts.len() > 32 {
                    return None;
                }
                for index in parts {
                    check(m, m.info(index as u32)?, depth + 1, budget)?;
                }
                Some(())
            }
            0x14 | 0x1d => {
                let ptr = if t.kind == 0x14 {
                    m.native.pointer(t.data)?
                } else {
                    t.data
                };
                let index = *m
                    .type_ids
                    .get_or_init(|| m.native.type_indices())
                    .get(&ptr)?;
                check(m, m.info(index as u32)?, depth + 1, budget)
            }
            _ => None,
        }
    }
    check(m, t, 0, &mut 128).is_some()
}

fn constructed(m: &Model<'_>) -> Constructed {
    let mut result = Constructed::new();
    for i in 0..m.native.type_count().min(i32::MAX as u32) {
        if let Some(t) = m.info(i)
            && !t.by_ref
            && let Some(parts) = expression(m, t)
        {
            result.entry((t.definition, parts)).or_insert(i as i32);
        }
    }
    result
}

/// A ref to a value type points at its unboxed storage even when the
/// by-value ABI would use one register or the floating-point bank. The
/// by-value identity is only for field lookup, never for argument placement.
pub(crate) fn referenced_struct(m: &Model<'_>, t: TypeInfo) -> Option<i32> {
    if !t.by_ref || !matches!(t.kind, 0x11 | 0x15) {
        return None;
    }
    let d = m.md.types.get(t.definition? as usize)?;
    if d.bitfield & 3 != 1 || d.flags & 0x10 != 0 {
        return None;
    }
    let byval = match t.kind {
        0x11 if d.generic_container == -1 => d.byval_type,
        0x15 => *m
            .constructed_types
            .get_or_init(|| constructed(m))
            .get(&(t.definition, expression(m, t)?))?,
        _ => return None,
    };
    let target = m.info(byval as u32)?;
    (!target.by_ref && target.kind == t.kind && target.definition == t.definition).then_some(byval)
}

struct Walker<'m, 'a> {
    m: &'m Model<'a>,
    path: Vec<(u8, u64)>,
    remaining: u32,
}

impl<'m, 'a> Walker<'m, 'a> {
    fn new(m: &'m Model<'a>) -> Self {
        Self {
            m,
            path: Vec::new(),
            remaining: 4096,
        }
    }

    fn substitute(&mut self, d: &TypeDef, args: &[i32], ty: i32, depth: u8) -> Option<i32> {
        let m = self.m;
        let t = m.info(ty as u32)?;
        match t.kind {
            0x13 if !t.by_ref => {
                let owner = u32::try_from(d.generic_container).ok()?;
                let c = m.md.generic_containers.get(owner as usize)?;
                let index = u32::try_from(t.data).ok()?;
                let p = m.md.generic_parameters.get(index as usize)?;
                if p.owner != owner || c.parameter_start.checked_add(p.number.into())? != index {
                    return None;
                }
                let actual = *args.get(p.number as usize)?;
                let info = m.info(actual as u32)?;
                (!info.by_ref && !matches!(info.kind, 0x13 | 0x1e)).then_some(actual)
            }
            0x13 | 0x1e => None,
            0x15 | 0x1d if !args.is_empty() => {
                if depth >= 16 || t.by_ref {
                    return None;
                }
                let mut parts = expression(m, t)?;
                self.remaining = self.remaining.checked_sub(parts.len() as u32)?;
                let mut changed = false;
                for p in &mut parts {
                    let closed = self.substitute(d, args, *p, depth + 1)?;
                    changed |= *p != closed;
                    *p = closed;
                }
                if !changed {
                    return Some(ty);
                }
                m.constructed_types
                    .get_or_init(|| constructed(m))
                    .get(&(t.definition, parts))
                    .copied()
            }
            _ => Some(ty),
        }
    }

    fn measure(&mut self, t: TypeInfo, out: Option<&mut Vec<Field>>) -> Option<Storage> {
        if !matches!(t.kind, 0x11 | 0x15) || t.by_ref {
            return None;
        }
        let key = (t.kind, t.data);
        if self.path.len() == 16 || self.path.contains(&key) {
            return None;
        }
        self.path.push(key);
        let result = self.record(t, out);
        self.path.pop();
        result
    }

    fn record(&mut self, t: TypeInfo, mut out: Option<&mut Vec<Field>>) -> Option<Storage> {
        let m = self.m;
        let id = t.definition?;
        let d = m.md.types.get(id as usize)?;
        // Explicit offsets or unknown base-class layouts cannot be inferred
        // from declaration order. Known non-generic offsets are handled above.
        if d.flags & 0x10 != 0 || d.bitfield & 1 == 0 {
            return None;
        }
        self.remaining = self.remaining.checked_sub(d.field_count)?;
        let args = arguments(m, t, d)?;
        let pack = pack(d)?;
        let mut end = HEADER;
        let mut align = 1;
        let mut count = 0;
        for i in 0..d.field_count {
            let number = d.field_start.checked_add(i)? as usize;
            let index = m.md.fields.get(number)?.type_index;
            let raw = m.info(index as u32)?;
            if raw.attributes & 0x50 != 0 {
                continue; // literal and static fields never consume instance space
            }
            // A stripped nested type can lack a registered closed TypeIndex
            // yet have invariant storage (e.g. T[] or a wrapper around T*).
            // Its size can still be proved, but do not publish the open field.
            let ty = match self.substitute(d, &args, index, 0) {
                Some(ty) => ty,
                None if out.is_none() && matches!(raw.kind, 0x15 | 0x1d) => index,
                None => return None,
            };
            let info = m.info(ty as u32)?;
            if d.bitfield & 2 != 0 && (info.by_ref || !matches!(info.kind, 4..=11)) {
                return None;
            }
            let s = scalar(m, info).or_else(|| self.measure(info, None))?;
            let alignment = s.align.min(pack);
            let offset = align_up(end, alignment)?;
            if let Some(registered) = m.native.field_offset(id, i)
                && registered != 0
                && i64::from(registered) != offset
            {
                return None;
            }
            end = offset.checked_add(s.bytes)?;
            align = align.max(alignment);
            count += 1;
            if let Some(fields) = &mut out {
                fields.push(Field {
                    number,
                    ty,
                    offset,
                    width: s.bytes,
                    is_static: false,
                });
            }
        }
        if d.bitfield & 2 != 0 && count != 1 {
            return None;
        }
        let bytes = align_up((end - HEADER).max(1), align)?;
        if bytes > i64::from(i32::MAX)
            || (d.generic_container < 0 && registered_size(m, id).is_some_and(|n| n != bytes))
        {
            return None;
        }
        Some(Storage { bytes, align })
    }
}

#[cfg(test)]
mod tests;
