//! Describe an ordinary access as a byte range relative to a single
//! object. A range must be contained in a field or partition exactly into
//! complete, disjoint fields. Unknown widths and explicit unions stay raw.
use super::*;

pub(crate) struct Span {
    pub root: Id,
    pub fields: Vec<Field>,
    pub delta: i64,
}

fn coverage(fields: &[Field], start: i64, len: i64) -> Option<(Vec<Field>, i64)> {
    let end = start.checked_add(len)?;
    if len <= 0 || len > 16 {
        return None;
    }
    let mut hit = Vec::new();
    for &f in fields {
        if f.is_static || f.offset >= end {
            continue;
        }
        if f.width <= 0 {
            return None;
        }
        if f.offset.checked_add(f.width)? > start {
            hit.push(f);
            if hit.len() > 16 {
                return None;
            }
        }
    }
    hit.sort_unstable_by_key(|f| f.offset);
    let first = hit.first()?;
    if hit.len() == 1 && first.offset <= start && first.offset + first.width >= end {
        let delta = start - first.offset;
        return Some((hit, delta));
    }
    let mut next = start;
    for f in &hit {
        if f.offset != next {
            return None;
        }
        next = next.checked_add(f.width)?;
    }
    (next == end).then_some((hit, 0))
}
impl Analysis {
    /// An unboxed value receiver omits the 16-byte object header.
    /// A conditional access must cover exactly one field on each arm.
    pub(crate) fn selected_field(
        &self,
        m: &Model<'_>,
        offset: i64,
        bytes: i64,
    ) -> Option<(Field, Option<Field>)> {
        let ty = self.ty(0)?;
        let info = m.info(ty as u32)?;
        let d = m.md.types.get(info.definition? as usize)?;
        if info.by_ref
            || !matches!(info.kind, 0x11 | 0x12)
            || d.flags & 0x10 != 0
            || d.generic_container >= 0
            || !matches!(bytes, 4 | 8)
            || offset % bytes != 0
        {
            return None;
        }
        let start = if d.bitfield & 1 != 0 {
            offset.checked_add(16)?
        } else {
            offset
        };
        if start < 16 {
            return None;
        }
        let (hit, delta) = coverage(fields(m, ty)?, start, bytes)?;
        let [f] = hit.as_slice() else {
            return None;
        };
        if delta == 0 && f.width == bytes {
            return Some((*f, None));
        }
        // Use the same field-offset witness as an ordinary nested load.
        // A managed object owns a sequential, inline, closed value.
        if info.kind != 0x12 || d.bitfield & 1 != 0 {
            return None;
        }
        let inner = m.info(f.ty as u32)?;
        if inner.kind != 0x11 || !crate::layout::complete_value(m, inner, f.width) {
            return None;
        }
        let Access::Nested(0, outer, leaf) =
            super::nested::member(m, 0, ty, offset, bytes, true, false)?
        else {
            return None;
        };
        (outer == f.number).then_some((*f, Some(leaf)))
    }

    pub fn span(&self, m: &Model<'_>, s: &Step, n: usize, bytes: i64) -> Option<Span> {
        let a = self.memory(s, n, bytes)?;
        let ty = self.ty(a.root)?;
        let info = m.info(ty as u32)?;
        let d = m.md.types.get(info.definition? as usize)?;
        if info.by_ref || d.flags & 0x10 != 0 || !matches!(info.kind, 0x11 | 0x12 | 0x15) {
            return None;
        }
        let offset = self.member_offset(m, info, a)?;
        let start = if d.bitfield & 1 != 0 {
            offset.checked_add(16)?
        } else {
            offset
        };
        if start < 16 {
            return None;
        }
        let (fields, delta) = coverage(fields(m, ty)?, start, bytes)?;
        // Indexed loads narrower than one field are not proof of a
        // typed access. Only extend coverage to complete packed fields.
        if a.index.is_some() && fields.len() < 2 {
            return None;
        }
        Some(Span {
            root: a.root,
            fields,
            delta,
        })
    }
}
