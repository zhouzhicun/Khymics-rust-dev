//! An array element is an unboxed value. Keep its index, storage stride
//! and leaf offset separate, including for two-register instructions.
use super::*;

pub(crate) enum ScalarPath {
    StringLength(Id),
    Array {
        base: Id,
        ty: i32,
        field: Field,
        property: Option<String>,
        shape: Option<Id>,
        index: Option<(Id, Option<bool>)>,
        delta: i64,
    },
}

fn string_length(m: &Model<'_>, info: TypeInfo) -> Option<()> {
    // A primitive string has its definition in the data union, not the
    // class/value-type slot. Verify both the core assembly and the getter.
    let owner = u32::try_from(info.data).ok()?;
    let d = m.md.types.get(owner as usize)?;
    if d.namespace != "System"
        || d.name != "String"
        || d.generic_container != -1
        || d.flags & 0x130 != 0x100
        || !matches!(
            m.md.images
                .get(*m.image_of_type.get(owner as usize)?)?
                .name
                .as_str(),
            "mscorlib.dll" | "System.Private.CoreLib.dll"
        )
    {
        return None;
    }
    let declared = m.info(d.byval_type as u32)?;
    if declared.kind != 14 || declared.by_ref || declared.data != info.data {
        return None;
    }
    let props = m
        .md
        .properties
        .get(d.property_start as usize..d.property_start.checked_add(d.property_count)? as usize)?;
    let mut matches = props.iter().filter(|p| p.name == "Length");
    let getter = u32::try_from(matches.next()?.get).ok()?;
    if matches.next().is_some() || getter >= d.method_count {
        return None;
    }
    let id = d.method_start.checked_add(getter)? as usize;
    let method = m.md.methods.get(id)?;
    let result = m.info(method.return_type as u32)?;
    if method.declaring_type != owner
        || method.name != "get_Length"
        || method.flags & 0x457 != 6
        || !method.parameters.is_empty()
        || result.kind != 8
        || result.by_ref
    {
        return None;
    }
    let (_, body) = m.body(id, 32).ok()?;
    // LDR W0,[X0,#16]; RET. No other operations, calls or state changes.
    body.starts_with(&0xd65f03c0_b9401000u64.to_le_bytes())
        .then_some(())
}

impl Analysis {
    pub(crate) fn scalar_path(
        &self,
        m: &Model<'_>,
        s: &Step,
        n: usize,
        bytes: i64,
        product: Option<(Id, Id, bool, i64)>,
    ) -> Option<ScalarPath> {
        if !matches!(bytes, 4 | 8) {
            return None;
        }
        let a = self.memory(s, n, bytes)?;
        let base = product.map_or(a.root, |p| p.0);
        let t = m.info(self.ty(base)? as u32)?;
        let op = s.ins.operands.get(n)?;
        if t.by_ref {
            return None;
        }
        if product.is_none()
            && t.kind == 14
            && bytes == 4
            && a.offset == 16
            && a.index.is_none()
            && s.ins.op == Op::Load
            && op.starts_with(['w', 'x'])
        {
            string_length(m, t)?;
            return Some(ScalarPath::StringLength(a.root));
        }
        let integer_bits = s.ins.op == Op::Store
            && (bytes == 4 && op.starts_with('w') || bytes == 8 && op.starts_with('x'));
        let address = match t.kind {
            0x1d => t.data,
            0x14 if product.is_none() && a.index.is_none() => {
                self.dimensions.column(s.ins.pc, base, 0)?.1
            }
            _ => return None,
        };
        if a.offset < 32
            || !(integer_bits
                || bytes == 4 && op.starts_with('s')
                || bytes == 8 && op.starts_with('d'))
        {
            return None;
        }
        let elem = m.native.type_at(address)?;
        if elem.by_ref
            || !matches!(elem.kind, 0x11 | 0x15)
            || !crate::layout::closed_element(m, elem)
        {
            return None;
        }
        let owner = elem.definition?;
        let record = m.md.types.get(owner as usize)?;
        if record.flags & 0x3f != 9 || record.bitfield & 3 != 1 || record.field_count > 1024 {
            return None;
        }
        let ty = if elem.kind == 0x11 {
            record.byval_type
        } else {
            let id = *m
                .type_ids
                .get_or_init(|| m.native.type_indices())
                .get(&t.data)?;
            // Keep explicit casts unambiguous for generic argument types.
            for arg in crate::layout::expression(m, elem)? {
                if !matches!(m.info(arg as u32)?.kind, 2..=14 | 0x1c) {
                    return None;
                }
            }
            id
        };
        let actual = m.info(ty as u32)?;
        if actual.by_ref || actual.kind != elem.kind || actual.data != elem.data {
            return None;
        }
        let stride = width(m, elem)?;
        let index = if let Some((_, idx, signed, scale)) = product {
            if a.index.is_some() || scale != stride {
                return None;
            }
            Some((idx, Some(signed)))
        } else {
            a.index.map(|(id, _, ext)| (id, ext))
        };
        if stride < bytes
            || a.index
                .is_some_and(|(_, scale, _)| 1i64.checked_shl(scale.into()) != Some(stride))
        {
            return None;
        }
        let payload = a.offset.checked_sub(32)?;
        let offset = payload % stride;
        if integer_bits
            && (offset % bytes != 0
                || stride % bytes != 0
                || !crate::layout::complete_value(m, elem, stride))
        {
            return None;
        }
        if offset.checked_add(bytes)? > stride {
            return None;
        }
        let available = fields(m, ty)?;
        let mut count = 0;
        for i in 0..record.field_count {
            let f =
                m.md.fields
                    .get(record.field_start.checked_add(i)? as usize)?;
            if m.info(f.type_index as u32)?.attributes & 0x50 == 0 {
                count += 1
            }
        }
        if count != available.iter().filter(|f| !f.is_static).count() {
            return None;
        }
        let field = super::nested::container(available, 16 + offset, bytes)?;
        let declared = m.md.fields.get(field.number)?;
        let attr = m.info(declared.type_index as u32)?.attributes;
        let leaf = m.info(field.ty as u32)?;
        if field.offset != 16 + offset
            || field.width != bytes
            || s.ins.op == Op::Store && attr & 0x20 != 0
            || leaf.by_ref
            || !matches!((leaf.kind, bytes), (12, 4) | (13, 8))
        {
            return None;
        }
        let property = if attr & 7 == 6
            && !declared.name.is_empty()
            && crate::model::ident(&declared.name) == declared.name
        {
            None
        } else {
            Some(crate::semantic::accessors::lane(
                m,
                ty,
                field.offset,
                bytes,
                s.ins.op == Op::Store,
            )?)
        };
        let shape = if t.kind == 0x14 {
            Some(self.dimensions.column(s.ins.pc, base, payload / stride)?.0)
        } else {
            None
        };
        Some(ScalarPath::Array {
            shape,
            property,
            base,
            ty,
            field,
            index,
            delta: payload / stride,
        })
    }
}

/// Recover one reference or 32-bit integer in an unboxed vector element.
/// Only loads are eligible. A write may require an explicit GC barrier
/// and must never target a boxed copy of the record.
pub(super) fn record_slot(
    m: &Model<'_>,
    address: u64,
    elem: TypeInfo,
    a: Origin,
    stride: i64,
    bytes: i64,
) -> Option<Access> {
    if elem.by_ref
        || !matches!(bytes, 4 | 8)
        || stride <= bytes
        || !crate::layout::closed_element(m, elem)
        || stride % bytes != 0
        || a.index
            .is_some_and(|(_, shift, _)| 1i64.checked_shl(shift.into()) != Some(stride))
    {
        return None;
    }
    let record = m.md.types.get(elem.definition? as usize)?;
    if record.bitfield & 3 != 1
        || record.field_count > 1024
        || !(record.flags & 7 == 1 || bytes == 4 && record.flags & 7 == 2)
    {
        return None;
    }
    let ty = if elem.kind == 0x11 {
        record.byval_type
    } else {
        *m.type_ids
            .get_or_init(|| m.native.type_indices())
            .get(&address)?
    };
    let actual = m.info(ty as u32)?;
    if actual.by_ref || actual.kind != elem.kind || actual.data != elem.data {
        return None;
    }
    match record.flags & 0x18 {
        0 if bytes == 8 => crate::layout::reference_record(m, ty, stride)?,
        8 if crate::layout::complete_value(m, elem, stride) => (),
        _ => return None,
    }
    let payload = a.offset.checked_sub(32)?;
    let start = 16 + payload % stride;
    let field = super::nested::container(fields(m, ty)?, start, bytes)?;
    let declared = m.md.fields.get(field.number)?;
    let leaf = m.info(field.ty as u32)?;
    if field.offset != start
        || field.width != bytes
        || leaf.by_ref
        || !match bytes {
            4 => matches!(leaf.kind, 8 | 9),
            8 => reference(m, leaf),
            _ => false,
        }
        || !crate::layout::closed_element(m, leaf)
        || m.info(declared.type_index as u32)?.attributes & 0x57 != 6
        || crate::model::ident(&declared.name) != declared.name
    {
        return None;
    }
    let members = m.md.fields.get(
        record.field_start as usize..record.field_start.checked_add(record.field_count)? as usize,
    )?;
    if members
        .iter()
        .filter(|f| crate::model::ident(&f.name) == declared.name)
        .count()
        != 1
    {
        return None;
    }
    Some(Access::Index {
        base: a.root,
        subscript: a.index.map(|v| v.0),
        extend: a.index.and_then(|v| v.2),
        delta: payload / stride,
        element: Some(field.ty),
        member: Some(field.number),
    })
}
