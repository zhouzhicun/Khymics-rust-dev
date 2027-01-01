//! Identify the public member that is equivalent to a scalar projection.
//! Require a property row, its ABI and the complete accessor bodies.
use crate::metadata::{MethodDef, PropertyDef, TypeDef};
use crate::model::{Model, ident};

pub(crate) fn properties<'a>(model: &'a Model<'_>, d: &TypeDef) -> Option<&'a [PropertyDef]> {
    let start = d.property_start as usize;
    model
        .md
        .properties
        .get(start..start + d.property_count as usize)
}

pub(crate) fn property(
    method: &MethodDef<'_>,
    index: usize,
    props: &[PropertyDef],
) -> Option<(bool, String)> {
    if method.flags & 0x817 != 0x806 || method.generic_container != -1 {
        return None;
    }
    property_row(method, index, props)
}

pub(crate) fn property_row(
    method: &MethodDef<'_>,
    index: usize,
    props: &[PropertyDef],
) -> Option<(bool, String)> {
    let (set, name) = if let Some(name) = method.name.strip_prefix("get_") {
        (false, name)
    } else {
        (true, method.name.strip_prefix("set_")?)
    };
    let index = i32::try_from(index).ok()?;
    if name.is_empty()
        || !props
            .iter()
            .any(|p| p.name == name && (if set { p.set } else { p.get }) == index)
    {
        return None;
    }
    Some((set, ident(name)))
}

pub(crate) fn property_lanes(m: &Model<'_>, ty: i32, write: bool) -> Option<Vec<String>> {
    let (bits, count) = m.hfa(ty)?;
    let t = m.info(ty as u32)?;
    let owner = t.definition?;
    let d = m.md.types.get(owner as usize)?;
    let bytes = bits / 8;
    if t.kind != 0x11
        || d.flags & 0x1f != 9
        || d.generic_container != -1
        || d.property_count < u32::from(count)
        || d.property_count > 128
        || d.field_count > 128
        || m.boxed_size(owner)? != 16 + u32::from(bytes * count)
    {
        return None;
    }
    // Neither a getter nor a setter should trigger strict type
    // initialization. An initializer must additionally bypass user code.
    let methods =
        m.md.methods
            .get(d.method_start as usize..d.method_start.checked_add(d.method_count)? as usize)?;
    if methods.iter().any(|f| match f.name.as_ref() {
        ".ctor" => write && f.parameters.is_empty(),
        ".cctor" => d.flags & 0x0010_0000 == 0 || f.flags & 16 == 0 || !f.parameters.is_empty(),
        _ => false,
    }) {
        return None;
    }
    let kind = if bits == 32 { 12 } else { 13 };
    let mut n = 0u8;
    for i in 0..d.field_count {
        let f = m.md.fields.get(d.field_start.checked_add(i)? as usize)?;
        let ft = m.info(f.type_index as u32)?;
        if ft.attributes & 0x50 != 0 {
            continue;
        }
        if ft.by_ref
            || ft.kind != kind
            || write && ft.attributes & 0x20 != 0
            || n >= count
            || m.native.field_offset(owner, i)? != 16 + i32::from(bytes * n)
        {
            return None;
        }
        n += 1;
    }
    if n != count {
        return None;
    }
    let props = properties(m, d)?;
    let mut lanes = vec![None; usize::from(count)];
    for p in props {
        let Ok(g) = u32::try_from(p.get) else {
            continue;
        };
        if g >= d.method_count {
            continue;
        }
        let id = d.method_start.checked_add(g)? as usize;
        let f = m.md.methods.get(id)?;
        if f.declaring_type != owner
            || f.flags & 0x440 != 0
            || f.impl_flags & 0x20 != 0
            || !f.parameters.is_empty()
        {
            continue;
        }
        let Some((false, name)) = property(f, g as usize, props) else {
            continue;
        };
        if name != p.name || props.iter().filter(|q| q.name == p.name).count() != 1 {
            continue;
        }
        let ret = m.info(f.return_type as u32)?;
        if ret.by_ref || ret.kind != kind {
            continue;
        }
        let Some(pc) = m.addresses.get(id).copied().flatten() else {
            continue;
        };
        let Some(code) = m.native.bytes_at(pc, 8) else {
            continue;
        };
        let load = u32::from_le_bytes(code.get(..4)?.try_into().ok()?);
        let expected = if bits == 32 { 0xbd40_0000 } else { 0xfd40_0000 };
        if load & !0x003f_fc00 != expected || code[4..] != 0xd65f_03c0u32.to_le_bytes() {
            continue;
        }
        if write {
            let Ok(set) = u32::try_from(p.set) else {
                continue;
            };
            if set >= d.method_count {
                continue;
            }
            let setter = d.method_start.checked_add(set)? as usize;
            let method = m.md.methods.get(setter)?;
            let [param] = method.parameters.as_slice() else {
                continue;
            };
            let arg = m.info(param.type_index as u32)?;
            let ret = m.info(method.return_type as u32)?;
            if method.declaring_type != owner
                || method.flags & 0x440 != 0
                || method.impl_flags & 0x20 != 0
                || arg.by_ref
                || arg.kind != kind
                || ret.kind != 1
                || ret.by_ref
                || property(method, set as usize, props) != Some((true, name.clone()))
            {
                continue;
            }
            let Some(pc) = m.addresses.get(setter).copied().flatten() else {
                continue;
            };
            // Same base, offset, precision and lane register as the
            // getter, differing only in the direction of the transfer.
            let store = load & !(1 << 22);
            let body = (u64::from(store) | 0xd65f_03c0_0000_0000).to_le_bytes();
            if m.native.bytes_at(pc, 8) != Some(&body[..]) {
                continue;
            }
        }
        if let Some(slot) = lanes.get_mut(((load >> 10) & 4095) as usize) {
            slot.get_or_insert(name);
            if lanes.iter().all(Option::is_some) {
                break;
            }
        }
    }
    lanes.into_iter().collect()
}

/// Metadata field offsets include the object header, even for value types.
pub(crate) fn lane(m: &Model<'_>, ty: i32, offset: i64, bytes: i64, write: bool) -> Option<String> {
    let (bits, n) = m.hfa(ty)?;
    let offset = offset.checked_sub(16)?;
    if !matches!(bits, 32 | 64)
        || i64::from(bits / 8) != bytes
        || offset < 0
        || offset % bytes != 0
        || offset / bytes >= i64::from(n)
    {
        return None;
    }
    property_lanes(m, ty, write)?
        .get((offset / bytes) as usize)
        .cloned()
}
