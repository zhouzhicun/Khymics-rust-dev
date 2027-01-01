//! TST #0xff observes exactly one physical byte. It says nothing about
//! the padding or the payload sharing the rest of the register.
use super::*;

pub(in crate::emit) fn nullable_flag(m: &Model<'_>, ty: i32) -> Option<String> {
    let info = m.info(ty as u32)?;
    let owner = info.definition?;
    let d = m.md.types.get(owner as usize)?;
    if info.kind != 0x15
        || info.by_ref
        || d.namespace != "System"
        || d.name != "Nullable`1"
        || d.flags & 0x18 != 8
        || d.bitfield & 3 != 1
        || d.field_count != 2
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
    let [flag, value] = crate::layout::fields(m, ty)? else {
        return None;
    };
    let field = m.md.fields.get(flag.number)?;
    let t = m.info(flag.ty as u32)?;
    if flag.offset != 16
        || flag.width != 1
        || flag.is_static
        || flag.number != d.field_start as usize
        || field.name != "hasValue"
        || t.kind != 2
        || t.by_ref
        || value.is_static
        || value.offset <= 16
        || value.width <= 0
        || value.offset + value.width > 16 + i64::from(m.pair_size(ty)?)
        || m.md.fields.get(value.number)?.name != "value"
    {
        return None;
    }
    let properties = m
        .md
        .properties
        .get(d.property_start as usize..d.property_start.checked_add(d.property_count)? as usize)?;
    let getter = properties.iter().find(|p| p.name == "HasValue")?.get;
    let index = u32::try_from(getter).ok()?;
    if index >= d.method_count {
        return None;
    }
    let method =
        m.md.methods
            .get(d.method_start.checked_add(index)? as usize)?;
    let result = m.info(method.return_type as u32)?;
    if method.declaring_type != owner
        || method.flags & 0x457 != 6
        || !method.parameters.is_empty()
        || method.name != "get_HasValue"
        || result.kind != 2
        || result.by_ref
    {
        return None;
    }
    let name = m.ty(ty);
    (name.starts_with("Nullable<") && name.ends_with('>')).then_some(name)
}

impl Writer<'_> {
    pub(in crate::emit) fn low_byte_bool(&self, s: &Step) -> Option<String> {
        let &(group, 0) = self.parts.get(&s.read(reg(s.ins.operands.first()?)?)?)? else {
            return None;
        };
        let (ty, value) = self.aggregates.get(&group)?;
        let name = nullable_flag(self.model, *ty)?;
        // A dynamic temporary boxes a present Nullable<T> as T and an
        // absent value as null. Cast via object before testing HasValue.
        Some(format!("((global::System.{name})(object){value}).HasValue"))
    }
}
