//! The final load of a field can be the return expression itself. This
//! does not authorize delaying memory reads past any other instruction.
use super::*;
use crate::infer::{Access, Field, reference};

impl Writer<'_> {
    pub(super) fn field_return(&self, load: &Step, ret: &Step) -> Option<String> {
        // One ordinary load, one SSA consumer, no conversions or transfers
        // between them. A pair or writeback also defines other state.
        let mem = load.ins.memory.as_ref()?;
        let (bytes, count) = crate::stack::layout(&load.ins)?;
        let method = &self.model.md.methods[self.id];
        let dest = load.ins.operands.first()?;
        let r = reg(dest)?;
        let value = load.written(r)?;
        if count != 1
            || mem.index.is_some()
            || mem.writeback
            || mem.post_index
            || ret.ins.word != 0xd65f03c0
            || ret.ins.flow != Flow::Return
            || load.ins.pc.checked_add(4)? != ret.ins.pc
            || self.model.result_mask(method) != bit(r)
            || ret.read(r) != Some(value)
            || self.g.uses[value as usize] != 1
            || self.consumed.contains(&value)
        {
            return None;
        }
        // The base must still be the incoming this or a statically typed
        // reference parameter. Never turn a numeric interior address or a
        // register copy of a struct into a managed receiver.
        let m = self.model;
        let base = reg(&mem.base)?;
        let Access::Member(id, f) = self.analysis.access(m, load, 0, bytes)? else {
            return None;
        };
        let declared = (*self.argument_types.get(base as usize)?)?;
        let receiver = m.info(declared as u32)?;
        let owner = receiver.definition?;
        let label = self.values.get(id as usize)?;
        let this = base == 0 && method.flags & 16 == 0;
        if id != Id::from(base)
            || load.read(base)? != id
            || !self.live_in[base as usize]
            || receiver.by_ref
            || !(receiver.kind == 0x12 || this && receiver.kind == 0x11)
            || this && owner != method.declaring_type
            || !m
                .params(method)
                .iter()
                .any(|(r, name, t)| *r == base && name == label && *t == declared)
        {
            return None;
        }
        // Neither a matching width nor two identical rendered type names
        // prove identity. The only widening is a reference upcast to object.
        let from = m.info(f.ty as u32)?;
        let to = m.info(method.return_type as u32)?;
        if from.by_ref
            || to.by_ref
            || from.attributes & 0x50 != 0
            || !(from.kind == to.kind && from.data == to.data
                || to.kind == 0x1c && reference(m, from))
            || !crate::layout::closed_element(m, from)
        {
            return None;
        }
        let storage = if from.kind == 0x11 {
            m.info(crate::infer::enum_storage(m, f.ty)? as u32)?.kind
        } else {
            from.kind
        };
        let expected = match storage {
            2..=9 => "w0",
            10 | 11 => "x0",
            12 => "s0",
            13 => "d0",
            _ if reference(m, from) => "x0",
            0x15 if crate::layout::single_gpr_fields(m, from).is_some() => match bytes {
                1 | 2 | 4 => "w0",
                8 => "x0",
                _ => return None,
            },
            _ => return None,
        };
        let signed = matches!(
            load.ins.mnemonic.as_str(),
            "ldrsb" | "ldursb" | "ldrsh" | "ldursh"
        );
        if dest != expected || signed != matches!(storage, 4 | 6) {
            return None;
        }
        let name = member_name(m, declared, method.declaring_type, f)?;
        Some(format!("return {label}.{name};"))
    }
}

// Follow only the declared class chain. A hidden field would otherwise
// select the wrong C# member, even if the native offset is unambiguous.
fn member_name(m: &Model<'_>, mut ty: i32, caller: u32, f: Field) -> Option<String> {
    let field = m.md.fields.get(f.number)?;
    if field.type_index != f.ty {
        return None;
    }
    let name = ident(&field.name);
    for _ in 0..16 {
        let info = m.info(ty as u32)?;
        let owner = info.definition?;
        let class = m.md.types.get(owner as usize)?;
        if !matches!(info.kind, 0x11 | 0x12)
            || info.by_ref
            || class.flags & 0x10 != 0
            || class.field_count > 4096
        {
            return None;
        }
        let mut count = 0;
        let mut here = false;
        for i in 0..class.field_count {
            let number = class.field_start.checked_add(i)? as usize;
            let other = m.md.fields.get(number)?;
            if number == f.number {
                here = true;
            } else if ident(&other.name) == name {
                return None;
            }
            if m.info(other.type_index as u32)?.attributes & 0x50 == 0 {
                count += 1;
            }
        }
        if here && owner != caller && m.info(f.ty as u32)?.attributes & 7 != 6 {
            return None;
        }
        if class.generic_container >= 0 {
            // Generic class offsets can be all zero. Accept only a
            // separately verified, instantiation-independent prefix.
            let exact = crate::layout::generic_reference_field(m, ty, f.offset)?;
            return (here && exact.number == f.number && exact.width == f.width).then_some(name);
        }
        let members = crate::layout::fields(m, ty)?;
        if count != members.iter().filter(|s| !s.is_static).count() {
            return None;
        }
        if here {
            let unique = crate::infer::container(members, f.offset, f.width)?;
            return (unique.number == f.number
                && unique.offset == f.offset
                && unique.width == f.width)
                .then_some(name);
        }
        // All derived fields must start after the end of the base member.
        let end = f.offset.checked_add(f.width)?;
        if info.kind != 0x12 || members.iter().any(|s| !s.is_static && s.offset < end) {
            return None;
        }
        ty = class.parent_type;
    }
    None
}

#[cfg(test)]
mod tests;
