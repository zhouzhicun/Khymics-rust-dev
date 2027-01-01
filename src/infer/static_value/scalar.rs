//! A private scalar read can be projected to a public getter only if its
//! complete implementation loads exactly this static field and returns it.
use super::*;
use crate::metadata::TypeDef;
pub(super) fn owner(d: &TypeDef) -> bool {
    d.bitfield & 3 == 0
        && d.flags & 0x10003f == 0x100001
        && d.declaring_type < 0
        && d.generic_container == -1
}
pub(super) fn shape(kind: u8) -> Option<(i64, u8)> {
    Some(match kind {
        8 | 9 => (4, 0),
        10 | 11 => (8, 0),
        12 => (4, 32),
        13 => (8, 32),
        _ => return None,
    })
}
pub(super) fn returns(s: &Step, kind: u8) -> bool {
    let reg = match kind {
        8 | 9 => "w0",
        10 | 11 => "x0",
        12 => "s0",
        13 => "d0",
        _ => return false,
    };
    s.ins.operands.first().is_some_and(|r| r == reg)
}
pub(super) fn offset(s: &Step, ptr: Id, bytes: i64) -> Option<i64> {
    let m = s.ins.memory.as_ref()?;
    (s.ins.mnemonic == "ldr"
        && !m.writeback
        && !m.post_index
        && m.index.is_none()
        && s.read(reg(&m.base)?)? == ptr
        && crate::stack::layout(&s.ins) == Some((bytes, 1)))
    .then_some(m.offset)
}
impl StaticGetters {
    pub(crate) fn scalar(
        &self,
        m: &Model<'_>,
        caller: usize,
        ty: i32,
        f: Field,
        s: &Step,
    ) -> Option<usize> {
        let t = m.info(f.ty as u32)?;
        if !f.is_static
            || t.by_ref
            || t.attributes & 0x57 != 0x11
            || shape(t.kind)?.0 != f.width
            || s.ins.mnemonic != "ldr"
        {
            return None;
        }
        let class = m.info(ty as u32)?.definition?;
        let d = m.typedef(class);
        if !owner(d)
            || d.byval_type != ty
            || class == m.md.methods.get(caller)?.declaring_type
            || super::super::nested::enclosing(fields(m, ty)?, f.offset, f.width, true)?.number
                != f.number
        {
            return None;
        }
        let mut choices = self
            .entries(m, class)?
            .iter()
            .filter(|getter| getter.offset == f.offset);
        let property = choices.next()?.property;
        let get = m.md.properties.get(property)?.get;
        let result = m.info(
            m.md.methods
                .get(d.method_start.checked_add(get as u32)? as usize)?
                .return_type as u32,
        )?;
        (choices.next().is_none() && result.kind == t.kind && !result.by_ref).then_some(property)
    }
}
