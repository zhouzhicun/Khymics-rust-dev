//! Compare an inlined parent call and following store with the complete
//! body of a concrete int constructor. Never infer an initializer from the
//! object name, the field name, or the mere presence of a zero store.
use super::*;

pub(in crate::emit) enum Forward {
    Empty,
    ZeroAt(usize),
}

fn field_offset(m: &Model<'_>, id: usize, parent: u64) -> Option<u32> {
    let (pc, bytes) = m.body(id, 10).ok()?;
    if m.unique(pc) != Some(id) || bytes.len() != 40 {
        return None;
    }
    let words: [u32; 10] =
        std::array::from_fn(|i| u32::from_le_bytes(bytes[i * 4..][..4].try_into().unwrap()));
    let [lr, save, a, b, c, call, store, restore, pop, ret] = words;
    // Balanced private frame: save LR and two distinct callee-saved
    // registers, restore them in the same slots after the one write.
    if lr != 0xf81e0ffe
        || pop != 0xf84207fe
        || ret != 0xd65f03c0
        || save & !0x7c1f != 0xa90103e0
        || restore != save | 0x00400000
        || crate::arm64::decode(call, pc + 20).flow != Flow::Call(parent)
        || store & 0xffc00000 != 0xb9000000
    {
        return None;
    }
    let object = (store >> 5) & 31;
    let value = store & 31;
    if !(19..=28).contains(&object)
        || !(19..=28).contains(&value)
        || object == value
        || ![(object, value), (value, object)].contains(&(save & 31, (save >> 10) & 31))
    {
        return None;
    }
    // Before BL, preserve the low argument word before clearing the
    // hidden MethodInfo*. The object copy can be scheduled independently.
    let moves = [a, b, c];
    let arg = moves.iter().position(|&w| w == (0x2a0103e0 | value))?;
    let clear = moves.iter().position(|&w| null_context(w))?;
    if arg >= clear || !moves.contains(&(0xaa0003e0 | object)) {
        return None;
    }
    Some(((store >> 10) & 0xfff) * 4)
}

// A public constructor alone does not make a nested type visible.
// Accept the caller's own nested types, public containers and same-image
// internal containers. Unknown or protected-only paths stay explicit.
fn visible(m: &Model<'_>, mut owner: u32, caller: u32) -> Option<()> {
    let same_image =
        m.image_of_type.get(owner as usize)? == m.image_of_type.get(caller as usize)?;
    for _ in 0..16 {
        if owner == caller {
            return Some(());
        }
        let ty = m.md.types.get(owner as usize)?;
        let visibility = ty.flags & 7;
        if ty.declaring_type < 0 {
            return (visibility == 1 || visibility == 0 && same_image).then_some(());
        }
        let enclosing = m.info(ty.declaring_type as u32)?.definition?;
        if enclosing == caller {
            return Some(());
        }
        if visibility != 2 && !(matches!(visibility, 5 | 7) && same_image) {
            return None;
        }
        owner = enclosing;
    }
    None
}

impl Writer<'_> {
    pub(super) fn zero_initializer(
        &self,
        allocated: Id,
        ty: i32,
        id: usize,
        parent: u64,
    ) -> Option<Forward> {
        let m = self.model;
        let ctor = m.md.methods.get(id)?;
        visible(m, ctor.declaring_type, m.md.methods[self.id].declaring_type)?;
        let [param] = ctor.parameters.as_slice() else {
            return None;
        };
        let info = m.info(param.type_index as u32)?;
        if info.kind != 8 || info.by_ref {
            return None;
        }
        let offset = field_offset(m, id, parent)?;
        if offset < 16 {
            return None;
        }
        let members = crate::layout::fields(m, ty)?;
        let owner = m.md.types.get(ctor.declaring_type as usize)?;
        if owner.flags & 0x10 != 0 {
            return None;
        }
        let mut overlaps = members.iter().filter(|f| {
            !f.is_static
                && f.offset < i64::from(offset) + 4
                && f.offset + f.width > i64::from(offset)
        });
        let field = overlaps.next()?;
        let field_ty = m.info(field.ty as u32)?;
        if overlaps.next().is_some()
            || field.offset != i64::from(offset)
            || field.width != 4
            || field_ty.kind != 8
            || field_ty.by_ref
        {
            return None;
        }
        // The only effect after BL must be the same non-writeback STR,
        // with the same SSA object (not merely an equal rendered name).
        for (index, next) in self.g.steps.iter().enumerate().skip(self.at + 1).take(6) {
            if self.g.index.contains_key(&next.ins.pc) {
                return None;
            }
            let word = next.ins.word;
            if copy(word) {
                continue;
            }
            let base = ((word >> 5) & 31) as Reg;
            return (base != 31
                && word & !0x3e0 == (0xb900001f | (offset / 4) << 10)
                && next.read(base).map(|v| self.analysis.root(v)) == Some(allocated))
            .then_some(Forward::ZeroAt(index));
        }
        None
    }
}
