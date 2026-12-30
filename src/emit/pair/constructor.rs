//! A constructor is usable as an exact record initializer only if its
//! entire effect is to write each input once into the corresponding field.
use super::*;

fn mapping(model: &Model<'_>, mid: usize, owner: u32, fields: &[Field]) -> Option<Vec<usize>> {
    let method = model.md.methods.get(mid)?;
    if method.declaring_type != owner
        || method.name != ".ctor"
        || method.generic_container != -1
        || method.flags & 0x450 != 0
        || method.parameters.len() != fields.len()
        || !matches!(model.addresses.get(mid), Some(Some(_)))
    {
        return None;
    }
    let (addr, bytes) = model.body(mid, fields.len() + 1).ok()?;
    if model.unique(addr) != Some(mid) || !bytes.ends_with(&0xd65f03c0u32.to_le_bytes()) {
        return None;
    }
    let mut order = vec![None; fields.len()];
    for (i, chunk) in bytes[..bytes.len() - 4]
        .as_chunks::<4>()
        .0
        .iter()
        .enumerate()
    {
        let ins = crate::arm64::decode(u32::from_le_bytes(*chunk), addr + 4 * i as u64);
        if ins.op != Op::Store || !matches!(ins.mnemonic.as_str(), "str" | "strb" | "strh" | "stp")
        {
            return None;
        }
        let mem = ins.memory.as_ref()?;
        if mem.base != "x0" || mem.index.is_some() || mem.writeback || mem.post_index {
            return None;
        }
        let (width, count) = crate::stack::layout(&ins)?;
        for n in 0..count {
            let operand = ins.operands.get(n)?;
            if !operand.starts_with(if width == 8 { 'x' } else { 'w' }) {
                return None;
            }
            let arg = usize::from(reg(operand)?.checked_sub(1)?);
            let p = model.info(method.parameters.get(arg)?.type_index as u32)?;
            let offset = mem.offset.checked_add(16 + width * n as i64)?;
            let field = fields
                .iter()
                .find(|f| f.offset == offset && f.width == width)?;
            let ty = model.info(field.ty as u32)?;
            if p.by_ref
                || ty.by_ref
                || p.kind != ty.kind
                || p.data != ty.data
                || !(matches!(ty.kind, 2..=11)
                    || crate::infer::enum_storage(model, field.ty).is_some())
                || order.contains(&Some(field.number))
                || order.get_mut(arg)?.replace(field.number).is_some()
            {
                return None;
            }
        }
    }
    order.into_iter().collect()
}

impl Writer<'_> {
    pub(super) fn field_constructor(&self, ty: i32, values: &[(usize, String)]) -> Option<String> {
        let t = self.model.info(ty as u32)?;
        let owner = t.definition?;
        let d = self.model.md.types.get(owner as usize)?;
        if t.kind != 0x11
            || d.generic_container != -1
            || d.flags & 0x18 != 8
            || d.method_count > 256
            || !(2..=7).contains(&values.len())
            || self.model.pair_size(ty).is_none()
        {
            return None;
        }
        let fields = crate::layout::fields(self.model, ty)?
            .iter()
            .copied()
            .filter(|f| !f.is_static)
            .collect::<Vec<_>>();
        if fields.len() != values.len() {
            return None;
        }
        let caller = self.model.md.methods.get(self.id)?.declaring_type;
        let mut found = None;
        for i in d.method_start..d.method_start.checked_add(d.method_count)? {
            let mid = i as usize;
            let f = self.model.md.methods.get(mid)?;
            if f.flags & 7 != 6 && owner != caller {
                continue;
            }
            let Some(order) = mapping(self.model, mid, owner, &fields) else {
                continue;
            };
            if found.is_some() {
                return None;
            }
            let args = order
                .iter()
                .map(|n| values.iter().find(|(i, _)| i == n).map(|(_, v)| v.as_str()))
                .collect::<Option<Vec<_>>>()?;
            found = Some(format!("new {}({})", self.model.ty(ty), args.join(", ")));
        }
        found
    }
}
