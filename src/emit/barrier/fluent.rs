//! An inlined fluent setter can otherwise leave a private reference
//! field on a dynamic receiver. Verify the entire callee including the
//! GC helper, preservation of this, and the absence of any extra work.
use super::*;

fn writer_body(pc: u64, bytes: &[u8], offset: i64, barrier: u64) -> bool {
    let (words, rem) = bytes.as_chunks::<4>();
    let [save, keep, write, call, restore, pop, ret] = words else {
        return false;
    };
    let keep = u32::from_le_bytes(*keep);
    let tmp = keep & 31;
    // Save LR and a callee-saved register, copy X0 to that register,
    // pre-index STR X1,[X0,#offset]!, mark updated X0, then return this.
    rem.is_empty()
        && (19..=28).contains(&tmp)
        && (16..256).contains(&offset)
        && offset % 8 == 0
        && u32::from_le_bytes(*save) == 0xa9bf_03fe | tmp << 10
        && keep == 0xaa00_03e0 | tmp
        && u32::from_le_bytes(*write) == 0xf800_0c01 | (offset as u32) << 12
        && crate::arm64::decode(u32::from_le_bytes(*call), pc + 12).flow == Flow::Call(barrier)
        && u32::from_le_bytes(*restore) == 0xaa00_03e0 | tmp << 16
        && u32::from_le_bytes(*pop) == 0xa8c1_03fe | tmp << 10
        && u32::from_le_bytes(*ret) == 0xd65f03c0
}

impl Writer<'_> {
    pub(super) fn fluent_store(&self, store: &Step, barrier: &Step, line: &str) -> Option<String> {
        let m = self.model;
        let Access::Member(root, f) = self.analysis.access(m, store, 0, 8)? else {
            return None;
        };
        let member = m.md.fields.get(f.number)?;
        let field = m.info(member.type_index as u32)?;
        if field.attributes & 0x77 != 1 || field.by_ref || field.kind != 0x12 || f.width != 8 {
            return None;
        }
        let t = m.info(self.analysis.ty(root)? as u32)?;
        let owner = t.definition?;
        let d = m.md.types.get(owner as usize)?;
        if t.by_ref
            || t.kind != 0x12
            || d.bitfield & 1 != 0
            || d.flags & 0x30 != 0
            || d.method_count > 256
            || owner == m.md.methods.get(self.id)?.declaring_type
            || !(d.field_start..d.field_start.checked_add(d.field_count)?)
                .contains(&(f.number as u32))
        {
            return None;
        }
        let path = exact::public_type(d)?;
        let formal = exact::public_type(m.md.types.get(field.definition? as usize)?)?;
        let src = reg(store.ins.operands.first()?)?;
        let value = self.analysis.root(store.read(src)?);
        let actual = m.info(self.analysis.ty(value)? as u32)?;
        if actual.by_ref || actual.kind != field.kind || actual.definition != field.definition {
            return None;
        }
        let receiver = self.values.get(root as usize)?;
        let rhs = self.values.get(value as usize)?;
        if ![receiver, rhs].iter().all(|name| {
            name.starts_with("__") && name.bytes().all(|c| c == b'_' || c.is_ascii_alphanumeric())
        }) || line != format!("{receiver}.{} = {rhs};", ident(&member.name))
        {
            return None;
        }
        let (Flow::Jump(target) | Flow::Call(target)) = barrier.ins.flow else {
            return None;
        };
        let mut writer = None;
        for id in d.method_start..d.method_start.checked_add(d.method_count)? {
            let id = id as usize;
            let fun = m.md.methods.get(id)?;
            if fun.declaring_type != owner || fun.name == ".cctor" {
                return None;
            }
            let [p] = fun.parameters.as_slice() else {
                continue;
            };
            if fun.flags & 0x857 != 6
                || fun.impl_flags & 0x20 != 0
                || fun.generic_container != -1
                || ident(&fun.name) != fun.name
            {
                continue;
            }
            let arg = m.info(p.type_index as u32)?;
            let ret = m.info(fun.return_type as u32)?;
            if arg.kind != field.kind
                || arg.by_ref
                || arg.definition != field.definition
                || ret.kind != 0x12
                || ret.by_ref
                || ret.definition != Some(owner)
            {
                continue;
            }
            m.addresses.get(id)?;
            let Ok((pc, bytes)) = m.body(id, 7) else {
                continue;
            };
            if m.unique(pc) == Some(id)
                && writer_body(pc, bytes, f.offset, target)
                && writer.replace(&fun.name).is_some()
            {
                return None;
            }
        }
        Some(format!(
            "(({path})(object){receiver}).{}(({formal})(object){rhs});",
            writer?
        ))
    }
}

#[test]
fn a_fluent_reference_setter_must_preserve_this_and_the_exact_barrier() {
    let words = [
        0xa9bf4ffe_u32,
        0xaa0003f3,
        0xf8020c01,
        0x94000004,
        0xaa1303e0,
        0xa8c14ffe,
        0xd65f03c0,
    ];
    let encode = |w: [u32; 7]| w.into_iter().flat_map(u32::to_le_bytes).collect::<Vec<_>>();
    let bytes = encode(words);
    assert!(writer_body(0x1000, &bytes, 32, 0x101c));
    assert!(!writer_body(0x1000, &bytes, 24, 0x101c));
    assert!(!writer_body(0x1000, &bytes, 32, 0x1018));
    for i in 0..7 {
        let mut changed = words;
        changed[i] ^= 1;
        assert!(!writer_body(0x1000, &encode(changed), 32, 0x101c));
    }
}
