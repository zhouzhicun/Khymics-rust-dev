//! A wrapper may inline a reference setter on a struct field. A direct
//! assignment to the leaf would expose the struct's private storage. Use
//! its public instance method only when its complete native body matches
//! both the store and the exact barrier target.
use super::*;
use crate::{infer::reference, layout::fields, metadata::MethodDef, native::TypeInfo};

fn input(m: &Model<'_>, f: &MethodDef) -> Option<TypeInfo> {
    let [arg] = f.parameters.as_slice() else {
        return None;
    };
    let t = m.info(arg.type_index as u32)?;
    let ret = m.info(f.return_type as u32)?;
    (f.flags & 0x10 == 0
        && f.generic_container == -1
        && ret.kind == 1
        && !ret.by_ref
        && reference(m, t)
        && crate::layout::closed_element(m, t))
    .then_some(t)
}

fn same_slot_type(a: TypeInfo, b: TypeInfo) -> bool {
    !b.by_ref && a.kind == b.kind && a.data == b.data
}

// STR X1,[X0,#simm9]! followed by B helper. The updated X0 itself
// carries the address of the stored reference into the card mark.
fn displacement(word: u32) -> Option<i64> {
    if word & 0xffe0_0fff != 0xf800_0c01 {
        return None;
    }
    let offset = i64::from((word >> 12) & 511);
    (offset < 256 && offset % 8 == 0).then_some(offset)
}

impl Writer<'_> {
    pub(in crate::emit) fn forwarded_store(&self) -> Option<(u64, String)> {
        let [b] = self.g.blocks.as_slice() else {
            return None;
        };
        let [store, tail] = self.g.steps.as_slice() else {
            return None;
        };
        let offset = displacement(store.ins.word)?;
        let Flow::Jump(target) = tail.ins.flow else {
            return None;
        };
        if self.dirty(b, 1)? != (store.written(0)?, true)
            || store.read(0) != Some(0)
            || store.read(1) != Some(1)
        {
            return None;
        }
        let m = self.model;
        let caller = &m.md.methods[self.id];
        let arg = input(m, caller)?;
        let owner = m.md.types.get(caller.declaring_type as usize)?;
        // The outer value is the unboxed receiver. A by-value register
        // parameter is never evidence of an address into an inline field.
        let receiver = m.info(owner.byval_type as u32)?;
        if receiver.kind != 0x11
            || receiver.by_ref
            || receiver.definition != Some(caller.declaring_type)
            || owner.bitfield & 3 != 1
            || owner.flags & 0x10 != 0
            || owner.generic_container != -1
            || offset + 24 > i64::from(m.boxed_size(caller.declaring_type)?)
        {
            return None;
        }
        let slot = offset + 16;
        let field = crate::infer::container(fields(m, owner.byval_type)?, slot, 8)?;
        let ty = m.info(field.ty as u32)?;
        let id = ty.definition?;
        let record = m.md.types.get(id as usize)?;
        if ty.kind != 0x11
            || ty.by_ref
            || ty.attributes & 0x70 != 0
            || record.bitfield & 3 != 1
            || record.flags & 0x18 != 8
            || record.generic_container != -1
            || record.method_count > 256
            || field.width + 16 != i64::from(m.boxed_size(id)?)
        {
            return None;
        }
        let relative = slot - field.offset;
        let leaf = crate::infer::container(fields(m, field.ty)?, relative + 16, 8)?;
        let t = m.info(leaf.ty as u32)?;
        if leaf.width != 8
            || leaf.offset != relative + 16
            || t.attributes & 0x70 != 0
            || !same_slot_type(arg, t)
        {
            return None;
        }
        let mut writer = None;
        for i in record.method_start..record.method_start.checked_add(record.method_count)? {
            let i = i as usize;
            let f = m.md.methods.get(i)?;
            if f.declaring_type != id || f.name == ".cctor" {
                return None;
            }
            if f.flags & 0x857 != 6
                || f.impl_flags & 0x20 != 0
                || !input(m, f).is_some_and(|v| same_slot_type(arg, v))
            {
                continue;
            }
            let Ok((pc, code)) = m.body(i, 2) else {
                continue;
            };
            let [a, b] = code.as_chunks::<4>().0 else {
                continue;
            };
            if displacement(u32::from_le_bytes(*a)) != Some(relative)
                || crate::arm64::decode(u32::from_le_bytes(*b), pc + 4).flow != Flow::Jump(target)
            {
                continue;
            }
            if writer.replace(f).is_some() {
                return None;
            }
        }
        let method = ident(&writer?.name);
        let member = ident(&m.md.fields.get(field.number)?.name);
        let value = &self.values[1];
        if value.is_empty() {
            return None;
        }
        Some((target, format!("this.{member}.{method}({value}); return;")))
    }
}
#[cfg(test)]
mod tests {
    use super::*;
    use crate::{helpers::Helper, infer::Analysis, input::Inputs};

    fn render(
        first: u32,
        inner: u32,
        branch: u32,
        attr: u64,
        alter: impl FnOnce(&mut Model<'_>),
    ) -> String {
        let mut elf = crate::native::tests::example();
        elf[0x480..0x48b].copy_from_slice(b"Example.dll");
        // Inner has a reference at +8. Outer holds Inner at +8.
        for (at, word) in [
            (0x100, u64::from(inner) | u64::from(branch) << 32),
            (0x640, 0xffff_ffff_0000_0000),
            (0x550, 2),
            (0x558, 0x700),
            (0x560, 2),
            (0x568, 0x710),
            (0x700, 0x720),
            (0x708, 0x728),
            (0x710, 0x730),
            (0x718, 0x738),
            (0x720, 24),
            (0x728, 24),
            (0x730, 32),
            (0x738, 40),
            (0x688, 0x1c0001),
            (0x690, 0),
            (0x698, 0x110006 | attr),
            (0x6a0, 1),
            (0x6a8, 0x110000),
            (0x6b0, 0),
            (0x6b8, 0x010000),
        ] {
            elf[at..at + 8].copy_from_slice(&word.to_le_bytes());
        }
        let input = Inputs {
            elf,
            metadata: crate::metadata::tests::fixture(31, 4),
        };
        let mut m = Model::load(&input).unwrap();
        m.md.types[0].byval_type = 1;
        m.md.types[0].flags = 0x100109;
        m.md.types[0].bitfield = 1;
        m.md.fields[0].type_index = 0;
        m.md.methods[0].return_type = 3;
        m.md.methods[0].parameters[0].type_index = 0;
        m.md.methods[0].name = "Forward".into();
        let mut ty = m.md.types[0].clone();
        ty.name = "Outer".into();
        ty.byval_type = 2;
        ty.field_start = 1;
        ty.method_start = 1;
        ty.flags = 0x100001;
        m.md.types.push(ty);
        m.fields.push(Default::default());
        let mut field = m.md.fields[0].clone();
        field.name = "data".into();
        field.type_index = 1;
        m.md.fields.push(field);
        let mut f = m.md.methods[0].clone();
        f.declaring_type = 1;
        f.name = "Send".into();
        m.md.methods.push(f);
        m.addresses.push(Some(0x4000));
        m.image_of_type.push(0);
        m.helpers.insert(
            0x4180,
            Helper::new("il2cpp_codegen_write_barrier_dirty", 1, false),
        );
        alter(&mut m);
        let bytes = [first, 0x1400005f]
            .into_iter()
            .flat_map(u32::to_le_bytes)
            .collect::<Vec<_>>();
        let g = Graph::build(0x4000, &bytes, |pc| m.call_mask(pc), m.return_mask(1)).unwrap();
        let facts = crate::usage::analyze(&g, &m);
        let a = Analysis::new(&g, &m, 1, &facts);
        crate::emit::render(&m, &g, 1, facts, a).unwrap().0
    }
    const STORE: u32 = 0xf8010c01;
    const INNER: u32 = 0xf8008c01;
    const DIRTY: u32 = 0x1400001f;
    #[test]
    fn nested_store_uses_the_exact_public_writer() {
        let src = render(STORE, INNER, DIRTY, 0, |_| {});
        assert!(
            src.contains("this.data.Forward(arg);") && !src.contains("Native."),
            "{src}"
        );
    }
    #[test]
    fn nested_store_rejects_wrong_slot_helper_inaccessible_or_ambiguous_writer() {
        for src in [
            render(STORE, 0xf8010c01, DIRTY, 0, |_| {}),
            render(0xf8008c01, INNER, DIRTY, 0, |_| {}),
            render(STORE, INNER, 0x14000020, 0, |_| {}),
            render(STORE, INNER, DIRTY, 0x20, |_| {}),
            render(STORE, INNER, DIRTY, 0, |m| m.md.methods[0].flags = 1),
            render(STORE, INNER, DIRTY, 0, |m| {
                m.md.methods[0].parameters[0].type_index = 2
            }),
            render(STORE, INNER, DIRTY, 0, |m| m.md.types[1].flags |= 0x10),
            render(STORE, INNER, DIRTY, 0, |m| m.md.types[1].byval_type = 1),
            render(STORE, INNER, DIRTY, 0, |m| m.md.methods[0].flags |= 0x40),
            render(STORE, INNER, DIRTY, 0, |m| {
                m.md.types[0].method_start = 2;
                m.md.types[0].method_count = 2;
                for _ in 0..2 {
                    m.md.methods.push(m.md.methods[0].clone());
                    m.addresses.push(m.addresses[0]);
                }
            }),
        ] {
            assert!(!src.contains(".Forward("), "{src}");
        }
    }
}
