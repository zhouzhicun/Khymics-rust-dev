//! An interface may return a small record in one integer register.
//! Require a uniquely typed argument consuming either the record itself
//! or the low 32 bits of two packed integers. Never infer field names.
use super::*;

fn consumer<'a>(g: &Graph, mut id: Id, rest: &'a [Step]) -> Option<(&'a Step, u8)> {
    for op in rest.iter().take(16) {
        if g.uses[id as usize] != 1 {
            return None;
        }
        if let Some(&(r, _)) = op.inputs.iter().find(|&&(_, v)| v == id) {
            if matches!(op.ins.flow, Flow::Call(_)) && r < 8 {
                return Some((op, r));
            }
            // MOV Xd,Xm only. W copies and shifted ORRs can lose bits.
            if op.ins.word & 0xffe0_ffe0 != 0xaa00_03e0 || r >= 31 {
                return None;
            }
            id = op.written((op.ins.word & 31) as u8)?;
        } else if !matches!(op.ins.flow, Flow::Next | Flow::Call(_)) || op.ins.op == Op::Opaque {
            return None;
        }
    }
    None
}

impl Analysis {
    pub(super) fn forward_interface(
        &mut self,
        g: &Graph,
        m: &Model<'_>,
        s: &Step,
        rest: &[Step],
        lookup: &Interface,
        facts: &Facts,
    ) -> Option<()> {
        let f = m.md.methods.get(lookup.method)?;
        if !lookup.strict
            || !f.parameters.is_empty()
            || f.generic_container != -1
            || m.typedef(f.declaring_type).generic_container != -1
            || self.context_classes.contains_key(&lookup.class)
            || m.result_mask(f) != 1
            || m.param_mask(f) != 1
        {
            return None;
        }
        let ret = m.info(f.return_type as u32)?;
        if !matches!(ret.kind, 0x11 | 0x15)
            || ret.by_ref
            || !crate::layout::closed_element(m, ret)
            || crate::layout::single_gpr_fields(m, ret)? < 2
        {
            return None;
        }
        let (use_site, reg) = consumer(g, s.written(0)?, rest)?;
        let Flow::Call(pc) = use_site.ins.flow else {
            return None;
        };
        let mid = m.unique(pc)?;
        let original = m.md.methods.get(mid)?;
        let closed;
        let next = if m.typedef(original.declaring_type).generic_container == -1 {
            original
        } else {
            if ret.definition != Some(original.declaring_type) || original.flags & 16 == 0 {
                return None;
            }
            let args = crate::layout::arguments(m, ret, m.typedef(original.declaring_type))?;
            let high = (m.param_mask(original) & 255).count_ones() as u8;
            let prior = &rest[..rest.iter().position(|x| x.ins.pc == use_site.ins.pc)?];
            let spec = self.root(Self::local_definition(prior, high)?);
            let evidence = *facts.specs.get(&spec)?;
            let arity = args.len() as u32;
            if !facts.fixed_specs.contains(&spec)
                || m.native.method_spec(evidence)? as usize != mid
                || m.native.owner_arguments(evidence, arity)?
                    != m.native.class_arguments(ret, arity)?
            {
                return None;
            }
            closed = crate::specialize::class_call_with(m, f.return_type, mid, &args, true)?;
            if m.param_mask(&closed) != m.param_mask(original) {
                return None;
            }
            &closed
        };
        if !register_call(m, next) {
            return None;
        }
        let expected = m
            .abi_inputs(next)
            .find_map(|(r, this, ty)| (r == reg && !this).then_some(ty))?;
        let ty = m.info(expected as u32)?;
        if ty.by_ref {
            return None;
        }
        let low = if ty.kind == ret.kind && ty.data == ret.data {
            None
        } else {
            low_word(m, f.return_type, expected)?;
            Some(expected)
        };
        if !self.confirm_pair(s, *self.loads.get(&op_id(s, 0)?)?, 1) {
            return None;
        }
        self.forwarded_interfaces.insert(s.ins.pc, low);
        self.calls.insert(s.ins.pc, lookup.method);
        Some(())
    }
}

// The low word may be consumed as an integer instead of the whole value.
// Require a closed sequential pair with exact registered size and offsets.
fn low_word(m: &Model<'_>, result: i32, expected: i32) -> Option<()> {
    let ret = m.info(result as u32)?;
    let ty = m.info(expected as u32)?;
    let owner = m.typedef(ret.definition?);
    if ty.by_ref
        || ret.kind != 0x11
        || owner.flags & 0x1f != 9
        || owner.declaring_type != -1
        || !matches!(ty.kind, 8 | 9)
        || !crate::layout::complete_value(m, ret, 8)
        || owner.field_count > 1024
    {
        return None;
    }
    let mut iter = fields(m, result)?.iter().filter(|f| !f.is_static);
    let (x, y) = (iter.next()?, iter.next()?);
    if iter.next().is_some() {
        return None;
    }
    for (field, offset) in [(x, 16), (y, 20)] {
        let t = m.info(field.ty as u32)?;
        if field.offset != offset
            || field.width != 4
            || field.is_static
            || !matches!(t.kind, 8 | 9)
            || t.by_ref
        {
            return None;
        }
    }
    Some(())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn transfer(ops: &[u32]) -> Option<u8> {
        let words = [0xd63f0100_u32]
            .into_iter()
            .chain(ops.iter().copied())
            .chain([0x94000040, 0xd65f03c0])
            .flat_map(u32::to_le_bytes)
            .collect::<Vec<_>>();
        let g = Graph::build(0x1000, &words, |_| 2, 0).unwrap();
        consumer(&g, g.steps[0].written(0)?, &g.steps[1..]).map(|(_, reg)| reg)
    }
    #[test]
    fn full_width_private_copy_chain_only() {
        assert_eq!(transfer(&[0xaa0003e1]), Some(1));
        assert_eq!(transfer(&[0xaa0003f6, 0x94000040, 0xaa1603e1]), Some(1));
        assert_eq!(transfer(&[0x2a0003e1]), None); // W truncation
        assert_eq!(transfer(&[0xaa0007e1]), None); // shifted
        assert_eq!(transfer(&[0xaa0003e3, 0xaa0003e1]), None); // escape
        assert_eq!(transfer(&[0xaa0003e1, 0xf90003e1]), None); // stored copy
        assert_eq!(transfer(&[0xaa0003e1, 0xd63f0100]), None); // indirect consumer
    }

    #[test]
    fn integer_projection_rejects_padding_overlap_and_nonintegers() {
        use crate::{input::Inputs, metadata::FieldDef};
        let mut elf = crate::native::tests::example();
        elf[0x480..0x48b].copy_from_slice(b"Example.dll");
        let mut put = |p: usize, v: u64| elf[p..p + 8].copy_from_slice(&v.to_le_bytes());
        put(0x530, 10);
        put(0x538, 0x700);
        for i in 0..10 {
            put(0x700 + i * 8, 0x780 + i as u64 * 16);
            put(0x780 + i * 16, 0);
            put(
                0x788 + i * 16,
                match i {
                    0 => 0x80110000,
                    1 => 0x80000,
                    2 => 0xc0000,
                    _ => 0x10000,
                },
            );
        }
        let mut input = Inputs {
            elf,
            metadata: crate::metadata::tests::fixture(31, 4),
        };
        for (size, offset, field, target, ok) in [
            (24u32, 20u32, 1, 1, true),
            (24, 16, 1, 1, false),
            (32, 20, 1, 1, false),
            (24, 20, 2, 1, false),
            (24, 20, 1, 2, false),
        ] {
            input.elf[0x6e0..0x6e4].copy_from_slice(&size.to_le_bytes());
            input.elf[0x6f0..0x6f4].copy_from_slice(&16u32.to_le_bytes());
            input.elf[0x6f4..0x6f8].copy_from_slice(&offset.to_le_bytes());
            let mut m = Model::load(&input).unwrap();
            let d = &mut m.md.types[0];
            d.flags = 9;
            d.declaring_type = -1;
            d.bitfield = 1;
            d.field_count = 2;
            d.field_start = 0;
            d.generic_container = -1;
            d.byval_type = 0;
            m.md.fields = [1, field]
                .into_iter()
                .map(|type_index| FieldDef {
                    name: "f".into(),
                    token: 0,
                    type_index,
                })
                .collect();
            assert_eq!(low_word(&m, 0, target).is_some(), ok);
        }
    }
}
