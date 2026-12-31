//! Preserve the load at its original site. CSEL chooses a byte offset,
//! so exactly one member must be read, even when both are references.
use super::*;

impl Writer<'_> {
    pub(in crate::emit) fn selected_member(
        &self,
        load: &Step,
        bytes: i64,
    ) -> Option<(Reg, String)> {
        let ins = &load.ins;
        let mem = ins.memory.as_ref()?;
        let base = reg(&mem.base)?;
        let ix = reg(mem.index.as_deref()?)?;
        // Unscaled LDR W/X/S/D, [Xn, Xm]. Exclude sign/zero extension
        // modes as well as shifted, pre/post-index and pair accesses.
        if !matches!(
            ins.word & 0xffe0_fc00,
            0xb860_6800 | 0xf860_6800 | 0xbc60_6800 | 0xfc60_6800
        ) || base >= 31
            || ix >= 31
            || self.analysis.root(load.read(base)?) != 0
        {
            return None;
        }
        let id = load.read(ix)?;
        if self.g.uses[id as usize] != 1 || self.values[id as usize] == ident_of(ix, id) {
            return None;
        }
        // No call, store or branch between the select and its one use.
        let select = self
            .g
            .steps
            .get(..self.at)?
            .iter()
            .rev()
            .take(8)
            .take_while(|p| matches!(p.ins.mnemonic.as_str(), "csel" | "ldr" | "movz" | "mov"))
            .find(|p| p.written(ix) == Some(id))?;
        if select.ins.mnemonic != "csel"
            || !select.ins.operands.first()?.starts_with('x')
            || select.ins.condition? as u8 >= 14
            || !self.comparisons.contains_key(&select.read(FLAGS)?)
        {
            return None;
        }
        let m = self.model;
        let method = &m.md.methods[self.id];
        let d = m.md.types.get(method.declaring_type as usize)?;
        let ty = self.analysis.ty(0)?;
        if method.flags & 16 != 0
            || d.byval_type != ty
            || m.info(ty as u32)?.definition != Some(method.declaring_type)
        {
            return None;
        }
        let declared =
            m.md.fields
                .get(d.field_start as usize..d.field_start.checked_add(d.field_count)? as usize)?;
        let resolve = |i| {
            let offset = i64::try_from(self.constants.stored_bits(select, i)?).ok()?;
            let f = self.analysis.selected_field(m, offset, bytes)?;
            let field = declared.get(f.number.checked_sub(d.field_start as usize)?)?;
            let t = m.info(f.ty as u32)?;
            if t.by_ref
                || t.attributes & 0x50 != 0
                || field.type_index != f.ty
                || !match ins.operands.first()?.as_bytes().first()? {
                    b'x' => matches!(t.kind, 10 | 11) || crate::infer::reference(m, t),
                    b'w' => matches!(t.kind, 8 | 9),
                    b's' => t.kind == 12,
                    b'd' => t.kind == 13,
                    _ => false,
                }
            {
                return None;
            }
            let name = ident(&field.name);
            if declared.iter().filter(|f| ident(&f.name) == name).count() != 1 {
                return None;
            }
            Some((name, (t.kind, t.data)))
        };
        let (yes, a) = resolve(1)?;
        let (no, b) = resolve(2)?;
        if a != b || yes == no {
            return None;
        }
        let dst = reg(ins.operands.first()?)?;
        load.written(dst)?;
        Some((
            dst,
            format!("({} ? this.{yes} : this.{no})", self.branch(select)),
        ))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn example(words: &[u32], second: u8, flags: u32, offset: u32) -> String {
        let mut elf = crate::native::tests::example();
        elf[0x480..0x48b].copy_from_slice(b"Example.dll");
        for (addr, val) in [
            (0x680, 0u64),
            (0x688, 0x120000),
            (0x698, 0x80000),
            (0x6a0, 0),
            (0x6a8, u64::from(second) << 16),
            (0x6f0, 16 | (u64::from(offset) << 32)),
        ] {
            elf[addr..addr + 8].copy_from_slice(&val.to_le_bytes());
        }
        let input = crate::input::Inputs {
            elf,
            metadata: crate::metadata::tests::fixture(31, 4),
        };
        let mut m = Model::load(&input).unwrap();
        let d = &mut m.md.types[0];
        d.flags = flags;
        d.byval_type = 0;
        d.field_count = 2;
        m.md.fields[0].type_index = 1;
        m.md.fields[0].name = "a".into();
        m.md.fields.push(crate::metadata::FieldDef {
            type_index: 2,
            name: "b".into(),
            ..m.md.fields[0].clone()
        });
        m.md.methods[0].parameters[0].type_index = 1;
        m.md.methods[0].return_type = 1;
        let body = words
            .iter()
            .flat_map(|w| w.to_le_bytes())
            .collect::<Vec<_>>();
        recover_body(&m, 0, 64, false, (0x4000, &body))
            .unwrap()
            .source
    }

    #[test]
    fn only_exact_matching_fields_can_be_selected_from_the_same_base() {
        // cmp w1,#0; mov w8,#16; mov w9,#20; csel x8,x9,x8,eq;
        // ldr w0,[x0,x8]; ret
        let words = [
            0x7100003f, 0x52800208, 0x52800289, 0x9a880128, 0xb8686800, 0xd65f03c0,
        ];
        let ok = example(&words, 8, 1, 20);
        assert!(
            ok.contains("? this.b : this.a") && !ok.contains("Native."),
            "{ok}"
        );
        for (ty, flags, offset) in [
            (9, 1, 20),
            (12, 1, 20),
            (8, 0x11, 20),
            (8, 1, 18),
            (8, 1, 24),
        ] {
            assert!(example(&words, ty, flags, offset).contains("Native.ldr4"));
        }
        for (i, w) in [
            (3, 0x9a880528), // CSINC
            (3, 0x9a8a0128), // unknown second offset
            (4, 0xb8687800), // scaled index
            (4, 0xb8686820), // other base
            (4, 0xbc686800),
        ] {
            // FP load from integer field
            let mut bad = words;
            bad[i] = w;
            let text = example(&bad, 8, 1, 20);
            assert!(text.contains("Native.ldr4"), "{text}");
        }
    }
}
