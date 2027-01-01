//! Preserve the load at its original site. CSEL chooses a byte offset or address,
//! so exactly one member must be read, even when both are references.
use super::*;

impl Writer<'_> {
    // Resolve both names on the receiver's static type. A derived
    // declaration that hides a base member invalidates the projection.
    pub(in crate::emit) fn selected_names(
        &self,
        root: Id,
        fields: [usize; 2],
    ) -> Option<[String; 2]> {
        let m = self.model;
        let mut ty = self.analysis.ty(root)?;
        let [a, b] = fields;
        let names = [
            ident(&m.md.fields.get(a)?.name),
            ident(&m.md.fields.get(b)?.name),
        ];
        if names[0] == names[1] {
            return None;
        }
        let mut found = [false; 2];
        for _ in 0..16 {
            let t = m.info(ty as u32)?;
            if t.kind != 0x12 || t.by_ref {
                return None;
            }
            let owner = t.definition?;
            let d = m.md.types.get(owner as usize)?;
            if d.field_count > 1024 {
                return None;
            }
            let start = d.field_start as usize;
            let list =
                m.md.fields
                    .get(start..start.checked_add(d.field_count as usize)?)?;
            for (i, field) in list.iter().enumerate() {
                for n in 0..2 {
                    if !found[n] && ident(&field.name) == names[n] {
                        if fields[n] != start + i {
                            return None;
                        }
                        self.visible_field(owner, start + i, false)?;
                        found[n] = true;
                    }
                }
            }
            if found == [true, true] {
                return Some(names);
            }
            ty = d.parent_type;
        }
        None
    }

    // Only fold the select itself if its sole consumer is the adjacent
    // load. Otherwise compare the captured displacement at the load.
    pub(in crate::emit) fn offset_test(&self, offset: Id) -> Option<String> {
        let s = self.g.steps.get(self.at.checked_sub(1)?)?;
        let r = reg(s.ins.operands.first()?)?;
        (s.ins.mnemonic == "csel"
            && s.written(r) == Some(offset)
            && (s.ins.condition? as u8) < 14
            && self.comparisons.contains_key(&s.read(FLAGS)?)
            && self.g.uses[offset as usize] == 1
            && self.values[offset as usize] != ident_of(r, offset))
        .then(|| self.branch(s))
    }

    pub(in crate::emit) fn selected_member(
        &self,
        load: &Step,
        bytes: i64,
    ) -> Option<(Reg, String, bool)> {
        let ins = &load.ins;
        let mem = ins.memory.as_ref()?;
        let base = reg(&mem.base)?;
        // The offset can be selected before address formation or
        // LLVM may distribute the same base over both CSEL inputs.
        // Exclude sign/zero extension, shifted, pre/post and pair modes.
        let ix = if let Some(index) = &mem.index {
            if !matches!(
                ins.word & 0xffe0_fc00,
                0xb860_6800 | 0xf860_6800 | 0xbc60_6800 | 0xfc60_6800
            ) || base >= 31
                || self.analysis.root(load.read(base)?) != 0
            {
                return None;
            }
            reg(index)?
        } else if matches!(
            ins.word & 0xffc0_0000,
            0xb940_0000 | 0xf940_0000 | 0xbd40_0000 | 0xfd40_0000
        ) {
            base
        } else {
            return None;
        };
        if ix >= 31 {
            return None;
        }
        let id = load.read(ix)?;
        if self.g.uses[id as usize] != 1 {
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
            .take_while(|p| {
                matches!(p.ins.mnemonic.as_str(), "csel" | "ldr" | "movz" | "mov")
                    // An offset-mode LDP Xt,Xt2,[SP,#imm] cannot modify
                    // flags or SP. SSA identity still excludes index clobbers.
                    || p.ins.word & 0xffc0_03e0 == 0xa940_03e0
            })
            .find(|p| p.written(ix) == Some(id))?;
        if select.ins.mnemonic != "csel"
            || !select.ins.operands.first()?.starts_with('x')
            || select.ins.condition? as u8 >= 14
            || !self.comparisons.contains_key(&select.read(FLAGS)?)
            || self.values[id as usize] == ident_of(ix, id)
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
        let resolve = |i| {
            let offset = if mem.index.is_some() {
                i64::try_from(self.constants.stored_bits(select, i)?).ok()?
            } else {
                let input = reg(select.ins.operands.get(i)?)?;
                let source = select.read(input)?;
                if self.g.uses[source as usize] != 1
                    || self.values[source as usize] == ident_of(input, source)
                {
                    return None;
                }
                let p = self.g.steps[..self.at]
                    .iter()
                    .rev()
                    .take(64)
                    .find(|p| p.written(input) == Some(source))?;
                let address = crate::semantic::memory::Address::derived(p, input)?;
                if self.analysis.root(address.root) != 0 {
                    return None;
                }
                address.plus(mem.offset)?.offset
            };
            let (d, f, nested) =
                if let Some((f, nested)) = self.analysis.selected_field(m, offset, bytes) {
                    (d, f, nested)
                } else {
                    let p = crate::semantic::memory::Address::plain(0)
                        .plus(offset)?
                        .lane(bytes, 0)?;
                    let (owner, f) = crate::semantic::aggregate::inherited_reference(m, ty, p)?;
                    let d = m.md.types.get(m.info(owner as u32)?.definition? as usize)?;
                    (d, f, None)
                };
            let declared = m
                .md
                .fields
                .get(d.field_start as usize..d.field_start.checked_add(d.field_count)? as usize)?;
            let field = declared.get(f.number.checked_sub(d.field_start as usize)?)?;
            if field.type_index != f.ty || m.info(f.ty as u32)?.attributes & 0x50 != 0 {
                return None;
            }
            let mut name = ident(&field.name);
            if declared.iter().filter(|f| ident(&f.name) == name).count() != 1 {
                return None;
            }
            let t = if let Some(leaf) = nested {
                let record = m.md.types.get(m.info(f.ty as u32)?.definition? as usize)?;
                let fields = m.md.fields.get(
                    record.field_start as usize
                        ..record.field_start.checked_add(record.field_count)? as usize,
                )?;
                let member = fields.get(leaf.number.checked_sub(record.field_start as usize)?)?;
                let t = m.info(leaf.ty as u32)?;
                let suffix = ident(&member.name);
                if record.flags & 0x18 != 8
                    || record.generic_container >= 0
                    || member.type_index != leaf.ty
                    || t.attributes & 0x57 != 6
                    || fields
                        .iter()
                        .filter(|other| ident(&other.name) == suffix)
                        .count()
                        != 1
                {
                    return None;
                }
                name.push('.');
                name.push_str(&suffix);
                t
            } else {
                m.info(f.ty as u32)?
            };
            if t.by_ref
                || t.attributes & 0x50 != 0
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
            Some((name, (t.kind, t.data), crate::infer::reference(m, t)))
        };
        let (yes, a, yes_ref) = resolve(1)?;
        let (no, b, no_ref) = resolve(2)?;
        if a != b || yes == no {
            return None;
        }
        let dst = reg(ins.operands.first()?)?;
        load.written(dst)?;
        Some((
            dst,
            format!("({} ? this.{yes} : this.{no})", self.branch(select)),
            yes_ref && no_ref,
        ))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn example(words: &[u32], second: u8, flags: u32, offset: u32) -> String {
        with_first(words, 8, second, flags, offset)
    }
    fn with_first(words: &[u32], first: u8, second: u8, flags: u32, offset: u32) -> String {
        let mut elf = crate::native::tests::example();
        elf[0x480..0x48b].copy_from_slice(b"Example.dll");
        for (addr, val) in [
            (0x680, 0u64),
            (0x688, 0x120000),
            (0x698, u64::from(first) << 16),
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
    fn cbz_tests_null_only_for_matching_reference_fields() {
        // cmp w1,#0; mov w8,#16; mov w9,#24; csel x8,x9,x8,eq;
        // ldr x10,[x0,x8]; cbz x10,+12; mov x0,#1; ret; mov x0,#0; ret
        let code = [
            0x7100003f, 0x52800208, 0x52800309, 0x9a880128, 0xf868680a, 0xb400006a, 0xd2800020,
            0xd65f03c0, 0xd2800000, 0xd65f03c0,
        ];
        let text = with_first(&code, 14, 14, 1, 24);
        assert!(
            text.contains("? this.b : this.a")
                && (text.contains("is null") || text.contains("is not null")),
            "{text}"
        );
        let number = with_first(&code, 10, 10, 1, 24);
        assert!(
            number.contains("? this.b : this.a") && !number.contains("null"),
            "{number}"
        );
        for types in [(10, 14), (14, 10), (14, 0x1c)] {
            let bad = with_first(&code, types.0, types.1, 1, 24);
            assert!(
                bad.contains("Native.ldr8") && !bad.contains("is null"),
                "{bad}"
            );
        }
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

    #[test]
    fn selected_offsets_survive_independent_pair_restores() {
        // cmp w1,#0; mov w8,#16; mov w9,#20; csel x8,x9,x8,eq;
        // ldp x21,x22,[sp,#16]; ldr w0,[x0,x8]; ret
        let words = [
            0x7100003f, 0x52800208, 0x52800289, 0x9a880128, 0xa9415bf5, 0xb8686800, 0xd65f03c0,
        ];
        let ok = example(&words, 8, 1, 20);
        assert!(
            ok.contains("? this.b : this.a") && !ok.contains("Native.ldr4"),
            "{ok}"
        );
        for word in [0xa9415be8, 0xa9015bf5, 0xa9415a95, 0xa8c15bf5] {
            let mut bad = words;
            bad[4] = word;
            let text = example(&bad, 8, 1, 20);
            assert!(!text.contains("? this.b : this.a"), "{text}");
        }
    }

    #[test]
    fn updated_address_is_distinct_from_the_loaded_field() {
        // mov x9,x0; ldr w2,[x9,#20]!; add x8,x0,#16; cmp w1,#0
        let words = [
            0xaa0003e9, 0xb8414d22, 0x91004008, 0x7100003f, 0x9a880128, 0xb9400100, 0xd65f03c0,
        ];
        let good = example(&words, 8, 1, 20);
        assert!(good.contains("? this.b : this.a"), "{good}");
        for op in [0xb8414d29, 0xb8414922, 0xb8415d22, 0xb9401522] {
            let mut bad = words;
            bad[1] = op;
            assert!(!example(&bad, 8, 1, 20).contains("? this.b : this.a"));
        }
    }

    #[test]
    fn selected_addresses_need_same_receiver_and_exact_field_offset() {
        // cmp w1,#0; add x8,x0,#16; add x9,x0,#20; csel x8,x9,x8,eq;
        // ldr w0,[x8]; ret
        let words = [
            0x7100003f, 0x91004008, 0x91005009, 0x9a880128, 0xb9400100, 0xd65f03c0,
        ];
        let ok = example(&words, 8, 1, 20);
        assert!(
            ok.contains("? this.b : this.a") && !ok.contains("Native."),
            "{ok}"
        );
        // Both selected addresses can have an additional common displacement.
        let mut more = words;
        more[1] = 0x91003008;
        more[2] = 0x91004009;
        more[4] = 0xb9400500;
        assert!(example(&more, 8, 1, 20).contains("? this.b : this.a"));
        for (i, word) in [
            (1, 0x91004028),
            (2, 0x11005009),
            (2, 0x91004809),
            (3, 0x1a880128),
            (4, 0xb9400500),
        ] {
            let mut bad = words;
            bad[i] = word;
            let text = example(&bad, 8, 1, 20);
            assert!(!text.contains("? this.b : this.a"), "{text}");
        }
    }
}
