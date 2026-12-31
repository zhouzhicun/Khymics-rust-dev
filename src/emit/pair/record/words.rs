//! Reassemble two packed GPRs from SSA snapshots. Only the data paths here
//! are inspected. Constructor validation is separate and never invokes a callee.
use super::*;

const LOW: u64 = u32::MAX as u64;

impl Writer<'_> {
    // A set bit may carry data. A clear bit is proven zero. Do not use
    // a W source operand as evidence about the width of its X destination.
    fn word_mask(&self, id: Id) -> Option<u64> {
        let value = self.values.get(id as usize)?;
        if value.is_empty() || value.starts_with("Native.") || self.managed_bools.contains(&id) {
            return None;
        }
        if let Some(v) = imm(value) {
            // A signed literal alone does not tell us whether the register
            // was written as W or X. Do not guess its high half.
            return u64::try_from(v).ok();
        }
        let def = self.recent_def(id)?;
        let ops = &def.ins.operands;
        let dest = ops.first()?;
        if def.written(reg(dest)?) != Some(id) || def.ins.flow != Flow::Next {
            return None;
        }
        if self.low_word(id)
            && matches!(
                def.ins.mnemonic.as_str(),
                "ldr" | "ldrb" | "ldrh" | "sub" | "add" | "mov"
            )
        {
            return Some(LOW);
        }
        if !dest.starts_with('x') {
            return None;
        }
        match def.ins.mnemonic.as_str() {
            "ldr" if self.raw_integers.contains(&id) => Some(u64::MAX),
            "lsl" if ops.len() == 3 => {
                let n = imm(&ops[2])?;
                (32..64).contains(&n).then(|| u64::MAX << n)
            }
            "orr" if ops.len() == 4 && self.low_word(def.read(reg(&ops[1])?)?) => {
                let n = imm(ops[3].strip_prefix("lsl ")?)?;
                (32..64).contains(&n).then(|| LOW | (u64::MAX << n))
            }
            _ => None,
        }
    }

    fn materialized_halves(&self, id: Id) -> Option<[String; 2]> {
        let value = self.values.get(id as usize)?;
        if let Some(n) = imm(value) {
            let n = u64::try_from(n).ok()?;
            return Some([(n as u32).to_string(), (n >> 32).to_string()]);
        }
        let mask = if let Some(def) = self.recent_def(id) {
            if *value != ident_of(reg(def.ins.operands.first()?)?, id) {
                return None;
            }
            self.word_mask(id)?
        } else {
            // Only a local, acyclic phi of bounded, individually known
            // producers. Extract from its snapshot, never from an earlier
            // branch's expression or by reloading a mutable field.
            let block = self
                .g
                .blocks
                .get(self.g.blocks.partition_point(|b| b.ops.end <= self.at))?;
            let phi = block.phis.iter().find(|p| p.id == id)?;
            if *value != ident_of(phi.reg, id) || !(2..=8).contains(&phi.args.len()) {
                return None;
            }
            // A managed int may be negative even though a physical W write
            // clears its high bits. Do not widen a mixed W/X phi at use.
            let mut mask = 0;
            let mut narrow = false;
            for &(pred, input) in &phi.args {
                if self.g.blocks.get(pred?)?.ops.end > block.ops.start {
                    return None;
                }
                let incoming = self.word_mask(input)?;
                narrow |= incoming != 0 && incoming <= LOW;
                mask |= incoming;
            }
            if narrow && mask > LOW {
                return None;
            }
            mask
        };
        let lo = if mask & LOW == 0 {
            "0".into()
        } else {
            value.clone()
        };
        let hi = if mask >> 32 == 0 {
            "0".into()
        } else {
            format!("(unchecked((ulong)({value})) >> 32)")
        };
        Some([lo, hi])
    }

    fn integer_halves(&self, mut id: Id) -> Option<[String; 2]> {
        for _ in 0..4 {
            let Some(def) = self.recent_def(id) else {
                break;
            };
            let ops = &def.ins.operands;
            if !ops.first()?.starts_with('x') {
                break;
            }
            match def.ins.mnemonic.as_str() {
                "mov" if ops.len() == 2 && reg(&ops[1]).is_some() => {
                    id = def.read(reg(&ops[1])?)?
                }
                "orr" if ops.len() == 3 => {
                    let a = self.materialized_halves(def.read(reg(&ops[1])?)?)?;
                    let b = self.materialized_halves(def.read(reg(&ops[2])?)?)?;
                    let half = |n: usize| match (a[n].as_str(), b[n].as_str()) {
                        ("0", other) | (other, "0") => Some(other.to_owned()),
                        _ => None,
                    };
                    return Some([half(0)?, half(1)?]);
                }
                _ => break,
            }
        }
        self.materialized_halves(id)
    }

    pub(super) fn packed_constructor(&self, s: &Step, first: Reg, ty: i32) -> Option<String> {
        if self.model.pair_size(ty) != Some(16) {
            return None;
        }
        let fields = crate::layout::fields(self.model, ty)?;
        let mut members = fields.iter().filter(|f| !f.is_static);
        let mut values = Vec::with_capacity(4);
        for lane in 0..2 {
            let halves = self.integer_halves(s.read(first + lane)?)?;
            for raw in halves {
                let f = members.next()?;
                let info = self.model.info(f.ty as u32)?;
                if f.offset != 16 + 4 * values.len() as i64
                    || f.width != 4
                    || info.by_ref
                    || !matches!(info.kind, 8 | 9)
                {
                    return None;
                }
                let ty = if info.kind == 8 { "int" } else { "uint" };
                values.push((f.number, format!("unchecked(({ty})({raw}))")));
            }
        }
        if members.next().is_some() {
            return None;
        }
        self.field_constructor(ty, &values)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        input::Inputs,
        metadata::{FieldDef, Parameter},
    };

    const MAKE: [u32; 11] = [
        0x340000c2, // cbz w2,zero
        0x4b010048, // sub w8,w2,w1
        0x0b010049, // add w9,w2,w1
        0xaa098101, // orr x1,x8,x9,lsl #32
        0xd3607c49, // lsl x9,x2,#32
        0x14000004, // b join
        0xaa1f03e8, 0xaa1f03e9, 0xaa1f03e1, 0xaa080120, // orr x0,x9,x8
        0xd65f03c0,
    ];

    // A sequential value with four private Int32 fields, one real leaf
    // constructor and a caller synthesized separately from the ELF.
    fn source(code: &[u32], second_store: u32, last_offset: u32) -> String {
        let mut elf = crate::native::tests::example();
        elf[0x480..0x48b].copy_from_slice(b"Example.dll");
        let mut put = |off: usize, x: u64| elf[off..off + 8].copy_from_slice(&x.to_le_bytes());
        put(0x400, 0x410c);
        put(0x640, 0xffff_ffff_0000_0000);
        put(0x530, 4);
        put(0x538, 0x700);
        put(0x6e0, 32);
        put(0x6f0, 0x0000_0014_0000_0010);
        put(0x6f8, (u64::from(last_offset) << 32) | 24);
        for (i, kind) in [0x8011_0000, 0x0008_0001, 0x0008_0000, 0x0001_0000]
            .into_iter()
            .enumerate()
        {
            put(0x700 + i * 8, 0x780 + 16 * i as u64);
            put(0x788 + i * 16, kind);
        }
        put(0x100, (u64::from(second_store) << 32) | 0x29000801);
        put(0x108, 0xd65f03c0);
        let data = Inputs {
            elf,
            metadata: crate::metadata::tests::fixture(31, 4),
        };
        let mut m = Model::load(&data).unwrap();
        let d = &mut m.md.types[0];
        d.bitfield = 1;
        d.flags = 8;
        d.byval_type = 0;
        d.field_count = 4;
        m.md.fields = (0..4)
            .map(|i| FieldDef {
                name: format!("f{i}").into(),
                type_index: 1,
                token: 0,
            })
            .collect();
        let ctor = &mut m.md.methods[0];
        ctor.name = ".ctor".into();
        ctor.flags = 6;
        ctor.return_type = 3;
        ctor.parameters = (0..4)
            .map(|i| Parameter {
                name: format!("p{i}").into(),
                type_index: 2,
                token: 0,
            })
            .collect();
        let mut caller = ctor.clone();
        caller.name = "Make".into();
        caller.flags = 0x16;
        caller.return_type = 0;
        caller.parameters.truncate(3);
        m.md.methods.push(caller);
        m.addresses.push(None);
        let bytes: Vec<_> = code.iter().flat_map(|w| w.to_le_bytes()).collect();
        let g = Graph::build(0x1000, &bytes, |_| 0, m.return_mask(1)).unwrap();
        let facts = crate::usage::Facts::default();
        let analysis = crate::infer::Analysis::new(&g, &m, 1, &facts);
        crate::emit::render(&m, &g, 1, facts, analysis).unwrap().0
    }

    #[test]
    fn packed_words_are_widened_before_the_shift_and_sliced_after_the_join() {
        let text = source(&MAKE, 0x29011003, 28);
        assert!(text.contains("return new Example("), "{text}");
        assert!(!text.contains("Native.FromWords"), "{text}");
        assert_eq!(text.matches(" << 32").count(), 2, "{text}");
        assert!(
            text.matches("unchecked((ulong)(uint)").count() >= 3,
            "{text}"
        );
        assert_eq!(text.matches(" >> 32").count(), 2, "{text}");
    }

    #[test]
    fn overlap_unproved_high_bits_and_nontrivial_constructors_are_rejected() {
        for (i, bad) in [
            (1, 0xcb010048), // sub x8,x2,x1: not zero-extended
            (3, 0xaa097d01), // orr x1,x8,x9,lsl #31 overlaps bit 31
            (4, 0xd3618049), // lsl x9,x2,#31
            (8, 0x2a0103e1), // mov w1,w1: mixing a possibly signed W with an X phi
            (7, 0xd2800029), // mov x9,#1 overlaps the lower half on one path
        ] {
            let mut code = MAKE;
            code[i] = bad;
            let text = source(&code, 0x29011003, 28);
            assert!(text.contains("Native.FromWords<"), "{i}: {text}");
        }
        for (store, offset) in [
            (0x94000001, 28), // calls another method
            (0x29001003, 28), // overwrites first two fields
            (0x29011003, 24), // overlap in metadata
        ] {
            let text = source(&MAKE, store, offset);
            assert!(!text.contains("return new Example("), "{text}");
        }
    }
}
