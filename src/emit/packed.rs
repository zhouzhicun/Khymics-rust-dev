//! IL2CPP can coalesce adjacent stores or consume part of an integer
//! field. Decode the little-endian pieces only with exact layout evidence.
mod clear;
mod copy;
mod float_words;
mod selected;
mod transfer;
use super::*;
use crate::graph::Block;
use crate::infer::{Field, Span};

pub(super) fn literal(kind: u8, bits: u128) -> Option<String> {
    Some(match kind {
        2 if bits <= 1 => (bits != 0).to_string(),
        3 => format!("(char){bits}"),
        4 => (bits as i8).to_string(),
        5 | 7 => bits.to_string(),
        6 => (bits as i16).to_string(),
        8 => (bits as i32).to_string(),
        9 => format!("{bits}U"),
        10 => format!("{}L", bits as i64),
        11 => format!("{bits}UL"),
        12 => {
            let v = f32::from_bits(bits as u32);
            if !v.is_finite() {
                return None;
            }
            format!("{v:?}F")
        }
        13 => {
            let v = f64::from_bits(bits as u64);
            if !v.is_finite() {
                return None;
            }
            format!("{v:?}D")
        }
        _ => return None,
    })
}
pub(super) fn signed_word(text: &str, bits: u128) -> Option<i32> {
    let raw = u32::from_str_radix(text.strip_prefix("0x")?, 16).ok()?;
    (raw == bits as u32 && raw > i32::MAX as u32).then_some(raw as i32)
}
fn unsigned(width: i64) -> Option<&'static str> {
    Some(match width {
        1 => "byte",
        2 => "ushort",
        4 => "uint",
        8 => "ulong",
        _ => return None,
    })
}
pub(super) fn integer_bits(kind: u8, member: &str, width: i64) -> Option<String> {
    Some(match kind {
        2 => format!("({member} ? 1U : 0U)"),
        3..=11 => format!("unchecked(({}){member})", unsigned(width)?),
        12 => format!("unchecked((uint)System.BitConverter.SingleToInt32Bits({member}))"),
        13 => format!("unchecked((ulong)System.BitConverter.DoubleToInt64Bits({member}))"),
        _ => return None,
    })
}
// The managed type of an enum must survive a packed store. Only use
// the underlying integral representation after corroborating its width.
fn storage(m: &Model<'_>, f: &Field, kind: u8) -> Option<u8> {
    if kind != 0x11 {
        return Some(kind);
    }
    let inner = m.info(crate::infer::enum_storage(m, f.ty)? as u32)?;
    (crate::layout::width(m, inner) == Some(f.width)).then_some(inner.kind)
}
fn member_literal(m: &Model<'_>, f: &Field, kind: u8, bits: u128) -> Option<String> {
    let value = literal(storage(m, f, kind)?, bits)?;
    Some(if kind == 0x11 {
        format!("unchecked(({})({value}))", m.ty(f.ty))
    } else {
        value
    })
}
impl Writer<'_> {
    /// A single STP may clear a struct, including all its padding. Match
    /// the whole footprint at once, before considering individual lanes.
    /// Do not combine distinct stores or move any following write barrier.
    pub(super) fn clear_pair(&self, s: &Step, bytes: i64) -> Option<String> {
        let ins = &s.ins;
        let zero = match bytes {
            4 => "wzr",
            8 => "xzr",
            _ => return None,
        };
        if ins.mnemonic != "stp" || ins.operands.first()? != zero || ins.operands.get(1)? != zero {
            return None;
        }
        let mem = ins.memory.as_ref()?;
        if mem.writeback
            || mem.post_index
            || mem.index.is_some()
            || self.stack.get(&ins.pc).is_some()
        {
            return None;
        }
        let (name, _) = self.whole_record(s, bytes * 2, true)?;
        Some(format!("this.{name} = default;"))
    }

    fn whole_record(&self, s: &Step, width: i64, store: bool) -> Option<(String, i32)> {
        let m = self.model;
        let span = self.analysis.span(m, s, 0, width)?;
        let [f] = span.fields.as_slice() else {
            return None;
        };
        if span.root != 0 || span.delta != 0 || f.width != width {
            return None;
        }
        self.record_member(f, store)
    }

    fn record_member(&self, f: &Field, store: bool) -> Option<(String, i32)> {
        let m = self.model;
        let method = &m.md.methods[self.id];
        if method.flags & 16 != 0 {
            return None;
        }
        let owner = m.typedef(method.declaring_type);
        let ty = self.analysis.ty(0)?;
        let declared = m.md.fields.get(
            owner.field_start as usize..owner.field_start.checked_add(owner.field_count)? as usize,
        )?;
        let ordinal = f.number.checked_sub(owner.field_start as usize)?;
        let field = declared.get(ordinal)?;
        let info = m.info(field.type_index as u32)?;
        if owner.generic_container >= 0
            || owner.byval_type != ty
            || m.info(ty as u32)?.definition != Some(method.declaring_type)
            || f.ty != field.type_index
            || info.attributes & 0x50 != 0
            || store && info.attributes & 0x20 != 0
            || !crate::layout::complete_value(m, info, f.width)
        {
            return None;
        }
        let name = ident(&field.name);
        if declared.iter().filter(|v| ident(&v.name) == name).count() != 1 {
            return None;
        }
        Some((name, f.ty))
    }

    // A vector store can initialize an entire embedded record. Emit a
    // tuple of its public scalar fields without invoking a constructor.
    // No field may overlap, skip padding or use an open type parameter.
    fn constant_record(&self, s: &Step, bytes: i64, bits: u128) -> Option<String> {
        if !matches!(s.ins.mnemonic.as_str(), "str" | "stur") || !matches!(bytes, 8 | 16) {
            return None;
        }
        let (outer, ty) = self.whole_record(s, bytes, true)?;
        let m = self.model;
        let fields = crate::layout::fields(m, ty)?;
        let mut next = 16;
        let mut names = Vec::new();
        let mut values = Vec::new();
        for f in fields.iter().filter(|f| !f.is_static) {
            let def = m.md.fields.get(f.number)?;
            let value = m.info(f.ty as u32)?;
            if f.offset != next
                || !(1..=8).contains(&f.width)
                || next + f.width > bytes + 16
                || value.by_ref
                || !matches!(value.kind, 2..=13)
                || m.info(def.type_index as u32)?.attributes & 0x77 != 6
            {
                return None;
            }
            let name = format!("this.{outer}.{}", ident(&def.name));
            if names.contains(&name) {
                return None;
            }
            let raw = (bits >> ((next - 16) * 8)) & ((1u128 << (f.width * 8)) - 1);
            values.push(literal(value.kind, raw)?);
            names.push(name);
            next += f.width;
        }
        if next != bytes + 16 || names.len() < 2 {
            return None;
        }
        Some(if bits == 0 {
            format!("this.{outer} = default;")
        } else {
            format!("({}) = ({});", names.join(", "), values.join(", "))
        })
    }

    fn pieces(&self, span: &Span) -> Option<Vec<(String, u8)>> {
        let object = self.values.get(span.root as usize)?;
        if object.is_empty() {
            return None;
        }
        let mut pieces = Vec::with_capacity(span.fields.len());
        for f in &span.fields {
            let name = ident(&self.model.md.fields.get(f.number)?.name);
            let info = self.model.info(f.ty as u32)?;
            if info.by_ref || !(1..=8).contains(&f.width) {
                return None;
            }
            let member = format!("{}.{name}", guarded(object));
            if pieces.iter().any(|(prev, _)| *prev == member) {
                return None;
            }
            pieces.push((member, info.kind));
        }
        Some(pieces)
    }
    fn scalar_slice(
        &self,
        bytes: i64,
        f: &Field,
        delta: i64,
        name: &str,
        kind: u8,
    ) -> Option<String> {
        if f.width == bytes {
            // A raw integer register reading a float observes its bits.
            return match kind {
                12 => integer_bits(kind, name, bytes),
                13 => Some(format!("System.BitConverter.DoubleToInt64Bits({name})")),
                _ => None,
            };
        }
        let enum_ = kind == 0x11
            && self
                .model
                .info(f.ty as u32)?
                .definition
                .is_some_and(|d| self.model.typedef(d).bitfield & 2 != 0);
        if !matches!(kind, 3..=11) && !enum_ {
            return None;
        }
        let cast = unsigned(bytes)?;
        let value = if delta == 0 {
            name.to_string()
        } else {
            format!("(({}){name} >> {})", unsigned(f.width)?, delta * 8)
        };
        Some(format!("unchecked(({cast}){value})"))
    }
    pub(super) fn packed(&mut self, s: &Step, n: usize, bytes: i64, c: &mut Code) -> Option<()> {
        let operand = s.ins.operands.get(n)?;
        let load = s.ins.op == Op::Load;
        if !load
            && !self.field_copies.is_empty()
            && let Some(statement) = self.field_copies.remove(&(s.ins.pc, n))
        {
            c.body.push(statement);
            return Some(());
        }
        let span = self.analysis.span(self.model, s, n, bytes)?;
        if matches!(
            (operand.as_bytes().first(), bytes),
            (Some(b's'), 4) | (Some(b'd'), 8)
        ) && span.root == 0
            && span.fields.len() == 1
            && span.fields[0].width > bytes
            && self.float_leaf(s, n, bytes, &span, c).is_some()
        {
            return Some(());
        }
        if bytes == 8
            && span.fields.len() == 2
            && operand.starts_with('d')
            && self.float_word(s, n, &span, c).is_some()
        {
            return Some(());
        }
        if load {
            if span.fields.len() > 1 && self.copy_load(s, n, bytes, c, &span).is_some() {
                return Some(());
            }
            if !operand.starts_with(['x', 'w']) || bytes > 8 {
                return None;
            }
        }
        if !load
            && n == 0
            && span.fields.len() == 1
            && let Some(bits) = self.constants.stored_bits(s, n)
            && let Some(stmt) = self.constant_record(s, bytes, bits)
        {
            c.body.push(stmt);
            return Some(());
        }
        let pieces = self.pieces(&span)?;
        if load {
            let dst = reg(operand)?;
            let value = if let [f] = span.fields.as_slice() {
                self.scalar_slice(bytes, f, span.delta, &pieces[0].0, pieces[0].1)?
            } else {
                let cast = if bytes == 8 { "ulong" } else { "uint" };
                let mut rhs = Vec::new();
                for ((member, kind), f) in pieces.iter().zip(&span.fields) {
                    let raw = integer_bits(storage(self.model, f, *kind)?, member, f.width)?;
                    let shift = (f.offset - span.fields[0].offset) * 8;
                    rhs.push(format!("(({cast}){raw} << {shift})"));
                }
                format!("({})", rhs.join(" | "))
            };
            // Extend only the completed little-endian value. A write to
            // Wd clears the upper 32 bits even for a signed byte/halfword.
            let signed = match s.ins.mnemonic.as_str() {
                "ldrsb" | "ldursb" => Some("sbyte"),
                "ldrsh" | "ldursh" => Some("short"),
                "ldrsw" | "ldursw" | "ldpsw" => Some("int"),
                _ => None,
            };
            let value = if let Some(cast) = signed {
                let dest = if operand.starts_with('w') {
                    "uint"
                } else {
                    "long"
                };
                format!("unchecked(({dest})({cast}){value})")
            } else {
                value
            };
            self.raw_integers.insert(s.written(dst)?);
            self.assign(s, dst, value, true, c);
        } else {
            if span.fields.len() < 2 {
                return None;
            }
            let bits = self.constants.stored_bits(s, n)?;
            let mut values = Vec::new();
            let mut names = Vec::new();
            for ((member, kind), f) in pieces.into_iter().zip(&span.fields) {
                let shift = (f.offset - span.fields[0].offset) * 8;
                let value = (bits >> shift) & ((1u128 << (8 * f.width)) - 1);
                names.push(member);
                values.push(member_literal(self.model, f, kind, value)?);
            }
            // Do not commit a prefix if a later piece is unknown.
            c.body
                .push(format!("({}) = ({});", names.join(", "), values.join(", ")));
        }
        Some(())
    }

    /// AAPCS64 returns a non-HFA 16-byte aggregate in x0:x1. Prove that
    /// both words from one LDP reach the return unchanged and in order.
    pub(super) fn aggregate_return(&self, b: &Block, i: usize) -> Option<String> {
        if !b.edges.is_empty() || !(2..=6).contains(&(b.ops.end - i)) {
            return None;
        }
        let (load, rest) = self.g.steps[i..b.ops.end].split_first()?;
        let (ret, moves) = rest.split_last()?;
        if ret.ins.flow != Flow::Return
            || ret.ins.word != 0xd65f03c0
            || load.ins.memory.as_ref().is_some_and(|mem| mem.writeback)
            || !matches!(load.ins.mnemonic.as_str(), "ldp" | "ldnp")
            || crate::stack::layout(&load.ins) != (Some((8, 2)))
        {
            return None;
        }
        let general = |v: &String| reg(v).filter(|&r| r < 30 && v.starts_with('x'));
        let mut halves = [0u8; 30];
        for n in 0..2 {
            halves[general(load.ins.operands.get(n)?)? as usize] = n as u8 + 1;
        }
        for s in moves {
            let [to, from] = s.ins.operands.as_slice() else {
                return None;
            };
            if s.ins.mnemonic != "mov" {
                return None;
            }
            let source = halves[general(from)? as usize];
            if source == 0 {
                return None;
            }
            halves[general(to)? as usize] = source;
        }
        if halves[..2] != [1, 2] {
            return None;
        }
        let (member, ty) = self.managed_access(load, 0, 16)?;
        let info = self.model.info(ty as u32)?;
        let result = self
            .model
            .info(self.model.md.methods[self.id].return_type as u32)?;
        if info.by_ref
            || result.by_ref
            || !matches!(info.kind, 0x11 | 0x15)
            || info.kind != result.kind
            || info.data != result.data
            || self.model.hfa(ty).is_some()
        {
            return None;
        }
        Some(format!("return {member};"))
    }
}
#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn enum_pieces_keep_the_declared_type_and_exact_backing_width() {
        for (kind, expected) in [
            (8u64, Some("unchecked((Mode)(-1))")),
            (9, Some("unchecked((Mode)(4294967295U))")),
            (12, None), // a float is not an enum backing type
            (6, None),  // field and registration say four bytes
        ] {
            let mut elf = crate::native::tests::example();
            elf[0x480..0x48b].copy_from_slice(b"Example.dll");
            elf[0x688..0x690].copy_from_slice(&0x8011_0000u64.to_le_bytes());
            elf[0x698..0x6a0].copy_from_slice(&(kind << 16).to_le_bytes());
            elf[0x6e0] = 20;
            let input = crate::input::Inputs {
                elf,
                metadata: crate::metadata::tests::fixture(31, 4),
            };
            let mut m = Model::load(&input).unwrap();
            let d = &mut m.md.types[0];
            d.name = "Mode".into();
            d.bitfield = 3;
            d.generic_container = -1;
            d.byval_type = 0;
            d.field_start = 0;
            d.field_count = 1;
            m.md.fields[0].type_index = 1;
            m.md.fields[0].name = "value__".into();
            let mut f = Field {
                number: 1,
                ty: 0,
                width: 4,
                offset: 16,
                is_static: false,
            };
            assert_eq!(
                member_literal(&m, &f, 0x11, 0xffff_ffff).as_deref(),
                expected
            );
            let shape = copy::copy_kind(&m, &f);
            if expected.is_some() {
                assert_eq!(shape, Some(copy::Piece::Enumeration(0, kind as u8)));
                assert_ne!(shape, Some(copy::Piece::Enumeration(1, kind as u8)));
                assert_ne!(shape, Some(copy::Piece::Primitive(kind as u8)));
            } else {
                assert!(shape.is_none());
            }
            f.width = 8;
            assert!(copy::copy_kind(&m, &f).is_none());
            assert_eq!(storage(&m, &f, 0x11), None);
            f.width = 4;
            m.md.fields[0].name = "Other".into();
            assert_eq!(storage(&m, &f, 0x11), None);
            m.md.fields[0].name = "value__".into();
            m.md.types[0].bitfield = 1;
            assert_eq!(storage(&m, &f, 0x11), None);
        }
    }
    #[test]
    fn signed_store_demands_matching_low_word_and_literal() {
        assert_eq!(signed_word("0xffffffff", u64::MAX.into()), Some(-1));
        assert_eq!(signed_word("0x80000000", 1 << 31), Some(i32::MIN));
        assert_eq!(signed_word("0x7fffffff", 0x7fffffff), None);
        assert_eq!(signed_word("0x80000000", 0), None);
        assert_eq!(signed_word("0xffffffffU", 0xffffffff), None);
    }

    #[test]
    fn split_signed_and_float_bits_without_normalizing_invalid_values() {
        assert_eq!(literal(8, 0xffff_ffff).as_deref(), Some("-1"));
        assert_eq!(literal(12, 0xbf800000).as_deref(), Some("-1.0F"));
        assert_eq!(literal(12, 0x80000000).as_deref(), Some("-0.0F"));
        assert_eq!(literal(12, 0x7fc00003), None);
        assert_eq!(literal(2, 2), None);
    }
}
