//! IL2CPP can coalesce adjacent stores or consume part of an integer
//! field. Decode the little-endian pieces only with exact layout evidence.
mod copy;
use super::*;
use crate::graph::Block;
use crate::infer::{Field, Span};

fn literal(kind: u8, bits: u128) -> Option<String> {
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
impl Writer<'_> {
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
        if load {
            if span.fields.len() > 1 && self.copy_load(s, n, bytes, c, &span).is_some() {
                return Some(());
            }
            if !operand.starts_with(['x', 'w']) || bytes > 8 {
                return None;
            }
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
                    let raw = integer_bits(*kind, member, f.width)?;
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
                values.push(literal(kind, value)?);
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
    fn split_signed_and_float_bits_without_normalizing_invalid_values() {
        assert_eq!(literal(8, 0xffff_ffff).as_deref(), Some("-1"));
        assert_eq!(literal(12, 0xbf800000).as_deref(), Some("-1.0F"));
        assert_eq!(literal(12, 0x80000000).as_deref(), Some("-0.0F"));
        assert_eq!(literal(12, 0x7fc00003), None);
        assert_eq!(literal(2, 2), None);
    }
}
