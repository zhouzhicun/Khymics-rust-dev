//! Evaluate exact bit patterns, indexed by SSA definition. Only declared
//! inputs are queried. Missing operands, joins and call outputs stop folding.
use crate::arm64::{FieldKind, VectorImmediate, register_bits};
use crate::graph::{Id, Reg, Step, reg};
use std::collections::HashMap;

#[derive(Default)]
pub(crate) struct Constants(HashMap<Id, u128>);
fn mask(bits: u16) -> u128 {
    u128::MAX >> (128 - bits)
}
fn broadcast(layout: &str, value: u128) -> Option<u128> {
    let (_, shape) = layout.split_once('.')?;
    let bits = match shape.as_bytes().last()? {
        b'b' => 8,
        b'h' => 16,
        b's' => 32,
        b'd' => 64,
        _ => return None,
    };
    let lanes = shape[..shape.len() - 1].parse::<u16>().ok()?;
    if lanes * bits != register_bits(layout)? {
        return None;
    }
    Some((0..lanes).fold(0, |v, i| v | ((value & mask(bits)) << (bits * i))))
}
// AArch64 AdvSIMD FMOV immediate. The exponent is encoded as a biased
// three-bit number with its high bit inverted. Reject the reserved 1D form.
fn vector_float(word: u32, layout: &str) -> Option<u128> {
    if word & 0x9ff8_fc00 != 0x0f00_f400 {
        return None;
    }
    let (width, fraction, bias) = match ((word >> 29) & 3, layout.split_once('.')?.1) {
        (0, "2s") | (2, "4s") => (32, 23, 127),
        (3, "2d") => (64, 52, 1023),
        _ => return None,
    };
    let imm = u128::from(((word >> 16) & 7) << 5 | ((word >> 5) & 31));
    let sign = (imm >> 7) << (width - 1);
    let exponent = (bias - 3 + (((imm >> 4) & 7) ^ 4)) << fraction;
    broadcast(layout, sign | exponent | ((imm & 15) << (fraction - 4)))
}
impl Constants {
    pub(crate) fn literal(&mut self, id: Id, bits: u128) {
        self.0.insert(id, bits);
    }
    pub(crate) fn vector_bits(&self, id: Id) -> Option<String> {
        let value = *self.0.get(&id)?;
        Some(format!(
            "Native.VectorBits(0x{:x}UL, 0x{:x}UL)",
            value as u64,
            value >> 64
        ))
    }
    pub(crate) fn is_zero(&self, id: Id) -> bool {
        self.0.get(&id) == Some(&0)
    }
    pub(crate) fn bits(&self, id: Id) -> Option<u128> {
        self.0.get(&id).copied()
    }
    pub(crate) fn stored_bits(&self, step: &Step, n: usize) -> Option<u128> {
        let r = step.ins.operands.get(n)?;
        let bits = if matches!(r.as_str(), "xzr" | "wzr") {
            0
        } else {
            self.bits(step.read(reg(r)?)?)?
        };
        Some(bits)
    }
    pub(crate) fn stored_float(&self, step: &Step, n: usize, bytes: i64) -> Option<String> {
        Self::float_literal(self.stored_bits(step, n)?, bytes)
    }
    pub(crate) fn scalar_float(&self, id: Id, width: u8) -> Option<String> {
        Self::float_literal(*self.0.get(&id)?, i64::from(width) / 8)
    }
    // FMOV writes the low bits of the register and clears every higher
    // bit. The scalar consumer can request a different view of those bits.
    pub(crate) fn crossed_literal(&self, id: Id, width: u8) -> Option<String> {
        // Only D -> S can expose a NaN after a change of width. Retain
        // every bit, including the sign and payload of that low word.
        let bits = *self.0.get(&id)? as u32;
        if width == 32 && f32::from_bits(bits).is_nan() {
            return Some(format!(
                "System.BitConverter.Int32BitsToSingle(unchecked((int)0x{bits:x}U))"
            ));
        }
        self.moved_literal(id, width)
    }
    fn moved_literal(&self, id: Id, width: u8) -> Option<String> {
        let bits = *self.0.get(&id)?;
        Self::format_float(bits, width, true)
    }
    pub(crate) fn float_literal(bits: u128, bytes: i64) -> Option<String> {
        Self::format_float(
            bits,
            match bytes {
                4 => 32,
                8 => 64,
                _ => return None,
            },
            false,
        )
    }
    fn format_float(bits: u128, width: u8, moved: bool) -> Option<String> {
        let (kind, raw) = match width {
            32 => (12, u64::from(bits as u32)),
            64 => (13, bits as u64),
            _ => return None,
        };
        if let Some(name) = crate::named::exact(kind, raw) {
            return Some(name.to_owned());
        }
        // Preserve the existing finite-only evidence required for table
        // and packed-memory recovery. FMOV can also prove infinities.
        let (number, ty) = if width == 32 {
            (f64::from(f32::from_bits(raw as u32)), "float")
        } else {
            (f64::from_bits(raw), "double")
        };
        if number.is_nan() || !moved && !number.is_finite() {
            return None;
        }
        if number.is_infinite() {
            let sign = if number.is_sign_negative() {
                "Negative"
            } else {
                "Positive"
            };
            return Some(format!("{ty}.{sign}Infinity"));
        }
        Some(if width == 32 {
            format!("{:?}{}", number as f32, if moved { 'f' } else { 'F' })
        } else {
            format!("{number:?}{}", if moved { 'd' } else { 'D' })
        })
    }
    fn evaluate(&self, step: &Step, dst: Reg) -> Option<u128> {
        let ins = &step.ins;
        let args = &ins.operands;
        let read = |r: Reg| self.0.get(&step.read(r)?).copied();
        let input = |n: usize| -> Option<u128> {
            let a = args.get(n)?;
            if a == "xzr" || a == "wzr" {
                return Some(0);
            }
            if let Some(raw) = a.strip_prefix("#0x") {
                return u128::from_str_radix(raw, 16).ok();
            }
            if a.contains('[') {
                return None;
            }
            Some(read(reg(a)?)? & mask(register_bits(a)?))
        };
        let name = args.first()?;
        let width = register_bits(name)?;
        if let Some(value) = VectorImmediate::from_word(ins.word) {
            return value.eval(read(dst));
        }
        if let Some(shift) = ins.simd_shift {
            return Some(shift.eval(input(1)?, input(2)?));
        }
        if let Some(field) = ins.bitfield {
            let old = if field.kind == FieldKind::Insert {
                read(dst)? as u64
            } else {
                0
            };
            return Some(u128::from(field.eval(input(1)? as u64, old)));
        }
        if ins.mnemonic == "fmov"
            && name.starts_with(['s', 'd'])
            && args.get(1)?.starts_with(['x', 'w'])
        {
            return Some(input(1)? & mask(width));
        }
        if name.starts_with('v') {
            return match (ins.mnemonic.as_str(), args.len()) {
                ("fmov", 2) => vector_float(ins.word, name),
                ("dup", 2) if args[1].starts_with(['x', 'w']) => broadcast(name, input(1)?),
                ("mov", 2) if name.ends_with(".16b") => input(1),
                _ => None,
            };
        }
        if !name.starts_with(['x', 'w']) {
            return None;
        }
        let val = match ins.mnemonic.as_str() {
            "movz" | "movn" | "movk" => {
                let shift = ((ins.word >> 21) & 3) * 16;
                let field = u128::from((ins.word >> 5) & 0xffff) << shift;
                match ins.mnemonic.as_str() {
                    "movz" => field,
                    "movn" => !field,
                    _ => (read(dst)? & !(0xffff << shift)) | field,
                }
            }
            "mov" if args.len() == 2 => input(1)?,
            "add" | "sub" | "mul" | "orr" | "and" | "eor" if args.len() == 3 => {
                let a = input(1)?;
                let b = input(2)?;
                match ins.mnemonic.as_str() {
                    "add" => a.wrapping_add(b),
                    "sub" => a.wrapping_sub(b),
                    "mul" => a.wrapping_mul(b),
                    "orr" => a | b,
                    "and" => a & b,
                    _ => a ^ b,
                }
            }
            _ => return None,
        };
        Some(val & mask(width))
    }
    pub(crate) fn fold(&mut self, step: &Step, r: Reg) -> Option<String> {
        let id = step.written(r)?;
        let value = self.evaluate(step, r)?;
        self.0.insert(id, value);
        if step.ins.mnemonic == "fmov" && step.ins.operands[0].starts_with('v') {
            return self.vector_bits(id);
        }
        if step.ins.mnemonic == "fmov" {
            return self.moved_literal(
                id,
                if step.ins.operands[0].starts_with('s') {
                    32
                } else {
                    64
                },
            );
        }
        if step.ins.simd_shift.is_some()
            || (step.ins.operands[0].starts_with('v')
                && VectorImmediate::from_word(step.ins.word).is_some()
                && (step.ins.operands.len() > 2 || step.ins.mnemonic != "movi"))
        {
            return self.vector_bits(id);
        }
        if r >= 32
            || step.ins.mnemonic == "mov"
            || (step.ins.mnemonic == "movz" && step.ins.word & (3 << 21) == 0)
        {
            return None;
        }
        Some(if value <= 100 {
            value.to_string()
        } else {
            format!("0x{value:x}")
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::graph::Graph;
    fn eval(code: &[u32]) -> Option<String> {
        let g = Graph::build(
            0,
            &code
                .iter()
                .flat_map(|w| w.to_le_bytes())
                .collect::<Vec<_>>(),
            |_| 0,
            0,
        )
        .unwrap();
        let mut c = Constants::default();
        let mut result = None;
        for s in g.steps {
            result = s
                .ins
                .operands
                .first()
                .and_then(|a| reg(a))
                .and_then(|r| c.fold(&s, r))
        }
        result
    }
    #[test]
    fn advsimd_float_immediate_matches_all_encoded_lanes() {
        for imm in 0..=255u32 {
            let op = 0x0f00_f400 | ((imm >> 5) << 16) | ((imm & 31) << 5);
            // Independent arithmetic reference for the 8-bit FP encoding.
            let sign = if imm & 128 == 0 { 1.0 } else { -1.0 };
            let power = [1, 2, 3, 4, -3, -2, -1, 0][((imm >> 4) & 7) as usize];
            let value = sign * (1.0 + f64::from(imm & 15) / 16.0) * 2.0f64.powi(power);
            let s = u128::from((value as f32).to_bits());
            let d = u128::from(value.to_bits());
            let pair = s | s << 32;
            assert_eq!(vector_float(op, "v0.2s"), Some(pair));
            assert_eq!(vector_float(op | 1 << 30, "v0.4s"), Some(pair | pair << 64));
            assert_eq!(vector_float(op | 3 << 29, "v0.2d"), Some(d | d << 64));
            assert_eq!(vector_float(op | 1 << 29, "v0.1d"), None);
            assert_eq!(vector_float(op, "v0.2d"), None);
            assert_eq!(vector_float(op | 1 << 11, "v0.2s"), None);
        }
    }
    #[test]
    fn vector_shift_uses_original_control() {
        // movi v17.4s,#3 ; movi v20.4s,#1 ; ushl v20.4s,v17.4s,v20.4s
        assert_eq!(
            eval(&[0x4f000471, 0x4f000434, 0x6eb44634]).as_deref(),
            Some("Native.VectorBits(0x600000006UL, 0x600000006UL)")
        );
    }
    #[test]
    fn movk_and_32_bit_truncation() {
        assert_eq!(eval(&[0x52800020, 0x72a00040]).as_deref(), Some("0x20001"));
        assert_eq!(eval(&[0x12800000, 0x11000400]).as_deref(), Some("0"));
        assert_eq!(eval(&[0x52800020, 0x94000001, 0x11000400]), None);
    }
}

#[test]
fn simd_modified_immediate_propagates_to_the_next_ssa_read() {
    use crate::graph::Graph;
    // movi v0.16b,#255 ; bic v0.4h,#255,lsl #8
    let code = [0x4f07e7e0u32, 0x2f07b7e0, 0xd65f03c0]
        .into_iter()
        .flat_map(u32::to_le_bytes)
        .collect::<Vec<_>>();
    let g = Graph::build(0, &code, |_| 0, 0).unwrap();
    let mut constants = Constants::default();
    constants.fold(&g.steps[0], 32);
    assert_eq!(
        constants.fold(&g.steps[1], 32).as_deref(),
        Some("Native.VectorBits(0xff00ff00ff00ffUL, 0x0UL)")
    );
}

#[test]
fn movi_splat_passes_a_scalar_in_the_low_bits_only() {
    use crate::graph::{Graph, V0};
    let code = [0x0f026440u32, 0xd65f03c0]
        .into_iter()
        .flat_map(u32::to_le_bytes)
        .collect::<Vec<_>>();
    let g = Graph::build(0, &code, |_| 0, 0).unwrap();
    let mut c = Constants::default();
    let s = &g.steps[0];
    c.fold(s, V0);
    let id = s.written(V0).unwrap();
    assert_eq!(c.scalar_float(id, 32).as_deref(), Some("32.0F"));
    assert_ne!(c.scalar_float(id, 64).as_deref(), Some("32.0D"));
}

#[test]
fn managed_constants_match_both_register_and_memory_views() {
    let mut c = Constants::default();
    for (width, bits, name) in [
        (32, 0xff7fffff, "float.MinValue"),
        (32, 0x7f7fffff, "float.MaxValue"),
        (32, 1, "float.Epsilon"),
        (32, 0x80000001, "(-float.Epsilon)"),
        (64, 0xffefffffffffffff, "double.MinValue"),
        (64, 0x7fefffffffffffff, "double.MaxValue"),
        (64, 1, "double.Epsilon"),
        (64, 0x8000000000000001, "(-double.Epsilon)"),
        (32, 0x40490fdb, "global::System.MathF.PI"),
        (64, 0x400921fb54442d18, "global::System.Math.PI"),
    ] {
        c.literal(1, bits);
        assert_eq!(c.crossed_literal(1, width).as_deref(), Some(name));
        assert_eq!(c.scalar_float(1, width).as_deref(), Some(name));
        assert_ne!(c.scalar_float(1, 96 - width).as_deref(), Some(name));
    }
    for bits in [0x7f7ffffe, 2, 0x40490fda, 0x34000000, 0x80000000] {
        let value = Constants::float_literal(bits, 4).unwrap();
        assert_eq!(
            value
                .strip_suffix('F')
                .unwrap()
                .parse::<f32>()
                .unwrap()
                .to_bits(),
            bits as u32
        );
    }
    c.literal(1, 0xffc01234);
    assert!(c.crossed_literal(1, 32).unwrap().contains("0xffc01234U"));
}
