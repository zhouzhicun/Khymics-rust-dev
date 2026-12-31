//! Scalar arithmetic whose C# spelling depends on the exact ISA operation.
use super::*;
use crate::arm64::Instruction;

// The sign changes of FMSUB, FNMADD, FNMSUB apply to inputs to a
// *single* rounding. Using multiplication and addition separately loses
// cancellation and can overflow even when the fused result is finite.
pub(super) fn floating(
    ins: &Instruction,
    a: &str,
    b: &str,
    third: impl FnOnce() -> String,
) -> Option<String> {
    let dst = ins.operands.first()?;
    let lane = dst.as_bytes().first()?;
    let fp = match lane {
        b's' => "float",
        b'd' => "double",
        _ => return None,
    };
    if !ins
        .operands
        .iter()
        .all(|x| x.as_bytes().first() == Some(lane) && reg(x).is_some())
    {
        return None;
    }
    let op = ins.mnemonic.as_str();
    match (op, ins.operands.len()) {
        ("fsqrt", 2) => Some(format!("{fp}.Sqrt(({fp})({a}))")),
        ("fabd", 3) => Some(format!("{fp}.Abs(({fp})({a}) - ({fp})({b}))")),
        ("fnmul", 3) => Some(format!("(-(({fp})({a}) * ({fp})({b})))")),
        ("fmadd" | "fmsub" | "fnmadd" | "fnmsub", 4) => {
            let x = if matches!(op, "fmsub" | "fnmadd") {
                "-"
            } else {
                ""
            };
            let z = if matches!(op, "fnmadd" | "fnmsub") {
                "-"
            } else {
                ""
            };
            Some(format!(
                "{fp}.FusedMultiplyAdd({x}({fp})({a}), ({fp})({b}), {z}({fp})({}))",
                third()
            ))
        }
        _ => None,
    }
}

// GPR fixed point forms only. A SIMD scalar with an integer in the low
// bits of S or D needs a bit reinterpretation, not a numeric cast.
// With 1..64 fractional bits, every nonzero integer scaled down this way
// remains normal even at single precision. In the other direction FP
// overflow under ScaleB is already outside the integer saturation bounds.
pub(super) fn fixed(ins: &Instruction, a: &str) -> Option<String> {
    let [dst, src, scale] = ins.operands.as_slice() else {
        return None;
    };
    let (int, float, signed, to_fp) = match ins.mnemonic.as_str() {
        "scvtf" | "ucvtf" => (src, dst, ins.mnemonic == "scvtf", true),
        "fcvtzs" | "fcvtzu" => (dst, src, ins.mnemonic == "fcvtzs", false),
        _ => return None,
    };
    let fp = match float.as_bytes().first()? {
        b's' => "float",
        b'd' => "double",
        _ => return None,
    };
    let (ty, bits) = match (int.as_bytes().first()?, signed) {
        (b'w', true) => ("int", 32),
        (b'w', false) => ("uint", 32),
        (b'x', true) => ("long", 64),
        (b'x', false) => ("ulong", 64),
        _ => return None,
    };
    let n = imm(scale)?;
    if !(1..=bits).contains(&n) || reg(float).is_none() || reg(int).is_none() {
        return None;
    }
    Some(if to_fp {
        format!("{fp}.ScaleB(unchecked(({fp})({ty})({a})), -{n})")
    } else {
        format!("{fp}.ConvertToInteger<{ty}>({fp}.ScaleB(({fp})({a}), {n}))")
    })
}

impl Writer<'_> {
    // MSUB may commute its factors. Match both through the actual SSA
    // inputs; the quotient must be dead after this exact operation.
    fn remainder_pair(&self, first: usize) -> Option<&Step> {
        let div = self.g.steps.get(first)?;
        if !matches!(div.ins.mnemonic.as_str(), "sdiv" | "udiv") {
            return None;
        }
        let sub = self.g.steps.get(first + 1)?;
        if sub.ins.mnemonic != "msub"
            || sub.ins.pc != div.ins.pc + 4
            || (sub.ins.word ^ div.ins.word) >> 31 != 0
        {
            return None;
        }
        let [dst, n, d] = div.ins.operands.as_slice() else {
            return None;
        };
        let [_, x, y, z] = sub.ins.operands.as_slice() else {
            return None;
        };
        let quotient = div.written(reg(dst)?)?;
        let dividend = div.read(reg(n)?)?;
        let divisor = div.read(reg(d)?)?;
        let pair = (sub.read(reg(x)?)?, sub.read(reg(y)?)?);
        (self.g.uses[quotient as usize] == 1
            && sub.read(reg(z)?)? == dividend
            && (pair == (quotient, divisor) || pair == (divisor, quotient)))
            .then_some(div)
    }

    pub(super) fn integer_divide(&mut self, s: &Step, r: Reg, c: &mut Code) -> bool {
        let remainder = s.ins.mnemonic == "msub";
        let div = if remainder {
            let Some(prev) = self.at.checked_sub(1).and_then(|i| self.remainder_pair(i)) else {
                return false;
            };
            prev
        } else if self.remainder_pair(self.at).is_some() {
            return true;
        } else {
            s
        };
        let signed = div.ins.mnemonic == "sdiv";
        let wide = div.ins.word >> 31 != 0;
        let result = s.written(r).expect("integer destination");
        let a = self.arg(div, 1);
        let b = self.arg(div, 2);
        let expr = divide(&a, &b, result, signed, wide, remainder);
        self.raw_integers.insert(result);
        if wide {
            self.wide_results.insert(result);
        }
        self.arithmetic_types
            .insert(result, 8 + 2 * u8::from(wide) + u8::from(!signed));
        self.assign(s, r, expr, false, c);
        true
    }
}

// Unlike managed / and %, AArch64 division by zero yields 0. Subtracting
// the product then leaves the dividend. Handle the MIN / -1 trap before
// either operator and evaluate both arbitrary inputs exactly once.
fn divide(a: &str, b: &str, id: Id, signed: bool, wide: bool, remainder: bool) -> String {
    let (ty, zero) = match (signed, wide) {
        (true, false) => ("int", "0"),
        (true, true) => ("long", "0L"),
        (false, false) => ("uint", "0U"),
        (false, true) => ("ulong", "0UL"),
    };
    // Only duplicate local names. W arithmetic can widen temporarily
    // to avoid MIN / -1 and truncate the result back to exactly 32 bits.
    // Never generate a literal division by zero, even in a dead arm.
    let local = |v: &str| {
        v.as_bytes()
            .first()
            .is_some_and(|c| c.is_ascii_alphabetic() || *c == b'_')
    };
    let simple = |v: &str| local(v) && v.bytes().all(|c| c == b'_' || c.is_ascii_alphanumeric());
    if !wide && signed && simple(a) && simple(b) {
        let (op, zero) = if remainder {
            ("%", format!("(int){a}"))
        } else {
            ("/", String::from("0"))
        };
        return format!("unchecked((int)((int){b} == 0 ? {zero} : (long)(int){a} {op} (int){b}))");
    }
    let n = format!("__n{id}");
    let d = format!("__d{id}");
    let (operator, zero_case) = if remainder {
        ("%", format!("(var {n}, 0) => {n}"))
    } else {
        ("/", format!("(_, 0) => {zero}"))
    };
    let minus_one = if !signed {
        String::new()
    } else if remainder {
        format!("(_, -1) => {zero}, ")
    } else {
        format!("(var {n}, -1) => -{n}, ")
    };
    format!(
        "unchecked((({ty})({a}), ({ty})({b})) switch {{ {zero_case}, {minus_one}(var {n}, var {d}) => {n} {operator} {d} }})"
    )
}
