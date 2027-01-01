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
    api: math::Api<'_>,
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
        ("fsqrt", 2) => Some(api.call(fp, "Sqrt", &[&format!("({fp})({a})")])),
        ("fabd", 3) => Some(api.call(fp, "Abs", &[&format!("({fp})({a}) - ({fp})({b})")])),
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
        let ty = match (signed, wide) {
            (true, false) => "int",
            (true, true) => "long",
            (false, false) => "uint",
            (false, true) => "ulong",
        };
        let expr = managed_divide(&a, &b, result, ty, remainder);
        self.raw_integers.insert(result);
        if wide {
            self.wide_results.insert(result);
        }
        self.arithmetic_types
            .insert(result, 8 + 2 * u8::from(wide) + u8::from(!signed));
        // A managed divide can throw. It cannot be sunk into a conditional
        // reader, duplicated, or erased just because its value is dead.
        self.assign_value(s, r, expr, Some(ty), c);
        true
    }
}

// Recover the managed operator, including its exceptions. The unchecked
// context applies to truncation of register values and surrounding arithmetic.
// Do not widen the division itself: int.MinValue / -1 must still overflow.
fn managed_divide(a: &str, b: &str, id: Id, ty: &str, remainder: bool) -> String {
    let op = if remainder { "%" } else { "/" };
    let variable = b
        .as_bytes()
        .first()
        .is_some_and(|c| c.is_ascii_alphabetic() || *c == b'_')
        && b.bytes().all(|c| c.is_ascii_alphanumeric() || c == b'_');
    if variable {
        return format!("unchecked(({ty})({a}) {op} ({ty})({b}))");
    }
    // Constant divisors may be folded to 0 or -1 by the recovered SSA.
    // Bind both operands left-to-right before using the operator so that
    // a fault is observed at runtime, not as a C# constant-expression error.
    format!(
        "unchecked((({ty})({a}), ({ty})({b})) switch {{ (var __n{id}, var __d{id}) => __n{id} {op} __d{id} }})"
    )
}

#[test]
fn divide_faults_stay_at_runtime_with_single_evaluation() {
    for b in ["0", "-1", "ReadDivisor()"] {
        for rem in [false, true] {
            let expr = managed_divide("ReadDividend()", b, 7, "long", rem);
            assert_eq!(expr.matches("ReadDividend()").count(), 1);
            assert_eq!(expr.matches(b).count(), 1);
            assert!(expr.find("ReadDividend()") < expr.find(b));
            assert!(expr.contains(if rem { "__n7 % __d7" } else { "__n7 / __d7" }));
        }
    }
}

// Mark only actual W destinations. The emitter may preserve their values
// in signed C# locals. A later full-width copy still carries zero in the
// upper word, even when the definition lives in a distant predecessor.
// Build one bit per SSA value only for methods with a wide product.
pub(super) struct ProductWords(Vec<u64>);

impl ProductWords {
    fn from_graph(g: &Graph) -> Self {
        let mut bits = vec![0; g.uses.len().div_ceil(64)];
        for s in &g.steps {
            let ins = &s.ins;
            if ins.flow != Flow::Next
                || matches!(ins.op, Op::Store | Op::Atomic | Op::Opaque)
                || ins.memory.as_ref().is_some_and(|m| m.writeback)
            {
                continue;
            }
            let count = if matches!(ins.mnemonic.as_str(), "ldp" | "ldnp") {
                2
            } else {
                1
            };
            for dst in ins.operands.iter().take(count) {
                if dst.starts_with('w')
                    && let Some(r) = reg(dst)
                    && r < crate::graph::SP
                    && let Some(id) = s.written(r)
                {
                    bits[id as usize / 64] |= 1u64 << (id % 64);
                }
            }
        }
        Self(bits)
    }

    fn contains(&self, id: Id) -> bool {
        self.0[id as usize / 64] & (1u64 << (id % 64)) != 0
    }
}

impl Writer<'_> {
    // An X-register multiply may consume two operands represented by C#
    // int, notably array.Length after LDRSW and a MOVZ/MOVK multiplier.
    // Casting the product at the subsequent shift is too late. Restrict the
    // widening to private products whose consumers read the full X result.
    pub(super) fn wide_product_read(&self, s: &Step, r: Reg) -> bool {
        let Some(id) = s.written(r) else {
            return false;
        };
        let mut left = self.g.uses[id as usize];
        if !(1..=8).contains(&left) {
            return false;
        }
        for reader in self.g.steps[self.at + 1..].iter().take(32) {
            if reader.read(r) != Some(id) {
                continue;
            }
            let [dst, src, count] = reader.ins.operands.as_slice() else {
                return false;
            };
            if !matches!(reader.ins.mnemonic.as_str(), "lsr" | "asr")
                || !dst.starts_with('x')
                || reg(src) != Some(r)
                || !src.starts_with('x')
                || imm(count).is_none()
            {
                return false;
            }
            left -= 1;
            if left == 0 {
                return true;
            }
        }
        false
    }

    pub(super) fn wide_product(&self, s: &Step, a: &str, b: &str) -> String {
        let words = self
            .product_words
            .get_or_init(|| ProductWords::from_graph(self.g));
        let word = |n: usize, value: &str| {
            if s.ins
                .operands
                .get(n)
                .and_then(|v| reg(v))
                .and_then(|r| s.read(r))
                // root follows exact MOV X copies only. SXTW, unknown
                // incoming registers and phi results are not W writes.
                .is_some_and(|id| words.contains(self.analysis.root(id)))
            {
                format!("(long)(uint)({value})")
            } else {
                format!("(long)({value})")
            }
        };
        format!("unchecked({} * {})", word(1, a), word(2, b))
    }
}

#[cfg(test)]
#[test]
fn wide_product_does_not_promote_stack_pointers_or_signed_extensions() {
    use crate::graph::SP;
    let data = [
        0x29400801u32, // ldp w1,w2,[x0]
        0x93407c23,    // sxtw x3,w1
        0x110043ff,    // add wsp,wsp,#16
        0xf84087e4,    // ldr x4,[sp],#8
        0xd65f03c0,
    ]
    .into_iter()
    .flat_map(u32::to_le_bytes)
    .collect::<Vec<_>>();
    let g = Graph::build(0x1000, &data, |_| 0, 0).unwrap();
    let words = ProductWords::from_graph(&g);
    let tested = |step: usize, r| words.contains(g.steps[step].written(r).unwrap());
    assert!(tested(0, 1) && tested(0, 2));
    assert!(!tested(1, 3));
    assert!(!tested(2, SP));
    assert!(!tested(3, SP));
    assert!(!tested(3, 4));
    assert!(!words.contains(0));
}
