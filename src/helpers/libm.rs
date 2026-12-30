//! Scalar AAPCS64 libm entry points. Use only on undefined ELF imports
//! whose PLT branch and JUMP_SLOT have already been matched.
use super::Helper;
use crate::graph::{V0, bit};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Operation {
    Unary(&'static str),
    Binary(&'static str),
    Remainder,
    RoundAway,
    Scale,
    Split,
    SinCos,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Math {
    pub single: bool,
    pub op: Operation,
}

impl Operation {
    pub(crate) fn inputs(self) -> u8 {
        match self {
            Self::Binary(_) | Self::Remainder => 2,
            _ => 1,
        }
    }
}

impl Helper {
    pub(crate) fn inputs(self) -> u128 {
        let gp = bit(self.args) - 1;
        gp | self.math.map_or(0, |f| (bit(f.op.inputs()) - 1) << V0)
    }

    pub(crate) fn result(self) -> u128 {
        match (self.returns, self.math) {
            (false, _) => 0,
            (true, None) => bit(0),
            (true, Some(_)) => bit(V0),
        }
    }
}

pub(super) fn declaration(name: &str, provider: &[u8], info: u8) -> Option<Helper> {
    use object::elf::{STB_GLOBAL, STT_FUNC};
    if provider != b"libm.so" || info != (STB_GLOBAL << 4 | STT_FUNC) {
        return None;
    }
    import(name)
}

pub(crate) fn import(symbol: &str) -> Option<Helper> {
    use Operation::*;
    const FUNCTIONS: &[(&str, &str, Operation)] = &[
        ("sin", "sinf", Unary("Sin")),
        ("cos", "cosf", Unary("Cos")),
        ("tan", "tanf", Unary("Tan")),
        ("asin", "asinf", Unary("Asin")),
        ("acos", "acosf", Unary("Acos")),
        ("atan", "atanf", Unary("Atan")),
        ("atan2", "atan2f", Binary("Atan2")),
        ("sinh", "sinhf", Unary("Sinh")),
        ("cosh", "coshf", Unary("Cosh")),
        ("tanh", "tanhf", Unary("Tanh")),
        ("asinh", "asinhf", Unary("Asinh")),
        ("acosh", "acoshf", Unary("Acosh")),
        ("atanh", "atanhf", Unary("Atanh")),
        ("exp", "expf", Unary("Exp")),
        ("exp2", "exp2f", Unary("Exp2")),
        ("log", "logf", Unary("Log")),
        ("log2", "log2f", Unary("Log2")),
        ("log10", "log10f", Unary("Log10")),
        ("pow", "powf", Binary("Pow")),
        ("sqrt", "sqrtf", Unary("Sqrt")),
        ("cbrt", "cbrtf", Unary("Cbrt")),
        ("floor", "floorf", Unary("Floor")),
        ("ceil", "ceilf", Unary("Ceiling")),
        ("trunc", "truncf", Unary("Truncate")),
        ("fabs", "fabsf", Unary("Abs")),
        ("copysign", "copysignf", Binary("CopySign")),
        ("round", "roundf", RoundAway),
        ("fmod", "fmodf", Remainder),
        ("ldexp", "ldexpf", Scale),
        ("modf", "modff", Split),
        ("sincos", "sincosf", SinCos),
    ];
    let &(wide, narrow, op) = FUNCTIONS
        .iter()
        .find(|&&(w, n, _)| symbol == w || symbol == n)?;
    let single = symbol == narrow;
    Some(Helper {
        name: if single { narrow } else { wide },
        args: match op {
            Split | Scale => 1,
            SinCos => 2,
            _ => 0,
        },
        returns: op != SinCos,
        math: Some(Math { single, op }),
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn math_import_needs_a_versioned_global_function_from_the_expected_library() {
        assert!(declaration("sinf", b"libm.so", 0x12).is_some());
        assert!(declaration("sinf", b"other.so", 0x12).is_none());
        assert!(declaration("sinf", b"libm.so", 0x11).is_none());
        assert!(declaration("sinf", b"libm.so", 0x22).is_none());
    }

    #[test]
    fn only_exact_prototypes_assign_fp_banks() {
        for (name, fp, gp, result) in [
            ("sinf", 1, 0, bit(V0)),
            ("atan2", 3, 0, bit(V0)),
            ("fmodf", 3, 0, bit(V0)),
            ("modf", 1, 1, bit(V0)),
            ("sincosf", 1, 3, 0),
        ] {
            let h = import(name).unwrap();
            assert_eq!(h.inputs(), (fp << V0) | gp);
            assert_eq!(h.result(), result);
        }
        for name in [
            "sinl", "_sin", "sin@foo", "sinf32", "fmodl", "sincosff", "Sin",
        ] {
            assert!(import(name).is_none());
        }
    }
}
