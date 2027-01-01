use super::{Flow, Instruction};

/// Architectural operation family. The mnemonic still distinguishes extensions
/// such as sign-extending loads, accumulating multiplies and flag-setting forms.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Op {
    Nop,
    Copy,
    Address,
    ThreadPointer,
    Add,
    Sub,
    Mul,
    Div,
    Logical,
    Shift,
    Bitfield,
    Extend,
    Compare,
    Select,
    Float,
    Vector,
    VectorShift,
    Load,
    Store,
    Atomic,
    Prefetch,
    BitManipulation,
    Branch,
    Call,
    Return,
    Trap,
    Opaque,
}

impl Op {
    pub(super) fn classify(ins: &Instruction) -> Self {
        match ins.flow {
            Flow::Next => {}
            Flow::Return => return Self::Return,
            Flow::Call(_) | Flow::CallIndirect => return Self::Call,
            Flow::Trap => return Self::Trap,
            _ => return Self::Branch,
        }
        let m = ins.mnemonic.as_str();
        if ins.word & !31 == 0xd53b_d040 && m == "mrs" {
            return Self::ThreadPointer;
        }
        if super::PairSum::decode(ins.word).is_some() {
            return Self::Float;
        }
        if ins.simd_shift.is_some() {
            return Self::VectorShift;
        }
        if m.starts_with("cas")
            || m.starts_with("swp")
            || [
                "ldadd", "ldclr", "ldeor", "ldset", "ldsmax", "ldsmin", "ldumax", "ldumin",
            ]
            .iter()
            .any(|s| m.starts_with(s))
        {
            return Self::Atomic;
        }
        if m.starts_with("ld") {
            return Self::Load;
        }
        if m.starts_with("st") {
            return Self::Store;
        }
        if ins.operands.first().is_some_and(|v| v.starts_with('v')) {
            return Self::Vector;
        }
        match m {
            "nop" | "bti" | "hint" | "yield" => Self::Nop,
            "prfm" | "prfum" => Self::Prefetch,
            "rev" | "rev16" | "rev32" | "rbit" | "clz" | "cls" => Self::BitManipulation,
            "umov" | "smov" | "ins" | "dup" | "movi" | "mvni" | "uaddlv" | "saddlv" | "addv"
            | "sminv" | "uminv" | "smaxv" | "umaxv" | "cmeq" | "cmhs" | "cmhi" | "cmgt"
            | "cmge" | "cmle" | "cmlt" | "cmtst" => Self::Vector,
            "mov" | "movk" | "movn" | "movz" | "fmov" => Self::Copy,
            "adr" | "adrp" => Self::Address,
            "add" | "adds" | "adc" | "adcs" => Self::Add,
            "sub" | "subs" | "sbc" | "sbcs" | "neg" | "negs" | "ngc" | "ngcs" => Self::Sub,
            "mul" | "madd" | "mneg" | "msub" | "smull" | "umull" | "smaddl" | "umaddl"
            | "smsubl" | "umsubl" | "smulh" | "umulh" | "smnegl" | "umnegl" => Self::Mul,
            "sdiv" | "udiv" => Self::Div,
            "and" | "ands" | "orr" | "orn" | "eor" | "eon" | "bic" | "bics" | "mvn" => {
                Self::Logical
            }
            "lsl" | "lsr" | "asr" | "ror" | "extr" => Self::Shift,
            "sbfx" | "ubfx" | "sbfiz" | "ubfiz" | "bfxil" | "bfi" => Self::Bitfield,
            "sxtb" | "sxth" | "sxtw" | "uxtb" | "uxth" | "uxtw" => Self::Extend,
            "ccmp" | "ccmn" | "cmp" | "cmn" | "tst" | "fcmp" | "fcmpe" | "fccmp" | "fccmpe" => {
                Self::Compare
            }
            "csel" | "cset" | "csetm" | "csinc" | "csinv" | "csneg" | "cinc" | "cinv" | "cneg"
            | "fcsel" => Self::Select,
            "scvtf" | "ucvtf" | "fadd" | "fsub" | "fdiv" | "fmul" | "fneg" | "fabs" | "fsqrt"
            | "fabd" | "fmadd" | "fmsub" | "fnmul" | "fnmadd" | "fnmsub" => Self::Float,
            _ if m.starts_with("fcvt")
                || m.starts_with("frint")
                || m.starts_with("fmax")
                || m.starts_with("fmin") =>
            {
                Self::Float
            }
            _ => Self::Opaque,
        }
    }
}

// Operand names are already split by the decoder. Most spellings are
// two or three ASCII bytes, with optional vector layout or lane suffix.
#[inline]
pub(crate) fn numbered(name: &str) -> Option<(u8, u8, &str)> {
    let &[kind, first, ..] = name.as_bytes() else {
        return None;
    };
    let mut n = first.wrapping_sub(b'0');
    if n >= 10 {
        return None;
    }
    let mut end = 2;
    if let Some(&digit) = name.as_bytes().get(2)
        && digit.is_ascii_digit()
    {
        n = n * 10 + (digit - b'0');
        end = 3;
    }
    let slot = match kind {
        b'x' | b'w' if n < 31 => n,
        b'v' | b'q' | b'd' | b's' | b'h' | b'b' if n < 32 => n + 32,
        _ => return None,
    };
    Some((kind, slot, &name[end..]))
}

fn register_number(name: &str) -> Option<(u8, u8, &str)> {
    let (kind, slot, suffix) = numbered(name)?;
    (suffix.is_empty() || kind == b'v' && suffix.starts_with('.')).then_some((kind, slot, suffix))
}

pub fn register_bits(name: &str) -> Option<u16> {
    match name {
        "sp" | "xzr" | "lr" | "fp" => return Some(64),
        "wsp" | "wzr" => return Some(32),
        "nzcv" => return Some(4),
        _ => {}
    }
    let (kind, _, suffix) = register_number(name)?;
    match kind {
        b'x' | b'd' => Some(64),
        b'w' | b's' => Some(32),
        b'q' => Some(128),
        b'h' => Some(16),
        b'b' => Some(8),
        b'v' if suffix.is_empty() => Some(128),
        b'v' => {
            let layout = suffix.strip_prefix('.')?.split('[').next()?;
            let width = match layout.as_bytes().last()? {
                b'b' => 8,
                b'h' => 16,
                b's' => 32,
                b'd' => 64,
                b'q' => 128,
                _ => return None,
            };
            if layout.len() == 1 {
                return Some(width);
            }
            let lanes = layout[..layout.len() - 1].parse::<u16>().ok()?;
            lanes
                .checked_mul(width)
                .filter(|v| matches!(*v, 8 | 16 | 32 | 64 | 128))
        }
        _ => None,
    }
}

fn slot(name: &str) -> Option<u8> {
    match name {
        "sp" | "wsp" => Some(31),
        "nzcv" => Some(64),
        "lr" => Some(30),
        "fp" => Some(29),
        _ => register_number(name).map(|(_, n, _)| n),
    }
}

impl Instruction {
    /// Register ids x0..x30 = 0..30, sp = 31, vectors = 32..63, NZCV = 64.
    /// The zero register is a constant and has no live state.
    pub fn register_masks(&self) -> (u128, u128) {
        let (mut reads, mut writes) = (0, 0);
        self.visit_registers(|_, id, r, w| {
            if r {
                reads |= 1u128 << id;
            }
            if w {
                writes |= 1u128 << id;
            }
        });
        (reads, writes)
    }

    pub fn reads(&self) -> Vec<String> {
        self.names(true)
    }
    pub fn writes(&self) -> Vec<String> {
        self.names(false)
    }

    fn names(&self, reading: bool) -> Vec<String> {
        let mut out = Vec::new();
        self.visit_registers(|name, _, r, w| {
            if (if reading { r } else { w }) && !out.iter().any(|existing| existing == name) {
                out.push(name.to_owned());
            }
        });
        out
    }

    fn visit_registers(&self, mut visit: impl FnMut(&str, u8, bool, bool)) {
        let mut add = |name: &str, read: bool, write: bool| {
            if let Some(id) = slot(name) {
                visit(name, id, read, write);
            }
        };
        let m = self.mnemonic.as_str();
        let read_flags = self.condition.is_some()
            || matches!(
                m,
                "adc" | "adcs" | "sbc" | "sbcs" | "ngc" | "ngcs" | "rmif" | "cfinv"
            );
        let write_flags = self.op == Op::Compare
            || matches!(
                m,
                "adds"
                    | "subs"
                    | "adcs"
                    | "sbcs"
                    | "ands"
                    | "bics"
                    | "negs"
                    | "ngcs"
                    | "rmif"
                    | "cfinv"
            );
        if read_flags || write_flags {
            add("nzcv", read_flags, write_flags);
        }
        match self.flow {
            Flow::Return if m == "ret" && self.operands.is_empty() => add("x30", true, false),
            Flow::Return if matches!(m, "retaa" | "retab") => {
                add("x30", true, false);
                add("sp", true, false);
            }
            Flow::Call(_) | Flow::CallIndirect => add("x30", false, true),
            _ => {}
        }
        match m {
            "paciasp" | "pacibsp" | "autiasp" | "autibsp" => {
                add("sp", true, false);
                add("x30", true, true);
            }
            "paciaz" | "pacibz" | "autiaz" | "autibz" | "xpaclri" => add("x30", true, true),
            "pacia1716" | "pacib1716" | "autia1716" | "autib1716" => {
                add("x16", true, false);
                add("x17", true, true);
            }
            _ => {}
        }
        let reads_dest = matches!(
            m,
            "movk"
                | "bfi"
                | "bfxil"
                | "ins"
                | "sli"
                | "sri"
                | "bsl"
                | "bit"
                | "bif"
                | "tbx"
                | "mla"
                | "mls"
                | "saba"
                | "uaba"
                | "usra"
                | "ssra"
                | "ursra"
                | "srsra"
                | "fmla"
                | "fmls"
                | "fmlal"
                | "fmlsl"
                | "smlal"
                | "smlal2"
                | "umlal"
                | "umlal2"
                | "smlsl"
                | "smlsl2"
                | "umlsl"
                | "umlsl2"
                | "xtn2"
                | "sqxtn2"
                | "uqxtn2"
                | "sqxtun2"
                | "fcvtn2"
                | "fcvtxn2"
                | "addhn2"
                | "subhn2"
                | "raddhn2"
                | "rsubhn2"
                | "shrn2"
                | "rshrn2"
                | "sdot"
                | "udot"
                | "aese"
                | "aesd"
        ) || (matches!(m, "orr" | "bic")
            && self.operands.get(1).is_some_and(|s| s.starts_with('#')))
            || m.starts_with("pac")
            || m.starts_with("aut")
            || m.starts_with("xpac");
        for (i, arg) in self.operands.iter().enumerate() {
            if arg.starts_with('[') {
                break;
            }
            let write = match self.op {
                Op::Load => true,
                Op::Store => {
                    i == 0
                        && (m.starts_with("stxr")
                            || m.starts_with("stlxr")
                            || matches!(m, "stxp" | "stlxp"))
                }
                Op::Atomic if m.starts_with("cas") => i < if m.starts_with("casp") { 2 } else { 1 },
                Op::Atomic => i == 1,
                Op::Call
                | Op::Return
                | Op::Branch
                | Op::Trap
                | Op::Compare
                | Op::Nop
                | Op::Prefetch => false,
                _ if matches!(m, "msr" | "sys" | "dc" | "ic" | "at" | "tlbi") => {
                    m == "msr" && i == 0
                }
                _ => i == 0,
            };
            let read = !write || reads_dest || m.starts_with("cas") || arg.contains('[');
            if let Some(group) = arg.strip_prefix('{') {
                for lane in group.split('}').next().unwrap_or("").split(", ") {
                    add(lane, read, write);
                }
            } else {
                add(arg, read, write);
            }
        }
        if let Some(memory) = &self.memory {
            add(&memory.base, true, memory.writeback);
            if let Some(index) = &memory.index {
                add(index, true, false);
            }
        }
    }
}
