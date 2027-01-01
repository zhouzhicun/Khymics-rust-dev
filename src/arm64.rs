//! Little-endian A64 front end. Architectural effects are independent of ABI
//! clobbers, stack analysis and managed method binding.
mod access;
mod aliases;
mod semantics;
#[cfg(test)]
mod tests;

pub(crate) use access::numbered;
pub use access::{Op, register_bits};
pub use semantics::{Bitfield, Condition, FieldKind, SimdShift};
pub(crate) use semantics::{FloatMask, PairSum, VectorImmediate};
use yaxpeax_arch::{Decoder, U8Reader};
use yaxpeax_arm::armv8::a64::{InstDecoder, Opcode, Operand, ShiftStyle, SizeCode};

// The register file has a fixed set of names. Use the encoded bank and
// slot directly instead of formatting each register through Display.
macro_rules! register_banks {
    ($($n:literal),+) => {
        pub(crate) static X_NAMES: [&str; 32] = [$(concat!("x", $n)),+];
        static W_NAMES: [&str; 32] = [$(concat!("w", $n)),+];
        pub(crate) static V_NAMES: [&str; 32] = [$(concat!("v", $n)),+];
    };
}
register_banks!(
    0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25,
    26, 27, 28, 29, 30, 31
);

fn gpr(size: SizeCode, n: u16, stack: bool) -> String {
    match (size, n, stack) {
        (SizeCode::X, 31, true) => "sp",
        (SizeCode::W, 31, true) => "wsp",
        (SizeCode::X, 31, false) => "xzr",
        (SizeCode::W, 31, false) => "wzr",
        (SizeCode::X, 0..31, _) => X_NAMES[n as usize],
        (SizeCode::W, 0..31, _) => W_NAMES[n as usize],
        // Leave out-of-range register pairs to the original formatter.
        _ => return Operand::Register(size, n).to_string(),
    }
    .to_owned()
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Flow {
    Next,
    Jump(u64),
    Conditional(u64),
    Call(u64),
    CallIndirect,
    JumpIndirect,
    Return,
    Trap,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Memory {
    pub base: String,
    pub index: Option<String>,
    pub offset: i64,
    pub writeback: bool,
    pub post_index: bool,
    pub shift: u8,
    pub extend: Option<String>,
}

impl Memory {
    /// Effective address and optional updated base after successful execution.
    pub fn address(&self, base: u64, index: u64) -> (u64, Option<u64>) {
        let index = match self.extend.as_deref() {
            _ if self.index.is_none() => 0,
            Some("uxtw") => u64::from(index as u32),
            Some("sxtw") => index as i32 as i64 as u64,
            _ => index,
        };
        let adjusted = base
            .wrapping_add_signed(self.offset)
            .wrapping_add(index.wrapping_shl(u32::from(self.shift)));
        (
            if self.post_index { base } else { adjusted },
            self.writeback.then_some(adjusted),
        )
    }

    fn from_operand(op: Operand) -> Option<Self> {
        use Operand::*;
        let mut memory = Memory::default();
        let base = match op {
            RegPreIndex(base, delta, writeback) => {
                memory.offset = i64::from(delta);
                memory.writeback = writeback;
                base
            }
            RegPostIndex(base, delta) => {
                memory.offset = i64::from(delta);
                memory.writeback = true;
                memory.post_index = true;
                base
            }
            RegPostIndexReg(base, index) => {
                memory.index = Some(gpr(SizeCode::X, index, false));
                memory.writeback = true;
                memory.post_index = true;
                base
            }
            RegRegOffset(base, index, size, style, shift) => {
                memory.index = Some(gpr(size, index, false));
                memory.shift = shift;
                if style != ShiftStyle::LSL {
                    memory.extend = Some(style.to_string());
                }
                base
            }
            _ => return None,
        };
        memory.base = gpr(SizeCode::X, base, true);
        Some(memory)
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Instruction {
    pub pc: u64,
    pub word: u32,
    pub mnemonic: String,
    pub operands: Vec<String>,
    pub flow: Flow,
    pub op: Op,
    pub condition: Option<Condition>,
    pub memory: Option<Memory>,
    pub simd_shift: Option<SimdShift>,
    pub bitfield: Option<Bitfield>,
}

impl Instruction {
    fn unknown(word: u32, pc: u64) -> Self {
        Self {
            pc,
            word,
            mnemonic: ".word".into(),
            operands: vec![format!("#0x{word:08x}")],
            flow: Flow::Next,
            op: Op::Opaque,
            condition: None,
            memory: None,
            simd_shift: None,
            bitfield: None,
        }
    }

    /// Classification is separate from proving the higher-level behavior.
    pub fn status(&self) -> &'static str {
        if self.mnemonic == ".word" {
            "invalid"
        } else if self.simd_shift.is_some() {
            "simd_shift"
        } else if self.op == Op::Opaque {
            "decoded"
        } else {
            "classified"
        }
    }

    pub fn asm(&self) -> String {
        if self.operands.is_empty() {
            self.mnemonic.clone()
        } else {
            format!("{} {}", self.mnemonic, self.operands.join(", "))
        }
    }
}

fn classify_flow(name: &str, target: Option<u64>) -> Flow {
    match name {
        "b" => target.map_or(Flow::Next, Flow::Jump),
        "bl" => target.map_or(Flow::Next, Flow::Call),
        "cbz" | "cbnz" | "tbz" | "tbnz" => target.map_or(Flow::Next, Flow::Conditional),
        _ if name.starts_with("b.") || name.starts_with("bc.") => {
            target.map_or(Flow::Next, Flow::Conditional)
        }
        "br" | "braa" | "brab" | "braaz" | "brabz" => Flow::JumpIndirect,
        "blr" | "blraa" | "blrab" | "blraaz" | "blrabz" => Flow::CallIndirect,
        "ret" | "retaa" | "retab" | "eret" | "eretaa" | "eretab" | "drps" => Flow::Return,
        "brk" | "udf" | "hlt" => Flow::Trap,
        _ => Flow::Next,
    }
}

/// A failed decode occupies exactly one word and does not truncate the method.
pub fn decode(word: u32, pc: u64) -> Instruction {
    let bytes = word.to_le_bytes();
    let Ok(raw) = InstDecoder::default().decode(&mut U8Reader::new(&bytes)) else {
        return Instruction::unknown(word, pc);
    };
    if raw.opcode == Opcode::Invalid {
        return Instruction::unknown(word, pc);
    }
    let mut mnemonic = raw.opcode.to_string();
    let mut operands = Vec::with_capacity(4);
    // Some system instructions carry their barrier option in the opcode.
    if let Some((name, option)) = mnemonic.split_once(' ') {
        operands.push(option.to_string());
        mnemonic.truncate(name.len());
    }
    let mut target = None;
    let mut memory = None;
    let mut condition = if mnemonic.starts_with("b.") || mnemonic.starts_with("bc.") {
        Some(Condition::from_code(word as u8))
    } else {
        None
    };
    let bitfield = Bitfield::from_word(word);
    let simd_shift = SimdShift::from_word(word);
    if (matches!(mnemonic.as_str(), "ushl" | "sshl") && simd_shift.is_none())
        || (matches!(mnemonic.as_str(), "sbfm" | "ubfm" | "bfm") && bitfield.is_none())
    {
        return Instruction::unknown(word, pc);
    }
    for operand in raw.operands {
        use Operand::*;
        match operand {
            Nothing => continue,
            PCOffset(delta) => {
                let base = if mnemonic == "adrp" { pc & !0xfff } else { pc };
                let absolute = base.wrapping_add_signed(delta);
                target = Some(absolute);
                operands.push(format!("#{absolute:#x}"));
            }
            ConditionCode(code) => {
                let cond = Condition::from_code(code);
                condition = Some(cond);
                operands.push(cond.name().into());
            }
            RegShift(style, shift, size, index) => {
                // The decoder may print UXTW as LSL for a W source.
                // In 64-bit extended ADD/SUB the W source still zero-extends
                // before the shift, even when the shift distance is zero.
                let style = if word & 0x9fe0_e000 == 0x8b20_4000 {
                    ShiftStyle::UXTW
                } else {
                    style
                };
                operands.push(gpr(size, index, false));
                if shift != 0
                    || matches!(style, ShiftStyle::LSR | ShiftStyle::ASR | ShiftStyle::ROR)
                {
                    operands.push(format!("{style} #{shift:#x}"));
                } else if style != ShiftStyle::LSL {
                    operands.push(style.to_string());
                }
            }
            ImmShift(imm, shift) | ImmShiftMSL(imm, shift) => {
                operands.push(format!("#{imm:#x}"));
                if shift != 0 {
                    let style = if matches!(operand, ImmShiftMSL(..)) {
                        "msl"
                    } else {
                        "lsl"
                    };
                    operands.push(format!("{style} #{shift:#x}"));
                }
            }
            RegisterPair(size, index) => {
                operands.push(gpr(size, index, false));
                operands.push(gpr(size, index + 1, false));
            }
            RegPreIndex(..) | RegRegOffset(..) | RegPostIndex(..) | RegPostIndexReg(..) => {
                let m = Memory::from_operand(operand).expect("memory operand");
                if m.post_index {
                    operands.push(format!("[{}]", m.base));
                    operands.push(m.index.clone().unwrap_or_else(|| immediate(m.offset)));
                } else {
                    operands.push(operand.to_string());
                }
                memory = Some(m);
            }
            SystemReg(0x5a10) => operands.push("nzcv".into()),
            // The decoder's MSR system-register form loses Rt[4]. Take
            // the full five-bit field from the word for this form only.
            Register(SizeCode::X, _) if mnemonic == "msr" => {
                operands.push(gpr(SizeCode::X, (word & 31) as u16, false));
            }
            Register(size, index) => operands.push(gpr(size, index, false)),
            RegisterOrSP(size, index) => operands.push(gpr(size, index, true)),
            _ => operands.push(operand.to_string()),
        }
    }
    let flow = classify_flow(&mnemonic, target);
    let mut insn = Instruction {
        pc,
        word,
        mnemonic,
        operands,
        flow,
        op: Op::Opaque,
        condition,
        memory,
        bitfield,
        simd_shift,
    };
    aliases::normalize(&mut insn);
    insn.op = Op::classify(&insn);
    insn
}

fn immediate(value: i64) -> String {
    if value < 0 {
        format!("#-{:#x}", value.unsigned_abs())
    } else {
        format!("#{value:#x}")
    }
}
