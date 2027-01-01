//! Small, deterministic operations over instruction inputs. A destination may
//! alias either source, so no evaluator reads the value it is producing.

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum Condition {
    Eq,
    Ne,
    Hs,
    Lo,
    Mi,
    Pl,
    Vs,
    Vc,
    Hi,
    Ls,
    Ge,
    Lt,
    Gt,
    Le,
    Al,
    Nv,
}

impl Condition {
    pub const fn from_code(code: u8) -> Self {
        use Condition::*;
        [
            Eq, Ne, Hs, Lo, Mi, Pl, Vs, Vc, Hi, Ls, Ge, Lt, Gt, Le, Al, Nv,
        ][(code & 15) as usize]
    }

    pub const fn name(self) -> &'static str {
        [
            "eq", "ne", "hs", "lo", "mi", "pl", "vs", "vc", "hi", "ls", "ge", "lt", "gt", "le",
            "al", "nv",
        ][self as usize]
    }

    /// The low nibble is NZCV, with N at bit 3. Both encodings 14 and 15 are unconditional.
    pub const fn test(self, nzcv: u8) -> bool {
        let n = nzcv & 8 != 0;
        let z = nzcv & 4 != 0;
        let c = nzcv & 2 != 0;
        let v = nzcv & 1 != 0;
        let yes = match self as u8 >> 1 {
            0 => z,
            1 => c,
            2 => n,
            3 => v,
            4 => c && !z,
            5 => n == v,
            6 => !z && n == v,
            _ => return true,
        };
        yes != (self as u8 & 1 != 0)
    }
}

impl std::fmt::Display for Condition {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(self.name())
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SimdShift {
    /// Element width, not register width.
    pub bits: u8,
    pub lanes: u8,
    pub signed: bool,
}

impl SimdShift {
    pub fn from_word(word: u32) -> Option<Self> {
        // Variable shifts, vector form (Q selects 64/128 bits) or scalar D.
        let scalar = match word & 0x9f20_fc00 {
            0x0e20_4400 => false,
            0x1e20_4400 if word & (1 << 30) != 0 => true,
            _ => return None,
        };
        let bits = 8u8 << ((word >> 22) & 3);
        let wide = word & (1 << 30) != 0;
        if (scalar && bits != 64) || (!wide && bits == 64) {
            return None;
        }
        let lanes = if scalar {
            1
        } else if wide {
            128 / bits
        } else {
            64 / bits
        };
        Some(Self {
            bits,
            lanes,
            signed: word & (1 << 29) == 0,
        })
    }

    /// Only the signed low byte of a control element participates. Do the
    /// bounds checks before shifting so -128 and full-width shifts are safe.
    pub fn eval_lane(self, value: u64, control: u64) -> u64 {
        let width = u32::from(self.bits);
        if !(1..=64).contains(&width) {
            return 0;
        }
        let trim = 64 - width;
        let mask = u64::MAX >> trim;
        let value = value & mask;
        let shift = i32::from(control as i8);
        if shift >= 0 {
            return if shift as u32 >= width {
                0
            } else {
                (value << shift) & mask
            };
        }
        let count = shift.unsigned_abs();
        if self.signed {
            // Sign-extend by positioning the sign bit at bit 63. Arithmetic
            // right shifts beyond the lane width leave just copies of it.
            ((value << trim) as i64 >> (trim + count).min(63)) as u64 & mask
        } else if count >= width {
            0
        } else {
            value >> count
        }
    }

    pub fn eval(self, data: u128, control: u128) -> u128 {
        let mut result = 0;
        for lane in 0..self.lanes {
            let offset = u32::from(lane) * u32::from(self.bits);
            if offset >= 128 {
                break;
            }
            let value = self.eval_lane((data >> offset) as u64, (control >> offset) as u64);
            result |= u128::from(value) << offset;
        }
        result
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FieldKind {
    Signed,
    Unsigned,
    Insert,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Bitfield {
    pub kind: FieldKind,
    pub bits: u8,
    /// Encoded immr and imms before disassembly aliases.
    pub rotate: u8,
    pub end: u8,
}

impl Bitfield {
    pub fn from_word(word: u32) -> Option<Self> {
        if word & 0x1f80_0000 != 0x1300_0000 || ((word >> 22) ^ (word >> 31)) & 1 != 0 {
            return None;
        }
        let bits = if word >> 31 == 0 { 32 } else { 64 };
        let rotate = (word >> 16 & 63) as u8;
        let end = (word >> 10 & 63) as u8;
        if rotate >= bits || end >= bits {
            return None;
        }
        let kind = match (word >> 29) & 3 {
            0 => FieldKind::Signed,
            1 => FieldKind::Insert,
            2 => FieldKind::Unsigned,
            _ => return None,
        };
        Some(Self {
            kind,
            bits,
            rotate,
            end,
        })
    }

    /// (source bit, destination bit, width) for both extraction and insertion forms.
    pub fn range(self) -> (u8, u8, u8) {
        if self.rotate <= self.end {
            (self.rotate, 0, self.end + 1 - self.rotate)
        } else {
            (0, self.bits - self.rotate, self.end + 1)
        }
    }

    pub fn eval(self, source: u64, old_destination: u64) -> u64 {
        let (from, to, width) = self.range();
        let mask = (u64::MAX >> (64 - width)) << to;
        let field = ((source >> from) << to) & mask;
        let full = match self.kind {
            FieldKind::Unsigned => field,
            FieldKind::Insert => (old_destination & !mask) | field,
            FieldKind::Signed => {
                let shift = 64 - (width + to);
                ((field << shift) as i64 >> shift) as u64
            }
        };
        full & (u64::MAX >> (64 - self.bits))
    }
}

/// Integer AdvSIMD modified immediate (the floating-point forms are
/// deliberately excluded). The logical forms merge with the *old* Rd.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct VectorImmediate {
    pub lane: u64,
    lane_bits: u32,
    wide: bool,
    logical: bool,
    clear: bool,
}

impl VectorImmediate {
    pub fn from_word(word: u32) -> Option<Self> {
        if word & 0x9ff8_0c00 != 0x0f00_0400 {
            return None;
        }
        let mode = (word >> 12) & 15;
        let op = word & (1 << 29) != 0;
        let imm = u64::from(((word >> 16) & 7) << 5 | ((word >> 5) & 31));
        let logical = mode < 12 && mode & 1 != 0;
        let (mut lane, lane_bits) = match mode {
            0..=7 => (imm << ((mode / 2) * 8), 32),
            8..=11 => (imm << (((mode - 8) / 2) * 8), 16),
            12 | 13 => {
                let shift = 8 * (mode - 11);
                (((imm + 1) << shift) - 1, 32)
            }
            14 if !op => (imm, 8),
            14 => (
                u64::from_le_bytes(std::array::from_fn(|i| {
                    if imm & (1 << i) != 0 { 255 } else { 0 }
                })),
                64,
            ),
            _ => return None,
        };
        if op && !logical && mode < 14 {
            lane ^= u64::MAX >> (64 - lane_bits);
        }
        Some(Self {
            lane,
            lane_bits,
            wide: word & (1 << 30) != 0,
            logical,
            clear: logical && op,
        })
    }
    pub fn eval(self, prior: Option<u128>) -> Option<u128> {
        let mut repeated = u128::from(self.lane);
        let mut bits = self.lane_bits;
        while bits < 128 {
            repeated |= repeated << bits;
            bits *= 2;
        }
        let result = if self.clear {
            prior? & !repeated
        } else if self.logical {
            prior? | repeated
        } else {
            repeated
        };
        Some(if self.wide {
            result
        } else {
            result & u128::from(u64::MAX)
        })
    }
}

/// Scalar pairwise reduction is encoded separately from vector FADDP.
/// Read both lanes of *one* V register before writing the S/D result.
/// FP16 encodings have a different layout and rounding model.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct PairSum {
    pub dst: u8,
    pub src: u8,
    pub bits: u8,
}
impl PairSum {
    pub(crate) fn decode(word: u32) -> Option<Self> {
        let bits = match word & 0xffff_fc00 {
            0x7e30_d800 => 32,
            0x7e70_d800 => 64,
            _ => return None,
        };
        Some(Self {
            bits,
            dst: (word & 31) as u8,
            src: ((word >> 5) & 31) as u8,
        })
    }
}

/// Advanced SIMD register comparisons write a per-element *bit mask*.
/// A floating-point compare with zero, the absolute variants and FP16
/// have different encodings. Never infer these from an assembly alias.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct FloatMask {
    pub left: u8,
    pub right: u8,
    pub result: u8,
    pub width: u8,
    pub lanes: u8,
    pub relation: &'static str,
}
impl FloatMask {
    pub fn decode(word: u32) -> Option<Self> {
        let relation = match word & 0xbfa0_fc00 {
            0x0e20_e400 => "==",
            0x2e20_e400 => ">=",
            0x2ea0_e400 => ">",
            _ => return None,
        };
        let (width, lanes) = match (word >> 30 & 1, word >> 22 & 1) {
            (0, 0) => (32, 2),
            (1, 0) => (32, 4),
            (1, 1) => (64, 2),
            _ => return None,
        };
        Some(Self {
            left: (word >> 5 & 31) as u8,
            right: (word >> 16 & 31) as u8,
            result: (word & 31) as u8,
            width,
            lanes,
            relation,
        })
    }
}
