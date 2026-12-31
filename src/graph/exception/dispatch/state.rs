//! A single detached prefix is at most 64 instructions long. The abstract
//! state tracks a full exception pointer and two *low word* identities.
//! Memory effects are never removed by these facts: they describe the
//! branch reached if the prefix completes without a fault.
use crate::{
    arm64::{self, Instruction},
    graph::{SP, reg},
    stack,
};

#[derive(Clone, Copy, PartialEq, Eq)]
enum Value {
    Unknown,
    Exception,
    Selector,
    Filter,
}

impl Value {
    fn at_width(self, bytes: i64) -> Self {
        match (self, bytes) {
            (_, 8) | (Self::Selector | Self::Filter, 4) => self,
            _ => Self::Unknown,
        }
    }
}

struct Spill {
    offset: i64,
    width: i64,
    value: Value,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Flags {
    Unknown,
    Unrelated,
    Selector,
}

pub(super) struct State {
    regs: [Value; 32],
    stack: Vec<Spill>,
    flags: Flags,
    pub(super) exception_regs: u32,
    pub(super) writes: u32,
    pub(super) requires_replay: bool,
}

impl State {
    pub(super) fn new() -> Self {
        let mut regs = [Value::Unknown; 32];
        regs[0] = Value::Exception;
        regs[1] = Value::Selector;
        Self {
            regs,
            stack: Vec::new(),
            flags: Flags::Unknown,
            exception_regs: 1,
            writes: 0,
            requires_replay: false,
        }
    }

    fn put(&mut self, dst: usize, value: Value) {
        let bit = 1 << dst;
        self.writes |= bit;
        self.regs[dst] = value;
        self.exception_regs &= !bit;
        if value == Value::Exception {
            self.exception_regs |= bit;
        }
    }

    pub(super) fn compared(&self) -> bool {
        self.flags == Flags::Selector
    }

    pub(super) fn step(&mut self, pc: u64, w: u32, filter: u32) -> Option<()> {
        let dst = (w & 31) as usize;
        let src = (w >> 16 & 31) as usize;
        let lhs = (w >> 5 & 31) as usize;
        if w & 0x7fe0_ffe0 == 0x2a00_03e0 && dst != 31 {
            // MOV Xd,Xm / MOV Wd,Wm. ZR always has unknown provenance.
            let bytes = if w >> 31 != 0 { 8 } else { 4 };
            self.put(dst, self.regs[src].at_width(bytes));
            return Some(());
        }
        if w & 0xffc0_001f == 0x7100_001f && lhs != 31 && self.flags == Flags::Unknown {
            let imm = w >> 10 & 4095;
            self.flags = if self.regs[lhs] == Value::Selector && imm == filter {
                Flags::Selector
            } else {
                self.requires_replay = true;
                Flags::Unrelated
            };
            return Some(());
        }
        self.requires_replay = true;
        if w & 0xffe0_fc1f == 0x6b00_001f
            && self.flags == Flags::Unknown
            && self.regs[lhs] == Value::Selector
            && self.regs[src] == Value::Filter
        {
            // CMP Wn,Wm, unshifted. Wm must still hold the exact filter.
            self.flags = Flags::Selector;
            return Some(());
        }
        if matches!(w & 0x7f80_0000, 0x5280_0000 | 0x1280_0000) && dst != 31 {
            // MOVZ and MOVN, never MOVK. CMP observes the low 32 bits.
            let shift = 16 * (w >> 21 & 3);
            if w >> 31 == 0 && shift >= 32 {
                return None;
            }
            let mut value = u64::from(w >> 5 & 0xffff) << shift;
            if w & (1 << 30) == 0 {
                value = !value;
            }
            self.put(
                dst,
                if value as u32 == filter {
                    Value::Filter
                } else {
                    Value::Unknown
                },
            );
            return Some(());
        }
        let ins = arm64::decode(w, pc);
        match ins.mnemonic.as_str() {
            "ldr" | "ldur" | "ldp" | "str" | "stur" | "stp" => self.memory(&ins),
            "adr" | "adrp" | "add" | "sub" | "movi" | "fmov" | "cset" => {
                if ins.mnemonic == "cset" && self.flags == Flags::Unrelated {
                    // A previous, unrelated predicate fed CSET. Never use
                    // it as the selector. Require a fresh comparison.
                    self.flags = Flags::Unknown;
                }
                if let Some(dst) = reg(ins.operands.first()?) {
                    if dst == SP {
                        return None;
                    }
                    if dst < SP {
                        self.put(dst as usize, Value::Unknown);
                    }
                }
                Some(())
            }
            _ => None,
        }
    }

    fn memory(&mut self, ins: &Instruction) -> Option<()> {
        let m = ins.memory.as_ref()?;
        let load = ins.mnemonic.starts_with("ld");
        let sp = m.base == "sp";
        let (width, count) = stack::layout(ins)?;
        if m.writeback
            || m.index.is_some()
            || (!sp && !load)
            || (load && count == 2 && ins.operands[0] == ins.operands[1])
        {
            return None;
        }
        for (i, name) in ins.operands.get(..count)?.iter().enumerate() {
            let r = reg(name).filter(|&r| r < SP).map(usize::from);
            let offset = m.offset + width * i as i64;
            if load {
                if let Some(dst) = r {
                    let slot = self
                        .stack
                        .iter()
                        .find(|s| sp && s.offset == offset && s.width == width);
                    self.put(dst, slot.map_or(Value::Unknown, |s| s.value));
                }
            } else {
                // Even a SIMD or zero store can overlap a saved selector.
                self.stack
                    .retain(|s| s.offset + s.width <= offset || offset + width <= s.offset);
                if let Some(src) = r {
                    let value = self.regs[src].at_width(width);
                    if value != Value::Unknown {
                        self.stack.push(Spill {
                            offset,
                            width,
                            value,
                        });
                    }
                }
            }
        }
        Some(())
    }
}
