//! Cheap prefix filters at DWARF function entries. A prefix is only a work
//! list hint; the binders must prove the complete relevant instruction form.
use super::{Helper, Native, branch, word};
use std::collections::HashMap;

pub(super) type Known = HashMap<u64, Helper>;
pub(super) const PUSH_LR: u32 = 0xf81f0ffe;
pub(super) const POP_LR: u32 = 0xf84107fe;
pub(super) const RET: u32 = 0xd65f03c0;
pub(super) const DMB: u32 = 0xd5033bbf;
pub(super) const ZERO_X1: u32 = 0xaa1f03e1;
pub(super) const SAVE_A: u32 = 0xa9bf4ffe;
pub(super) const SAVE_B: u32 = 0xa9bf7bf3;
pub(super) const ALLOC: u32 = 0xd10083ff;
pub(super) const SPILL: u32 = 0xa900fbff;

/// Both scans inspect the instruction after BTI. Keep PACIASP visible
/// to the wrapper verifier, which must prove a matching AUTIASP.
#[derive(Clone, Copy)]
pub(super) struct Entry<'a> {
    pub pc: u64,
    pub first: u32,
    bytes: &'a [u8],
}

impl<'a> Entry<'a> {
    pub fn read(n: &Native<'a>, start: u64) -> Option<Self> {
        let at = |pc| {
            let bytes = n.tail(pc)?;
            let first = u32::from_le_bytes(*bytes.first_chunk()?);
            Some(Self { pc, first, bytes })
        };
        let entry = at(start)?;
        if matches!(entry.first, 0xd503245f | 0xd503249f | 0xd50324df) {
            at(start.checked_add(4)?)
        } else {
            Some(entry)
        }
    }

    fn body(self) -> Option<u64> {
        self.pc
            .checked_add(if self.first == 0xd503233f { 4 } else { 0 })
    }
}

pub(super) fn head(n: &Native<'_>, start: u64) -> Option<u64> {
    Entry::read(n, start)?.body()
}

#[derive(Default)]
pub(super) struct Sites {
    pub calls: Vec<u64>,
    pub empty_message: Vec<u64>,
    pub no_method: Vec<u64>,
    pub saved: Vec<u64>,
    pub metadata: Vec<u64>,
    pub guards: Vec<u64>,
    pub interface: Vec<u64>,
    pub isinst: Vec<u64>,
    pub cast: Vec<u64>,
    pub memory: Vec<u64>,
    pub shared: Vec<u64>,
    pub stub_ctor: Vec<u64>,
    pub generic_lookup: Vec<u64>,
}
impl Sites {
    pub fn consider(&mut self, n: &Native<'_>, start: u64, entry: Entry<'_>) {
        let Some(p) = entry.body() else { return };
        // A PAC prefix may end a segment. Resolve the body separately
        // in that case, just as for the optional BTI above.
        let bytes = if p == entry.pc {
            entry.bytes
        } else {
            let Some(bytes) = n.bytes_at(p, 12) else {
                return;
            };
            bytes
        };
        let Some(words) = bytes.as_chunks::<4>().0.first_chunk::<3>() else {
            return;
        };
        let [a, b, c] = words.map(u32::from_le_bytes);
        if super::stub_ctor::candidate(a, b, c) {
            self.stub_ctor.push(start);
        }
        if super::shared::candidate(a, b, c) {
            self.shared.push(start);
        }
        if super::memory::candidate(a, b, c) {
            self.memory.push(start);
        }
        match a {
            PUSH_LR if b >> 26 == 0x25 || b & 0xffc07fff == 0xa9007c1f => self.calls.push(start),
            0xd100c3ff if matches!(b, 0xa9024ffe | 0xa9027bf3) && c == 0xf9400008 => {
                self.cast.push(start)
            }
            0xd100c3ff
                if b & 0xffc003e0 == 0xa90003e0
                    && c & 0xffc003e0 == 0xa90003e0
                    && p.checked_add(20).and_then(|pc| word(n, pc)) == Some(0xf9400275) =>
            {
                self.isinst.push(start)
            }
            ALLOC if b == SPILL => self.empty_message.push(start),
            ZERO_X1 if b >> 26 == 5 => self.no_method.push(start),
            SAVE_A | SAVE_B if b == 0xaa0003f3 && (c >> 26 == 0x25 || c == 0x52800100) => {
                if c == 0x52800100
                    || word(n, p + 12).is_some_and(|w| {
                        w == 0xaa1303e0 || matches!(w & 0xffc003ff, 0xb9400260 | 0xf9400260)
                    })
                {
                    self.saved.push(start)
                }
            }
            0x52800021 if b >> 26 == 5 => self.metadata.push(start),
            _ if a & 0xffc003ff == 0x39400008 && b == 0x37080068 && c == 0xaa1f03e8 => {
                self.generic_lookup.push(start)
            }
            _ if matches!(
                (a & 0xffc003ff, b),
                (0xb9400008, 0x34000048) | (0x39400008, 0x37000048) | (0xf9400008, 0xb4000048)
            ) || a == 0xb4000040 && b == RET =>
            {
                self.guards.push(start)
            }
            _ if a & 0xffc003e0 == 0xa98003e0
                && b & 0xffc003e0 == 0xa90003e0
                && c & 0xffc003e0 == 0xa90003e0 =>
            {
                self.interface.push(start)
            }
            _ => {}
        }
    }
}

pub(super) struct Body {
    pub pc: u64,
    pub ops: Vec<u32>,
}
impl Body {
    pub fn read(n: &Native<'_>, start: u64, max: usize) -> Option<Self> {
        let pc = head(n, start)?;
        let bytes = usize::try_from(n.function_end(start)?.checked_sub(pc)?).ok()?;
        if !bytes.is_multiple_of(4) || bytes > max * 4 {
            return None;
        }
        let ops = n
            .bytes_at(pc, bytes)?
            .as_chunks::<4>()
            .0
            .iter()
            .copied()
            .map(u32::from_le_bytes)
            .collect();
        Some(Self { pc, ops })
    }
    pub fn call(&self, n: &Native<'_>, i: usize) -> Option<u64> {
        self.ops.get(i)?;
        branch(n, self.pc + i as u64 * 4, true)
    }
    pub fn jump(&self, n: &Native<'_>, i: usize) -> Option<u64> {
        self.ops.get(i)?;
        branch(n, self.pc + i as u64 * 4, false)
    }
    pub fn jumps(&self, n: &Native<'_>, i: usize, known: &Known, name: &str) -> bool {
        self.jump(n, i)
            .and_then(|a| known.get(&a))
            .is_some_and(|h| h.name == name)
    }
    pub fn calls(&self, n: &Native<'_>, i: usize, known: &Known, name: &str) -> bool {
        self.call(n, i)
            .and_then(|a| known.get(&a))
            .is_some_and(|h| h.name == name)
    }
}

// Materialized ADRP + ADD references, including independent pairs interleaved
// by instruction scheduling. Both instructions must use the specified register.
pub(super) fn pointer(pc: u64, ops: &[u32], r: u32) -> Option<u64> {
    let (i, &adrp) = ops
        .iter()
        .enumerate()
        .find(|(_, w)| **w & 0x9f00001f == 0x90000000 | r)?;
    let page = super::page(pc + i as u64 * 4, adrp)?;
    let &add = ops[i + 1..]
        .iter()
        .find(|&&w| w & 0xffc003ff == 0x91000000 | (r << 5) | r)?;
    page.checked_add(u64::from(add >> 10 & 4095))
}
