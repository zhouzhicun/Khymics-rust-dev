//! IL2CPP stack record [pending exception, pointer to enumerator]. Prove
//! that normal exit, a managed throw and foreign unwind all invoke the
//! same closed method on the same local. The normal call and private
//! record have already been checked by enumerator promotion.
use super::{Dispatch, Wrapper};
use crate::{
    helpers::{destination, page, unwind_resume},
    native::{CatchType, ExceptionAction},
    usage::unpack,
};

pub(crate) struct Dispose {
    pub target: u64,
    pub spec: u32,
    pub link: u32,
    pub continuation: u64,
    pub forwarded: Option<u64>,
    /// Saved register and its bool value when MoveNext returns false.
    pub exhausted: Option<(u32, bool)>,
    /// A callee-saved register proven to point at the MethodInfo slot
    /// throughout the protected subgraph. Some pads instead reload it.
    pub slot_reg: Option<u32>,
}

const RETHROW: &str = "il2cpp_codegen_rethrow";

impl Wrapper<'_> {
    fn metadata(&self, pc: u64, adrp: u32, ldr: u32) -> Option<(u32, u32)> {
        let n = &self.model.native;
        let reg = adrp & 31;
        if !(2..=17).contains(&reg)
            || adrp & 0x9f00_0000 != 0x9000_0000
            || ldr & 0xffc0_03ff != 0xf940_0000 | (reg << 5) | reg
        {
            return None;
        }
        let slot = page(pc, adrp)?.checked_add(u64::from(ldr >> 10 & 4095) * 8)?;
        let va = n.pointer(slot)?;
        if !n.fixed_pointer(slot) || !n.writable_slot(va) {
            return None;
        }
        let (6, spec) = unpack(n.pointer(va)?, self.model.md.version)? else {
            return None;
        };
        Some((reg, spec))
    }
}

// Compiler-generated cleanup thunk. The first argument is the exact
// address of the two-word record. It calls Dispose(record[1],method)
// then rethrows record[0] iff non-null. Never follow arbitrary callees.
fn thunk(code: &[u32]) -> Option<u32> {
    let [
        0xa9bf4ffe,
        adrp,
        0xaa0003f3,
        _,
        0xf9400400,
        arg,
        _,
        0xf9400260,
        0xb5000060,
        0xa8c14ffe,
        0xd65f03c0,
        _,
    ] = code
    else {
        return None;
    };
    let reg = adrp & 31;
    (*arg == 0xf9400001 | reg << 5).then_some(reg)
}

fn from_stack(w: u32, op: u32, reg: u32, offset: u32) -> bool {
    offset.is_multiple_of(8) && offset / 8 < 4096 && w == op | (offset / 8) << 10 | reg
}

impl Wrapper<'_> {
    fn check_thunk(&self, start: u64, expected: &Dispose) -> Option<()> {
        let n = &self.model.native;
        if n.function_end(start)? != start.checked_add(48)? {
            return None;
        }
        let ops: [u32; 12] = std::array::from_fn({
            let bytes = n.bytes_at(start, 48)?.as_chunks::<4>().0;
            |i| u32::from_le_bytes(bytes[i])
        });
        let reg = thunk(&ops)?;
        if self.metadata(start + 4, ops[1], ops[3])? != (reg, expected.spec)
            || destination(start + 24, ops[6], true)? != expected.target
            || self
                .model
                .helpers
                .get(&destination(start + 44, ops[11], true)?)?
                .name
                != RETHROW
        {
            return None;
        }
        Some(())
    }

    /// Unmatched foreign exceptions and faults while ending a catch
    /// enter the same cleanup thunk with the unwinder pointer preserved.
    fn cleanup(&self, d: &Dispatch, end_catch: u64, expected: &Dispose) -> Option<()> {
        let site = self.site(end_catch)?;
        if !site.cleanup_only() {
            return None;
        }
        let start = site.landing_pad?;
        let save = self.code.word(start)?;
        let r = save & 31;
        if !(19..=28).contains(&r) || save != 0xaa0003e0 | r {
            return None;
        }
        if d.unmatched == start {
            if d.exception_regs & 1 == 0 {
                return None;
            }
        } else if d.unmatched != start + 4 || d.exception_regs & (1 << r) == 0 {
            return None;
        }
        if self.code.word(start + 4)? != 0x910003e0 | expected.link << 10
            || self.code.word(start + 12)? != 0xaa0003e0 | r << 16
        {
            return None;
        }
        let pc = start + 8;
        self.check_thunk(destination(pc, self.code.word(pc)?, true)?, expected)?;
        let terminate = self.site(pc)?;
        if !matches!(
            &terminate.actions[..],
            [ExceptionAction::Catch {
                target: CatchType::Any,
                ..
            }]
        ) {
            return None;
        }
        self.call(terminate.landing_pad?, "cxa_terminate_caught")?;
        let tail = start + 16;
        let resume = destination(tail, self.code.word(tail)?, true)?;
        if self.site(tail)?.landing_pad.is_some() {
            return None;
        }
        unwind_resume(&self.model.native, &self.model.helpers, resume).then_some(())
    }

    pub(crate) fn disposes(&self, d: &Dispatch, expected: &Dispose) -> Option<()> {
        let mut pc = d.matched;
        let word = |p| self.code.word(p);
        if let Some(r) = move_to_x0(word(pc)?) {
            if d.exception_regs & (1 << r) == 0 {
                return None;
            }
            pc += 4;
        } else if d.exception_regs & 1 == 0 {
            return None;
        }
        self.call(pc, "__cxa_begin_catch")?;
        if self.site(pc)?.landing_pad.is_some() {
            return None;
        }
        let load = word(pc + 4)?;
        let src = load & 31;
        if src == 31 || load != 0xf9400000 | src {
            return None;
        }
        pc += 8;
        let mut obj = src;
        if word(pc)? & !31 == 0xaa0003e0 | src << 16 {
            obj = word(pc)? & 31;
            pc += 4;
        }
        if !(19..=28).contains(&obj) || !from_stack(word(pc)?, 0xf90003e0, src, expected.link) {
            return None;
        }
        pc += 4;
        self.call(pc, "__cxa_end_catch")?;
        self.cleanup(d, pc, expected)?;
        pc += 4;
        let base = if word(pc)? & 0x9f000000 == 0x90000000 {
            // ADRP and its pointer load may straddle the independent
            // stack receiver load, which always writes X0.
            let a = word(pc + 4)?;
            let b = word(pc + 8)?;
            let (slot, receiver) = if from_stack(a, 0xf94003e0, 0, expected.link + 8) {
                (b, a)
            } else {
                (a, b)
            };
            let (r, spec) = self.metadata(pc, word(pc)?, slot)?;
            if spec != expected.spec || !from_stack(receiver, 0xf94003e0, 0, expected.link + 8) {
                return None;
            }
            pc += 12;
            r
        } else {
            let r = expected.slot_reg?;
            if r == obj || r == src || d.writes & (1 << r) != 0 {
                return None;
            }
            if !from_stack(word(pc)?, 0xf94003e0, 0, expected.link + 8) {
                return None;
            }
            pc += 4;
            r
        };
        if word(pc)? != 0xf9400001 | base << 5 {
            return None;
        }
        pc += 4;
        if destination(pc, word(pc)?, true)? != expected.target
            || self.site(pc)?.landing_pad.is_some()
        {
            return None;
        }
        pc += 4;
        let test = word(pc)?;
        let rethrow = if let Some(join) = cbz_target(pc, test, obj) {
            if join != expected.continuation && Some(join) != expected.forwarded {
                return None;
            }
            pc + 4
        } else {
            if !exhausted_join(
                pc,
                [test, word(pc + 4)?, word(pc + 8)?],
                obj,
                expected.exhausted?,
                expected.continuation,
            ) {
                return None;
            }
            pc + 12
        };
        if move_to_x0(word(rethrow)?)? != obj || self.site(rethrow + 4)?.landing_pad.is_some() {
            return None;
        }
        self.call(rethrow + 4, RETHROW)
    }
}

// CBNZ Xexception, rethrow; MOV Wresult, #1 (or WZR); B normal.
// Only the null sentinel may skip rethrow. Its value must reproduce the
// exhausted MoveNext exit and rejoin immediately after normal Dispose.
fn exhausted_join(
    pc: u64,
    [test, set, branch]: [u32; 3],
    obj: u32,
    (reg, one): (u32, bool),
    continuation: u64,
) -> bool {
    test == 0xb5000060 | obj
        && set == (if one { 0x52800020 } else { 0x2a1f03e0 }) | reg
        && destination(pc + 8, branch, false) == Some(continuation)
}

fn cbz_target(pc: u64, w: u32, obj: u32) -> Option<u64> {
    if w & 0xff00001f != 0xb4000000 | obj {
        return None;
    }
    let words = ((w << 8) as i32) >> 13;
    pc.checked_add_signed(i64::from(words) * 4)
}

fn move_to_x0(word: u32) -> Option<u32> {
    (word & 0xffe0_ffff == 0xaa00_03e0).then_some(word >> 16 & 31)
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn signed_cbz_displacement_excludes_the_register_bits() {
        for reg in [0, 7, 8, 16, 19, 28] {
            assert_eq!(cbz_target(0x2000, 0xb4ffffe0 | reg, reg), Some(0x1ffc));
            assert_eq!(cbz_target(0x2000, 0xb4000060 | reg, reg), Some(0x200c));
            assert_eq!(cbz_target(0x2000, 0xb5000060 | reg, reg), None);
        }
        assert_eq!(cbz_target(0, 0xb4fffff3, 19), None);
    }
    #[test]
    fn cleanup_requires_original_record_receiver_and_rethrow_arm() {
        let ops = [
            0xa9bf4ffe, 0x90000008, 0xaa0003f3, 0xf9400108, 0xf9400400, 0xf9400101, 0x94000001,
            0xf9400260, 0xb5000060, 0xa8c14ffe, 0xd65f03c0, 0x94000001,
        ];
        assert_eq!(thunk(&ops), Some(8));
        for i in [0, 2, 4, 5, 7, 8, 9, 10] {
            let mut bad = ops;
            bad[i] ^= 1;
            assert_eq!(thunk(&bad), None);
        }
        assert_eq!(thunk(&ops[..11]), None);
        assert!(from_stack(0xf9400be0, 0xf94003e0, 0, 16));
        assert!(!from_stack(0xf9400be0, 0xf94003e0, 0, 8));
        assert!(!from_stack(0xf9400be0, 0xf94003e0, 0, 17));
        assert!(!from_stack(0xf9400be0, 0xf94003e0, 1, 16));
    }

    #[test]
    fn null_arm_must_reproduce_the_exhausted_result_and_exact_join() {
        let check = |ops, one| exhausted_join(0x2040, ops, 20, (19, one), 0x2000);
        let yes = [0xb5000074, 0x52800033, 0x17ffffee];
        let no = [0xb5000074, 0x2a1f03f3, 0x17ffffee];
        assert!(check(yes, true));
        assert!(check(no, false));
        assert!(!check(yes, false));
        assert!(!check(no, true));
        for (i, bit) in [
            (0, 0),
            (0, 5),
            (0, 24),
            (0, 31),
            (1, 0),
            (1, 5),
            (1, 31),
            (2, 0),
            (2, 31),
        ] {
            let mut bad = yes;
            bad[i] ^= 1 << bit;
            assert!(!check(bad, true));
        }
    }
}
