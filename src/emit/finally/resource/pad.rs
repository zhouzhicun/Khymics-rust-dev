//! Verify the two continuations of an IL2CPP wrapper. A selector hit
//! shares normal Dispose with a non-null pending exception. A miss and
//! a failed end_catch enter a detached copy and resume unwinding.
use super::Release;
use crate::{
    arm64::Flow,
    graph::{
        Step,
        exception::{Dispatch, Wrapper},
    },
    helpers::{destination, unwind_resume},
    native::{CatchType, ExceptionAction},
};

pub(super) const RETHROW: &str = "il2cpp_codegen_rethrow";

pub(super) fn cb(w: u32, pc: u64, reg: u32, nonzero: bool) -> Option<u64> {
    if w & 0xff00_001f != 0xb400_0000 | (u32::from(nonzero) << 24) | reg {
        return None;
    }
    pc.checked_add_signed(i64::from((((w << 8) as i32) >> 13) * 4))
}

// Only the BL displacement is relocatable. Every local jump must be
// contained in the copy. Identical ADR(P) or literal loads at different
// addresses need not reference the same memory.
pub(super) fn same_instruction(
    step: &Step,
    at: u64,
    copy: u32,
    span: &std::ops::Range<u64>,
) -> bool {
    match step.ins.flow {
        Flow::Call(t) => return destination(at, copy, true) == Some(t),
        Flow::Jump(t) | Flow::Conditional(t) if span.contains(&t) => (),
        Flow::CallIndirect => (),
        Flow::Next if copy & 0x1f00_0000 != 0x1000_0000 && copy & 0x3b00_0000 != 0x1800_0000 => (),
        _ => return false,
    }
    copy == step.ins.word
}

// Restoring x0, testing the selector and entering __cxa_begin_catch
// must not alter either input of the cleanup. Do not synthesize a
// catch: a successful match still rethrows the same managed exception.
impl Release<'_> {
    pub(super) fn exceptional(&self, w: &Wrapper<'_>, d: &Dispatch) -> Option<()> {
        let word = |pc| w.code.word(pc);
        let (rx, pending) = (self.rx, self.pending);
        let p = d.matched;
        let saved = (word(p)? >> 16) & 31;
        if !(19..=28).contains(&saved)
            || [rx, self.slot, pending].contains(&saved)
            || d.writes & !(0x3ffff | 1 << saved) != 0
            || d.exception_regs & (1 << saved) == 0
            || word(p)? != 0xaa0003e0 | saved << 16
            || w.site(p + 4)?.landing_pad.is_some()
            || word(p + 8)? != 0xf9400000 | pending
        {
            return None;
        }
        w.call(p + 4, "__cxa_begin_catch")?;
        w.call(p + 12, "__cxa_end_catch")?;
        let end = w.site(p + 12)?;
        if !end.cleanup_only() {
            return None;
        }
        let mut next = p + 16;
        if word(next)? == 0xaa1f03e0 | saved {
            next += 4;
        }
        let first = self.lookup.first()?.ins.pc;
        if cb(word(next)?, next, rx, true) == Some(first) {
            next += 4;
            if destination(next, word(next)?, false)? != self.check {
                return None;
            }
        } else if !self.guarded || destination(next, word(next)?, false)? != first - 4 {
            return None;
        }

        let save = end.landing_pad?;
        let start = save.checked_add(4)?;
        let u = d.unmatched;
        if word(u)? != 0xaa1f03e0 | pending
            || destination(u + 4, word(u + 4)?, false)? != start
            || word(save)? != 0xaa0003e0 | saved
        {
            return None;
        }
        // The foreign path repeats the same null-guarded interface
        // lookup, including the slow resolver and the indirect call.
        let tail = start.checked_add(4 + 4 * self.lookup.len() as u64)?;
        if cb(word(start)?, start, rx, false)? != tail {
            return None;
        }
        let span = first..self.check;
        let mut terminate = None;
        for (i, s) in self.lookup.iter().enumerate() {
            let pc = start + 4 + 4 * i as u64;
            if !same_instruction(s, pc, word(pc)?, &span) {
                return None;
            }
            if matches!(s.ins.flow, Flow::Call(_) | Flow::CallIndirect) {
                let dest = termination(w, pc)?;
                if terminate.replace(dest).is_some_and(|t| t != dest) {
                    return None;
                }
            }
        }
        if cb(word(tail)?, tail, pending, true)? != tail + 12
            || word(tail + 4)? != 0xaa0003e0 | saved << 16
            || w.site(tail + 8)?.landing_pad.is_some()
            || word(tail + 12)? != 0xaa0003e0 | pending << 16
            || termination(w, tail + 16)? != terminate?
        {
            return None;
        }
        w.call(tail + 16, RETHROW)?;
        let resume = destination(tail + 8, word(tail + 8)?, true)?;
        unwind_resume(&w.model.native, &w.model.helpers, resume).then_some(())
    }
}

pub(super) fn termination(w: &Wrapper<'_>, pc: u64) -> Option<u64> {
    let site = w.site(pc)?;
    let [
        ExceptionAction::Catch {
            target: CatchType::Any,
            ..
        },
    ] = site.actions.as_slice()
    else {
        return None;
    };
    let terminate = site.landing_pad?;
    w.call(terminate, "cxa_terminate_caught")?;
    Some(terminate)
}
