//! Validate a managed type test inside an Itanium C++ catch. Using the
//! selector alone would absorb both foreign and rethrown exceptions.
use super::{Detached, Dispatch, ExceptionSite};
use crate::{
    helpers::{destination, exception_wrapper, page, unwind_resume},
    model::Model,
    native::{CatchType, ExceptionAction},
    usage::unpack,
};

pub(crate) struct Wrapper<'a> {
    pub model: &'a Model<'a>,
    pub code: &'a Detached<'a>,
    pub sites: &'a [ExceptionSite],
}

/// First instruction on the accepted path. Neither end_catch nor any
/// user code on that path has been consumed yet.
pub(crate) struct Accepted {
    pub pc: u64,
    pub saved: u32,
    pub object: bool,
}

impl Wrapper<'_> {
    pub(crate) fn call(&self, pc: u64, name: &str) -> Option<()> {
        let t = destination(pc, self.code.word(pc)?, true)?;
        (self.model.helpers.get(&t)?.name == name).then_some(())
    }
    pub(crate) fn site(&self, pc: u64) -> Option<&ExceptionSite> {
        self.sites
            .get(self.sites.partition_point(|s| s.end <= pc))
            .filter(|s| s.covers(pc))
    }

    // Resolve the actual Class* from a read-only relocation to a writable
    // TypeInfo usage slot. The display name "Exception" is ambiguous.
    pub(crate) fn initialized_type(&self, pc: u64) -> Option<u32> {
        let adrp = self.code.word(pc)?;
        let ldr = self.code.word(pc + 4)?;
        if adrp & 0x9f00_001f != 0x9000_0000 || ldr & 0xffc0_03ff != 0xf940_0000 {
            return None;
        }
        let slot = page(pc, adrp)?.checked_add(u64::from(ldr >> 10 & 4095) * 8)?;
        self.call(pc + 8, "il2cpp_codegen_initialize_runtime_metadata_inline")?;
        self.slot_type(slot)
    }

    fn slot_type(&self, slot: u64) -> Option<u32> {
        let n = &self.model.native;
        let va = n.pointer(slot)?;
        if !n.fixed_pointer(slot) || !n.writable_slot(va) {
            return None;
        }
        let (1, idx) = unpack(n.pointer(va)?, self.model.md.version)? else {
            return None;
        };
        Some(idx)
    }

    pub(crate) fn system_exception(&self, idx: u32) -> Option<()> {
        let t = self.model.info(idx)?;
        let def = t.definition? as usize;
        let d = self.model.md.types.get(def)?;
        let image = self
            .model
            .md
            .images
            .get(*self.model.image_of_type.get(def)?)?;
        if t.kind != 0x12
            || t.by_ref
            || d.namespace != "System"
            || d.name != "Exception"
            || !matches!(
                image.name.as_str(),
                "mscorlib.dll" | "System.Private.CoreLib.dll"
            )
        {
            return None;
        }
        Some(())
    }

    // Reject a failed managed type test only if the exact same object
    // is repackaged, with the same RTTI and a null destructor.
    fn rethrows(&self, pc: u64, saved: u32, info: u64) -> Option<()> {
        let w = |i: u64| self.code.word(pc + i * 4);
        if w(0)? != 0x52800100 || w(6)? != 0xaa1f03e2 {
            return None;
        }
        self.call(pc + 4, "__cxa_allocate_exception")?;
        let tmp = w(2)? & 31;
        if !(1..=17).contains(&tmp)
            || w(2)? != 0xf9400000 | (saved << 5) | tmp
            || w(3)? != 0xf9000000 | tmp
        {
            return None;
        }
        let (adrp, add) = (w(4)?, w(5)?);
        if adrp & 0x9f00_001f != 0x9000_0001
            || add & 0xffc0_03ff != 0x91000021
            || page(pc + 16, adrp)?.checked_add(u64::from(add >> 10 & 4095))? != info
        {
            return None;
        }
        self.call(pc + 28, "__cxa_throw")
    }

    /// Prove the two rejection paths and return the point immediately
    /// after end_catch on a successful System.Exception test.
    pub(crate) fn system_catch(&self, d: &Dispatch, actions: &[ExceptionAction]) -> Option<u64> {
        self.managed_catch(d, actions, |_| None)
    }

    /// Some landing pads reuse an exception metadata slot from the
    /// normal path. The caller proves its address at every throw site.
    pub(crate) fn managed_catch(
        &self,
        d: &Dispatch,
        actions: &[ExceptionAction],
        held: impl FnOnce(u32) -> Option<u64>,
    ) -> Option<u64> {
        let a = self.accepted(d, actions, held)?;
        if a.object || self.site(a.pc)?.landing_pad.is_some() {
            return None;
        }
        self.call(a.pc, "__cxa_end_catch")?;
        Some(a.pc + 4)
    }

    pub(crate) fn accepted(
        &self,
        d: &Dispatch,
        actions: &[ExceptionAction],
        held: impl FnOnce(u32) -> Option<u64>,
    ) -> Option<Accepted> {
        let n = &self.model.native;
        let [
            ExceptionAction::Catch {
                target: CatchType::Address(info),
                filter,
            },
            ExceptionAction::Cleanup,
        ] = actions
        else {
            return None;
        };
        if *filter != d.filter || !exception_wrapper(n, *info) {
            return None;
        }
        let p = d.matched;
        let w = |i: u64| self.code.word(p + i * 4);
        let saved = w(0)? >> 16 & 31;
        let restore = 0xaa0003e0 | (saved << 16);
        if !(19..=28).contains(&saved) || d.exception_regs & (1 << saved) == 0 || w(0)? != restore {
            return None;
        }
        self.call(p + 4, "__cxa_begin_catch")?;
        let mut object = w(2)? != 0xaa0003e0 | saved;
        let (test_call, init) = if object {
            let (slot, offset) = object_load(p, saved, w)?;
            if !n.fixed_pointer(slot)
                || !self
                    .model
                    .defaults
                    .as_ref()?
                    .object_slot(n.pointer(slot)?, offset)
            {
                return None;
            }
            (p + 32, None)
        } else {
            let init = if w(3)? & 0xffe0ffff == 0xaa0003e0 {
                let reg = w(3)? >> 16 & 31;
                if !(19..=28).contains(&reg) || reg == saved || d.writes & (1 << reg) != 0 {
                    return None;
                }
                self.system_exception(self.slot_type(held(reg)?)?)?;
                self.call(p + 16, "il2cpp_codegen_initialize_runtime_metadata_inline")?;
                p + 16
            } else {
                // Some IL2CPP versions test the intrinsic OBJECT type
                // through a relocated TypeInfo slot, just like typed catches.
                // Keep that distinct from System.Exception even on this path.
                let idx = self.initialized_type(p + 12)?;
                let target = self.model.info(idx)?;
                if !target.by_ref && target.kind == 0x1c {
                    object = true;
                } else {
                    self.system_exception(idx)?;
                }
                p + 20
            };
            let load = self.code.word(init + 4)?;
            let object = load & 31;
            if !(1..=17).contains(&object)
                || load != 0xf9400000 | (saved << 5) | object
                || self.code.word(init + 8)? != 0xf9400001 | (object << 5)
            {
                return None;
            }
            (init + 12, Some(init))
        };
        self.call(test_call, "il2cpp_class_is_assignable_from")?;
        let test = self.code.word(test_call + 4)?;
        if test & 0xfff8_001f != 0x3600_0000 {
            return None;
        } // TBZ W0,#0
        let reject = (test_call + 4).checked_add_signed(i64::from(((test << 13) as i32) >> 16))?;
        self.rethrows(reject, saved, *info)?;
        for pc in [p + 4, reject + 4, d.unmatched + 4] {
            if self.site(pc)?.landing_pad.is_some() {
                return None;
            }
        }

        // Both the test and throw can unwind through a cleanup for this
        // catch. It must end the catch and resume the *new* exception.
        let cleanup = d.unmatched.checked_sub(8)?;
        for pc in init.into_iter().chain([test_call, reject + 28]) {
            let s = self.site(pc)?;
            let pad = s.landing_pad?;
            if !s.cleanup_only()
                || (pad != cleanup
                    && destination(pad, self.code.word(pad)?, false) != Some(cleanup))
            {
                return None;
            }
        }
        if self.code.word(cleanup)? != 0xaa0003e0 | saved || self.code.word(d.unmatched)? != restore
        {
            return None;
        }
        self.call(cleanup + 4, "__cxa_end_catch")?;
        let terminate = self.site(cleanup + 4)?;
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
        let tail = d.unmatched + 4;
        let resume = destination(tail, self.code.word(tail)?, true)?;
        unwind_resume(n, &self.model.helpers, resume).then_some(Accepted {
            pc: test_call + 8,
            saved,
            object,
        })
    }
}

// The scheduler can move ADRP across the save of the wrapped exception.
// Keep the two scratch registers distinct until both loads have consumed
// their bases. Only a checked defaults-table slot can denote System.Object.
fn object_load(p: u64, saved: u32, word: impl Fn(u64) -> Option<u32>) -> Option<(u64, u64)> {
    let adrp = word(2)?;
    let base = adrp & 31;
    let ldr = word(4)?;
    let obj = word(5)? & 31;
    if !(2..=17).contains(&base)
        || !(2..=17).contains(&obj)
        || base == obj
        || adrp & 0x9f00_0000 != 0x9000_0000
        || word(3)? != 0xaa00_03e0 | saved
        || ldr & 0xffc0_03ff != 0xf940_0000 | base << 5 | base
        || word(5)? != 0xf940_0000 | obj
        || word(6)? & 0xffc0_03ff != 0xf940_0000 | base << 5
        || word(7)? != 0xf940_0001 | obj << 5
    {
        return None;
    }
    let slot = page(p + 8, adrp)?.checked_add(u64::from(ldr >> 10 & 4095) * 8)?;
    Some((slot, u64::from(word(6)? >> 10 & 4095) * 8))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn defaults_and_object_must_reach_separate_type_operands() {
        let words = [
            0, 0, 0x9000000a, 0xaa0003f4, 0xf940214a, 0xf9400009, 0xf9400940, 0xf9400121,
        ];
        let load = |w: [u32; 8]| object_load(0xffc, 20, |i| w.get(i as usize).copied());
        assert_eq!(load(words), Some((0x1040, 16)));
        for (i, w) in [
            (2, 0x90000009),
            (3, 0xaa0003f3),
            (4, 0xf940212a),
            (5, 0xf940000a),
            (5, 0xf9400409),
            (6, 0xf9400920),
            (7, 0xf9400141),
        ] {
            let mut bad = words;
            bad[i] = w;
            assert_eq!(load(bad), None);
        }
    }
}
