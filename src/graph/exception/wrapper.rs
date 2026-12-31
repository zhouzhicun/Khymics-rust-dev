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

impl Wrapper<'_> {
    pub(super) fn call(&self, pc: u64, name: &str) -> Option<()> {
        let t = destination(pc, self.code.word(pc)?, true)?;
        (self.model.helpers.get(&t)?.name == name).then_some(())
    }
    pub(super) fn site(&self, pc: u64) -> Option<&ExceptionSite> {
        self.sites
            .get(self.sites.partition_point(|s| s.end <= pc))
            .filter(|s| s.covers(pc))
    }

    // Resolve the actual Class* from a read-only relocation to a writable
    // TypeInfo usage slot. The display name "Exception" is ambiguous.
    fn system_exception(&self, pc: u64) -> Option<()> {
        let adrp = self.code.word(pc)?;
        let ldr = self.code.word(pc + 4)?;
        if adrp & 0x9f00_001f != 0x9000_0000 || ldr & 0xffc0_03ff != 0xf940_0000 {
            return None;
        }
        let slot = page(pc, adrp)?.checked_add(u64::from(ldr >> 10 & 4095) * 8)?;
        self.exception_slot(slot)?;
        self.call(pc + 8, "il2cpp_codegen_initialize_runtime_metadata_inline")
    }

    fn exception_slot(&self, slot: u64) -> Option<()> {
        let n = &self.model.native;
        let va = n.pointer(slot)?;
        if !n.fixed_pointer(slot) || !n.writable_slot(va) {
            return None;
        }
        let (1, idx) = unpack(n.pointer(va)?, self.model.md.version)? else {
            return None;
        };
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
        if !(19..=28).contains(&saved)
            || d.exception_regs & (1 << saved) == 0
            || w(0)? != restore
            || w(2)? != 0xaa0003e0 | saved
        {
            return None;
        }
        self.call(p + 4, "__cxa_begin_catch")?;
        let init = if w(3)? & 0xffe0ffff == 0xaa0003e0 {
            let reg = w(3)? >> 16 & 31;
            if !(19..=28).contains(&reg) || reg == saved || d.writes & (1 << reg) != 0 {
                return None;
            }
            self.exception_slot(held(reg)?)?;
            self.call(p + 16, "il2cpp_codegen_initialize_runtime_metadata_inline")?;
            p + 16
        } else {
            self.system_exception(p + 12)?;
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
        self.call(init + 12, "il2cpp_class_is_assignable_from")?;
        let test = self.code.word(init + 16)?;
        if test & 0xfff8_001f != 0x3600_0000 {
            return None;
        } // TBZ W0,#0
        let reject = (init + 16).checked_add_signed(i64::from(((test << 13) as i32) >> 16))?;
        self.rethrows(reject, saved, *info)?;
        self.call(init + 20, "__cxa_end_catch")?;
        for pc in [p + 4, init + 20, reject + 4, d.unmatched + 4] {
            if self.site(pc)?.landing_pad.is_some() {
                return None;
            }
        }

        // Both the test and throw can unwind through a cleanup for this
        // catch. It must end the catch and resume the *new* exception.
        let cleanup = d.unmatched.checked_sub(8)?;
        for pc in [init, init + 12, reject + 28] {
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
        unwind_resume(n, &self.model.helpers, resume).then_some(init + 24)
    }
}
