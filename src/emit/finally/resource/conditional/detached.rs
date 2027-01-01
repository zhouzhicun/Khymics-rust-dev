use super::*;

#[derive(Clone, Copy)]
enum Exception {
    Saved(u32),
    Spill(u32),
}

impl Exception {
    fn save(w: u32) -> Option<Self> {
        let r = w & 31;
        if w == 0xaa0003e0 | r && (19..=28).contains(&r) {
            Some(Self::Saved(r))
        } else if w & 0xffc003ff == 0xf90003e0 {
            Some(Self::Spill(w))
        } else {
            None
        }
    }
    fn reload(self) -> u32 {
        match self {
            Self::Saved(r) => 0xaa0003e0 | r << 16,
            Self::Spill(w) => w | 0x00400000,
        }
    }
}

impl Release<'_> {
    pub(super) fn verify(&self, w: &Wrapper<'_>, d: &Dispatch) -> Option<()> {
        let word = |pc| w.code.word(pc);
        let mut p = d.matched;
        let (rx, pending) = (self.rx, self.pending);
        // The Itanium wrapper may live in X0 or be restored from a
        // nonvolatile alias. Check the alias on every incoming action.
        let saved = if word(p)? & 0xffe0ffff == 0xaa0003e0 {
            let r = word(p)? >> 16 & 31;
            if !(19..=28).contains(&r)
                || [rx, pending].contains(&r)
                || d.exception_regs & (1 << r) == 0
            {
                return None;
            }
            p += 4;
            Some(r)
        } else {
            if d.exception_regs & 1 == 0 {
                return None;
            }
            None
        };
        if d.writes & !saved.map_or(0, |r| 1 << r) != 0
            || w.site(p)?.landing_pad.is_some()
            || word(p + 4)? != 0xf9400000 | pending
            || destination(p + 12, word(p + 12)?, false)? != self.resume
        {
            return None;
        }
        w.call(p, "__cxa_begin_catch")?;
        w.call(p + 8, "__cxa_end_catch")?;
        let end = w.site(p + 8)?;
        if !end.cleanup_only() {
            return None;
        }
        // Both foreign unwind and an exception from end_catch enter
        // exactly the same cleanup copy. Their pending flags differ.
        let store = end.landing_pad?;
        let saved_exception = Exception::save(word(store)?)?;
        let mut u = d.unmatched;
        if let Some(r) = saved {
            if !matches!(saved_exception,Exception::Saved(s) if r==s) {
                return None;
            }
        } else {
            if word(u)? != word(store)? {
                return None;
            }
            u += 4;
        }
        let mut start = store.checked_add(4)?;
        if word(u)? != 0xaa1f03e0 | pending || destination(u + 4, word(u + 4)?, false)? != start {
            return None;
        }
        let slot = if let Some(addr) = self.slot_address {
            let (r, other) = metadata(start, word(start)?, word(start + 4)?)?;
            if other != addr {
                return None;
            }
            start += 8;
            r
        } else {
            self.slot
        };
        if [rx, pending].contains(&slot)
            || matches!(saved_exception,Exception::Saved(r) if [rx,pending,slot].contains(&r))
            || word(start)? != 0xf9400001 | slot << 5
            || word(start + 4)? != 0xaa0003e0 | rx << 16
            || destination(start + 8, word(start + 8)?, true)? != self.cast
            || word(start + 12)? != 0xaa0003e0 | rx
            || word(start + 20)? != 0xf9400008 | rx << 5
            || word(start + 24)? != 0xf9400001 | slot << 5
        {
            return None;
        }
        let copy = start + 28;
        let tail = copy + 4 * self.lookup.len() as u64;
        if pad::cb(word(start + 16)?, start + 16, 0, false)? != tail {
            return None;
        }
        let terminate = pad::termination(w, start + 8)?;
        let span = self.lookup.first()?.ins.pc..self.trigger;
        for (i, s) in self.lookup.iter().enumerate() {
            let pc = copy + 4 * i as u64;
            if !pad::same_instruction(s, pc, word(pc)?, &span)
                || matches!(s.ins.flow, Flow::Call(_) | Flow::CallIndirect)
                    && pad::termination(w, pc)? != terminate
            {
                return None;
            }
        }
        if pad::cb(word(tail)?, tail, pending, true)? != tail + 12
            || word(tail + 4)? != saved_exception.reload()
            || w.site(tail + 8)?.landing_pad.is_some()
            || word(tail + 12)? != 0xaa0003e0 | pending << 16
            || pad::termination(w, tail + 16)? != terminate
        {
            return None;
        }
        w.call(tail + 16, pad::RETHROW)?;
        let t = destination(tail + 8, word(tail + 8)?, true)?;
        unwind_resume(&w.model.native, &w.model.helpers, t).then_some(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn unwind_restores_the_saved_exception_and_only_that_value() {
        for r in 19..=28 {
            let saved = Exception::save(0xaa0003e0 | r).unwrap();
            assert_eq!(saved.reload(), 0xaa0003e0 | r << 16);
        }
        for offset in [0, 1, 4095] {
            let spill = Exception::save(0xf90003e0 | offset << 10).unwrap();
            assert_eq!(spill.reload(), 0xf94003e0 | offset << 10);
        }
        for w in [
            0xaa0003f2, // volatile
            0xaa0003fd, // frame pointer
            0xaa0103f3, // wrong incoming value
            0x2a0003f3, // truncation
            0xf90003e1, // wrong spill value
            0xf9000000, // spill outside stack
            0xb90003e0, // partial spill
            0xf8008fe0, // writes SP
        ] {
            assert!(Exception::save(w).is_none(), "accepted {w:x}");
        }
    }

    #[test]
    fn relocated_slot_uses_the_effective_address_not_the_register_number() {
        // ADRP X21 / LDR X21,[X21,#8] and its X22 counterpart.
        let a = metadata(0x1040, 0x90000015, 0xf94006b5).unwrap();
        let b = metadata(0x1ff0, 0x90000016, 0xf94006d6).unwrap();
        assert_eq!(a, (21, 0x1008));
        assert_eq!(b, (22, a.1));
        assert_ne!(metadata(0x2020, 0x90000015, 0xf94006b5).unwrap().1, a.1);
        assert_eq!(metadata(0x1040, 0x90000015, 0xf94006d5), None);
        assert_eq!(metadata(0x1040, 0x90000015, 0xb94006b5), None);
        assert_eq!(metadata(0x1040, 0x90000000, 0xf9400400), None);
    }
}
