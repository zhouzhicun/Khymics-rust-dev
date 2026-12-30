//! A pointer in a writable PT_LOAD is generally mutable. A unique local
//! RELATIVE relocation in the file-backed portion of GNU_RELRO is fixed
//! after loading. This does not make the pointee or its contents constant.
use super::{Native, Segment, elf};

pub(super) struct Relro {
    start: u64,
    slots: Box<[u8]>,
}

impl Relro {
    pub(super) fn new(
        segments: &[Segment<'_>],
        (start, len, offset): (u64, u64, u64),
    ) -> Option<Self> {
        let end = start.checked_add(len)?;
        if !start.is_multiple_of(8) || !(8..=64 * 1024 * 1024).contains(&len) {
            return None;
        }
        let mut loads = segments
            .iter()
            .filter(|s| s.start < end && start < s.memory_end);
        let s = loads.next()?;
        let delta = start.checked_sub(s.start)?;
        if loads.next().is_some()
            || s.flags != (elf::PF_R | elf::PF_W)
            || s.offset.checked_add(delta)? != offset
            || delta.checked_add(len)? > s.bytes.len() as u64
        {
            return None;
        }
        Some(Self {
            start,
            slots: vec![0; usize::try_from(len / 8).ok()?].into_boxed_slice(),
        })
    }
    pub(super) fn record(&mut self, slot: u64, info: u64) {
        let offset = slot.wrapping_sub(self.start);
        if offset / 8 >= self.slots.len() as u64 {
            return;
        }
        let state = &mut self.slots[(offset / 8) as usize];
        // 0 untouched, 1 fixed, 2 competing or nonlocal relocation.
        *state = if *state == 0 && info == u64::from(elf::R_AARCH64_RELATIVE) {
            1
        } else {
            2
        };
    }
}

impl Native<'_> {
    pub(crate) fn fixed_pointer(&self, slot: u64) -> bool {
        let Some(r) = &self.relro else { return false };
        let offset = slot.wrapping_sub(r.start);
        offset.is_multiple_of(8) && r.slots.get((offset / 8) as usize) == Some(&1)
    }
}
