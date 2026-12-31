use super::Native;
use anyhow::{Context, Result, ensure};
use gimli::{EndianSlice, LittleEndian, Reader};
use object::elf;
use std::collections::HashMap;

/// Dense aligned slots are common in generated registration tables. Each
/// group covers 64 consecutive pointer slots. Its bitmap plus the rank of
/// the first slot gives an exact position in the original sorted array.
pub(super) struct Index {
    base: u64,
    groups: Vec<(u64, usize)>,
}

impl Index {
    fn build(fixups: &[(u64, u64)]) -> Option<Self> {
        let base = fixups.first()?.0;
        let count = usize::try_from((fixups.last()?.0 - base) / 512 + 1).ok()?;
        // Keep the ordinary binary search on small or sparse tables. Cap
        // the index at one group per 16 fixups regardless of the VA span.
        if fixups.len() < 512 || count > fixups.len() / 16 {
            return None;
        }
        let mut groups = vec![(0, 0); count];
        for (i, &(slot, _)) in fixups.iter().enumerate() {
            if slot & 7 != 0 {
                return None;
            }
            let offset = slot - base;
            let (bits, first) = &mut groups[(offset / 512) as usize];
            let bit = 1u64 << ((offset / 8) & 63);
            if *bits == 0 {
                *first = i;
            } else if *bits & bit != 0 {
                // Preserve the existing binary-search tie break.
                return None;
            }
            *bits |= bit;
        }
        Some(Self { base, groups })
    }

    pub(super) fn position(&self, slot: u64) -> Option<usize> {
        if slot & 7 != 0 {
            return None;
        }
        let offset = slot.checked_sub(self.base)?;
        let &(bits, first) = self.groups.get(usize::try_from(offset / 512).ok()?)?;
        let bit = 1u64 << ((offset / 8) & 63);
        (bits & bit != 0).then(|| first + (bits & (bit - 1)).count_ones() as usize)
    }
}

/// Bound a run of file-backed pointer starts using the same first
/// matching PT_LOAD as Native::bytes_at. An earlier segment starting
/// farther ahead can shadow this segment, even if that earlier segment
/// has fewer than eight bytes remaining. Stop before its first byte.
fn slot_window(segments: &[super::Segment<'_>], address: u64) -> std::ops::Range<u64> {
    let mut end = u64::MAX;
    for s in segments {
        if address < s.start {
            end = end.min(s.start);
        } else if address - s.start < s.bytes.len() as u64 {
            // PT_LOAD validation excludes wrapping ends and file sizes
            // larger than memory sizes. The last eight bytes form a slot.
            let file_end = s.start + s.bytes.len() as u64;
            return address..end.min(file_end.saturating_sub(7));
        }
    }
    0..0
}

const DT_RELR: u32 = 36;
const DT_ANDROID_REL: u32 = 0x6000_000f;
const DT_ANDROID_RELR: u32 = 0x6fff_e000;
const DT_ANDROID_RELA: u32 = 0x60000011;
const DT_ANDROID_RELASZ: u32 = 0x60000012;

// Linkers commonly put a short run of symbol-based relocations after a
// much longer ordered run of relative ones. Only merge when slots are
// unique. Otherwise preserve the old lookup's tie break on the *original*
// input, including already sorted runs of equal keys.
fn order_fixups(rows: &mut [(u64, u64)]) {
    let Some(i) = rows.windows(2).position(|r| r[0].0 >= r[1].0) else {
        return;
    };
    let split = i + 1;
    if rows[i].0 == rows[split].0 {
        if rows[split..].is_sorted_by_key(|r| r.0) {
            return;
        }
    } else if rows.len() - split <= (rows.len() / 16).min(8192) && merge_tail(rows, split) {
        return;
    }
    rows.sort_unstable_by_key(|r| r.0);
}

fn merge_tail(rows: &mut [(u64, u64)], split: usize) -> bool {
    let mut tail = rows[split..].to_vec();
    tail.sort_unstable_by_key(|r| r.0);
    if tail.windows(2).any(|w| w[0].0 == w[1].0) {
        return false;
    }
    // Find the gaps before moving anything. The search range shrinks
    // monotonically and each prefix record is moved at most once.
    let mut gaps = Vec::with_capacity(tail.len());
    let mut start = 0;
    for &(slot, _) in &tail {
        let Err(gap) = rows[start..split].binary_search_by_key(&slot, |r| r.0) else {
            return false;
        };
        start += gap;
        gaps.push(start);
    }
    let mut end = split;
    for (i, (item, at)) in tail.into_iter().zip(gaps).enumerate().rev() {
        rows.copy_within(at..end, at + i + 1);
        rows[at + i] = item;
        end = at;
    }
    true
}

impl Native<'_> {
    pub(super) fn read_relocations(
        &mut self,
        dynamic: &HashMap<u32, u64>,
        file_len: usize,
        buffer: super::RelocationBuffer,
    ) -> Result<()> {
        // Unsupported REL/RELR tables (including Android packed variants)
        // leave the address space usable, but withhold immutable literals.
        let mut blocked = [elf::DT_REL, DT_RELR, DT_ANDROID_REL, DT_ANDROID_RELR]
            .iter()
            .all(|tag| !dynamic.contains_key(tag))
            .then(Vec::new);
        let ro_end = self
            .segments
            .iter()
            .filter(|s| s.flags & !elf::PF_X == elf::PF_R)
            .map(|s| s.start + s.bytes.len() as u64)
            .max()
            .unwrap_or_default();
        // A loader write may also target zero-fill outside file-backed
        // data. Keep only sites that could overlap a guard or a literal.
        let bss_start = self
            .segments
            .iter()
            .filter(|s| s.flags == (elf::PF_R | elf::PF_W))
            .map(|s| (s.start + s.bytes.len() as u64, s.memory_end))
            .filter(|&(start, end)| start < end)
            .map(|(start, _)| start.saturating_sub(15))
            .min()
            .unwrap_or(u64::MAX);
        let mut relro = self.relro.take();
        let mut mark = |slot: u64, info: u64| {
            let kind = info as u32;
            // An unaligned or variable-width write can overlap another
            // slot. Do not infer any new constant pointers in that case.
            if !slot.is_multiple_of(8)
                || matches!(kind, elf::R_AARCH64_COPY | elf::R_AARCH64_TLSDESC)
            {
                relro = None;
            } else if let Some(r) = &mut relro {
                r.record(slot, info);
            }
            if slot >= ro_end && slot < bss_start && kind != elf::R_AARCH64_COPY {
                return;
            }
            if kind == elf::R_AARCH64_COPY {
                blocked = None; // symbol-sized write
            } else if let Some(list) = &mut blocked
                && self.segments.iter().any(|s| {
                    let file_end = s.start + s.bytes.len() as u64;
                    let (start, end) = if s.flags & !elf::PF_X == elf::PF_R {
                        (s.start, file_end)
                    } else if s.flags == (elf::PF_R | elf::PF_W) {
                        (file_end, s.memory_end)
                    } else {
                        return false;
                    };
                    slot < end && start < slot.saturating_add(16)
                })
            {
                list.push(slot);
                if kind == elf::R_AARCH64_TLSDESC {
                    list.push(slot.saturating_add(8));
                }
            }
        };
        let mut window = 0..0;
        let mut fixups = buffer.0;
        debug_assert!(fixups.is_empty());
        let mut record = |slot: u64, info: u64, addend: i64| {
            mark(slot, info);
            let value = match info as u32 {
                elf::R_AARCH64_RELATIVE => addend as u64,
                elf::R_AARCH64_ABS64 | elf::R_AARCH64_GLOB_DAT | elf::R_AARCH64_JUMP_SLOT => {
                    let Some(sym) = dynamic
                        .get(&elf::DT_SYMTAB)
                        .and_then(|base| base.checked_add((info >> 32) * 24))
                        .and_then(|s| self.bytes_at(s, 24))
                    else {
                        return;
                    };
                    // Undefined imports have no address in this image.
                    if sym[6..8] == [0, 0] {
                        return;
                    }
                    u64::from_le_bytes(sym[8..16].try_into().unwrap()).wrapping_add_signed(addend)
                }
                _ => return,
            };
            if !window.contains(&slot) {
                window = slot_window(&self.segments, slot);
                if window.is_empty() {
                    return;
                }
            }
            fixups.push((slot, value));
        };
        for (tag, size_tag) in [
            (elf::DT_RELA, elf::DT_RELASZ),
            (DT_ANDROID_RELA, DT_ANDROID_RELASZ),
        ] {
            let Some(&base) = dynamic.get(&tag) else {
                continue;
            };
            let size =
                usize::try_from(*dynamic.get(&size_tag).context("missing relocation size")?)?;
            if size == 0 {
                continue;
            }
            let bytes = self
                .bytes_at(base, size)
                .context("invalid relocation range")?;
            if tag == DT_ANDROID_RELA {
                android_rela(bytes, file_len / 8, &mut record)?;
            } else {
                ensure!(
                    size.is_multiple_of(24)
                        && dynamic.get(&elf::DT_RELAENT).is_none_or(|&n| n == 24),
                    "invalid ELF64 RELA entry size"
                );
                for r in bytes.as_chunks::<24>().0 {
                    record(
                        u64::from_le_bytes(r[..8].try_into().unwrap()),
                        u64::from_le_bytes(r[8..16].try_into().unwrap()),
                        i64::from_le_bytes(r[16..].try_into().unwrap()),
                    );
                }
            }
        }
        order_fixups(&mut fixups);
        // PLT targets may be unresolved imports. They still receive writes.
        if let Some(&base) = dynamic.get(&elf::DT_JMPREL) {
            let table = dynamic
                .get(&elf::DT_PLTRELSZ)
                .filter(|len| {
                    len.is_multiple_of(24)
                        && dynamic.get(&elf::DT_PLTREL) == Some(&(elf::DT_RELA as u64))
                })
                .and_then(|&len| self.bytes_at(base, usize::try_from(len).ok()?));
            if let Some(table) = table {
                for row in table.as_chunks::<24>().0 {
                    mark(
                        u64::from_le_bytes(row[..8].try_into().unwrap()),
                        u64::from_le_bytes(row[8..16].try_into().unwrap()),
                    );
                }
            } else {
                blocked = None;
            }
        }
        if let Some(list) = &mut blocked {
            list.sort_unstable();
            self.relro = relro;
        }
        self.readonly_fixups = blocked;
        self.relocation_index = Index::build(&fixups);
        self.relocations = fixups;
        Ok(())
    }
}

/// Android packs runs of relocations with shared offset, info and addend
/// deltas. Deltas carry over group boundaries, including negative steps.
fn android_rela(bytes: &[u8], limit: usize, mut record: impl FnMut(u64, u64, i64)) -> Result<()> {
    const INFO: i64 = 1;
    const OFFSET: i64 = 2;
    const ADDEND: i64 = 4;
    const HAS_ADDEND: i64 = 8;
    let mut r = EndianSlice::new(
        bytes.strip_prefix(b"APS2").context("invalid APS2 header")?,
        LittleEndian,
    );
    let mut remaining = usize::try_from(r.read_sleb128()?)?;
    ensure!(remaining <= limit, "impossible APS2 relocation count");
    let mut address = r.read_sleb128()?;
    let mut addend = 0i64;
    while remaining > 0 {
        let count = usize::try_from(r.read_sleb128()?)?;
        ensure!(count != 0 && count <= remaining, "invalid APS2 group size");
        remaining -= count;
        let flags = r.read_sleb128()?;
        ensure!((0..=15).contains(&flags), "invalid APS2 group flags");
        let offset = (flags & OFFSET != 0)
            .then(|| r.read_sleb128())
            .transpose()?;
        let info = (flags & INFO != 0).then(|| r.read_sleb128()).transpose()?;
        if flags & HAS_ADDEND == 0 {
            addend = 0;
        } else if flags & ADDEND != 0 {
            addend = addend
                .checked_add(r.read_sleb128()?)
                .context("APS2 addend overflow")?;
        }
        for _ in 0..count {
            let delta = match offset {
                Some(n) => n,
                None => r.read_sleb128()?,
            };
            address = address.checked_add(delta).context("APS2 offset overflow")?;
            let kind = match info {
                Some(n) => n,
                None => r.read_sleb128()?,
            };
            if flags & (HAS_ADDEND | ADDEND) == HAS_ADDEND {
                addend = addend
                    .checked_add(r.read_sleb128()?)
                    .context("APS2 addend overflow")?;
            }
            record(u64::try_from(address)?, kind as u64, addend);
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::{Index, android_rela, order_fixups};

    #[test]
    fn slot_window_agrees_with_first_file_mapping_even_for_overlaps() {
        use super::super::Segment;
        let segment = |start, len| Segment {
            start,
            memory_end: start + 96,
            offset: 0,
            bytes: &[0u8; 64][..len],
            flags: 0,
        };
        let segments = [
            segment(28, 4),
            segment(111, 0),
            segment(64, 12),
            segment(8, 64),
            segment(69, 64),
            segment(146, 16),
        ];
        let mut window = 0..0;
        for addr in (0..200)
            .chain((0..200).rev())
            .chain([u64::MAX, 32, 31, 27, 28, 69, 64])
        {
            if !window.contains(&addr) {
                window = super::slot_window(&segments, addr);
            }
            let expected = segments
                .iter()
                .find(|s| addr.wrapping_sub(s.start) < s.bytes.len() as u64)
                .is_some_and(|s| addr - s.start + 8 <= s.bytes.len() as u64);
            assert_eq!(window.contains(&addr), expected, "{addr} in {window:?}");
        }
        assert!(super::slot_window(&segments, 8).contains(&27));
        assert!(!super::slot_window(&segments, 8).contains(&28));
    }

    #[test]
    fn tail_merge_matches_full_sort_and_preserves_duplicate_ties() {
        let check = |mut rows: Vec<(u64, u64)>| {
            let mut expected = rows.clone();
            if !expected.is_sorted_by_key(|r| r.0) {
                expected.sort_unstable_by_key(|r| r.0);
            }
            order_fixups(&mut rows);
            assert_eq!(rows, expected);
        };
        check(vec![]);
        let mut prefix: Vec<_> = (1..=512).map(|i| (i * 16, i)).collect();
        for n in 0..=48 {
            let mut rows = prefix.clone();
            rows.extend((0..n).map(|i| (((i * 197) % 521) * 16 + 8, 1024 + i)));
            check(rows);
        }
        for suffix in [
            vec![0, 1, 2, 17, 18, u64::MAX],
            vec![1, 3, 1, 4],
            vec![3, 16, 0, 1],
        ] {
            let mut rows = prefix.clone();
            rows.extend(
                suffix
                    .into_iter()
                    .enumerate()
                    .map(|(i, slot)| (slot, i as u64 + 2048)),
            );
            check(rows);
        }
        prefix[1].0 = 16;
        check(prefix.clone());
        prefix.push((0, 0));
        check(prefix);
    }

    #[test]
    fn bitmap_matches_binary_search_across_gaps_and_group_edges() {
        let base = u64::MAX - 8191;
        let slots: Vec<_> = (0..1024)
            .filter(|i| !(64..128).contains(i) && i % 7 != 1)
            .map(|i| (base + i * 8, i))
            .collect();
        let index = Index::build(&slots).unwrap();
        for slot in base - 8..=u64::MAX {
            let expected = slots.binary_search_by_key(&slot, |r| r.0).ok();
            assert_eq!(index.position(slot), expected, "slot {slot:#x}");
        }
    }

    #[test]
    fn ambiguous_unaligned_and_sparse_relocations_keep_original_lookup() {
        let mut slots: Vec<_> = (0..512).map(|i| (i * 8, i)).collect();
        assert!(Index::build(&slots).is_some());
        for end in [510 * 8, 511 * 8 + 1, u64::MAX - 7] {
            slots[511].0 = end;
            assert!(Index::build(&slots).is_none());
        }
        assert!(Index::build(&slots[..1]).is_none());
        assert!(Index::build(&[]).is_none());
    }

    #[test]
    fn android_groups_share_deltas_and_reset_addends() {
        let mut bytes = b"APS2".to_vec();
        bytes.extend([5, 0]);
        bytes.extend([2, 11, 8, 1, 24, 0x7c]); // shared stride and info, addends +24, -4
        bytes.extend([2, 15, 8, 2, 4]); // shared addend
        bytes.extend([1, 0, 0x68, 3]); // backwards by 24, no addend
        let mut records = Vec::new();
        android_rela(&bytes, 5, |a, k, v| records.push((a, k, v))).unwrap();
        assert_eq!(
            records,
            [(8, 1, 24), (16, 1, 20), (24, 2, 24), (32, 2, 24), (8, 3, 0)]
        );
        assert!(android_rela(&bytes, 4, |_, _, _| {}).is_err());
        assert!(android_rela(&bytes[..bytes.len() - 1], 5, |_, _, _| {}).is_err());
        assert!(android_rela(b"APS2\x02\0\0\0", 2, |_, _, _| {}).is_err());
    }
}
