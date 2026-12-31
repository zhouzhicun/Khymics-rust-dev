//! Read-only IL2CPP address space. All addresses are ELF virtual addresses,
//! before the loader adds its image base. Raw bytes never include fixups.
use anyhow::{Context, Result, ensure};
use gimli::{BaseAddresses, EhFrame, EhFrameHdr, EndianSlice, ParsedEhFrameHdr, UnwindSection};
use object::read::elf::{Dyn, FileHeader, ProgramHeader, SectionHeader};
use object::{LittleEndian as Le, elf};
use std::collections::HashMap;

mod exception;
pub use exception::{CatchType, ExceptionAction, ExceptionError, ExceptionSite, FunctionFrame};
mod registration;
mod type_index;
pub(crate) use type_index::TypeIndex;
mod reloc;
mod relro;
use registration::{Metadata, Module};

#[derive(Clone, Copy, Debug)]
pub struct TypeInfo {
    pub kind: u8,
    pub attributes: u16,
    pub by_ref: bool,
    /// Definition index for class, value type or generic instance.
    pub definition: Option<u32>,
    /// Relocated Il2CppType.data union. Interpretation depends on kind.
    pub data: u64,
}

struct Segment<'a> {
    start: u64,
    memory_end: u64,
    offset: u64,
    bytes: &'a [u8],
    flags: u32,
}

type DwarfReader<'a> = EndianSlice<'a, gimli::LittleEndian>;

struct Unwind<'a> {
    header: ParsedEhFrameHdr<DwarfReader<'a>>,
    frames: EhFrame<DwarfReader<'a>>,
    bases: BaseAddresses,
}

/// Empty storage handed from a completed image to the next input in the
/// same batch slot. No raw or indexed view of a previous image escapes.
#[derive(Default)]
pub(crate) struct RelocationBuffer(Vec<(u64, u64)>);
impl RelocationBuffer {
    // Limit idle storage independently of the number of loader entries.
    const MAX_ENTRIES: usize = (32 << 20) / size_of::<(u64, u64)>();
}

pub struct Native<'a> {
    segments: Vec<Segment<'a>>,
    sections: &'a [elf::SectionHeader64<Le>],
    relocations: Vec<(u64, u64)>,
    relocation_index: Option<reloc::Index>,
    relro: Option<relro::Relro>,
    // All potential loader writes into read-only bytes or BSS, including unresolved
    // imports. None disables literal folding for unsupported relocation tables.
    readonly_fixups: Option<Vec<u64>>,
    modules: HashMap<&'a str, Module>,
    code: Option<u64>,
    metadata: Option<Metadata>,
    exceptions: exception::Sections,
    unwind: Option<Unwind<'a>>,
}

impl<'a> Native<'a> {
    pub fn parse(data: &'a [u8], images: &[String]) -> Result<Self> {
        Self::read_image(data)?.register(images)
    }

    pub(crate) fn register(mut self, images: &[String]) -> Result<Self> {
        self.discover(images)?;
        Ok(self)
    }

    pub(crate) fn read_image(data: &'a [u8]) -> Result<Self> {
        Self::read_image_with_buffer(data, RelocationBuffer::default())
    }

    pub(crate) fn into_relocation_buffer(mut self) -> RelocationBuffer {
        if self.relocations.capacity() > RelocationBuffer::MAX_ENTRIES {
            return RelocationBuffer::default();
        }
        self.relocations.clear();
        RelocationBuffer(self.relocations)
    }

    pub(crate) fn read_image_with_buffer(data: &'a [u8], buffer: RelocationBuffer) -> Result<Self> {
        let elf = elf::FileHeader64::<Le>::parse(data).context("invalid ELF64 header")?;
        ensure!(
            elf.is_little_endian() && elf.e_machine(Le) == elf::EM_AARCH64,
            "expected a little-endian AArch64 ELF"
        );
        let mut segments = Vec::new();
        let mut dynamic = HashMap::new();
        let mut unwind_header = None;
        let mut relro = None;
        for ph in elf.program_headers(Le, data)? {
            let start = ph.p_vaddr(Le);
            match ph.p_type(Le) {
                elf::PT_LOAD => {
                    let bytes = ph.data(Le, data).ok().context("truncated PT_LOAD")?;
                    ensure!(
                        ph.p_filesz(Le) <= ph.p_memsz(Le)
                            && start.checked_add(ph.p_memsz(Le)).is_some(),
                        "invalid PT_LOAD at {start:#x}"
                    );
                    segments.push(Segment {
                        start,
                        memory_end: start + ph.p_memsz(Le),
                        offset: ph.p_offset(Le),
                        bytes,
                        flags: ph.p_flags(Le),
                    });
                }
                elf::PT_DYNAMIC => {
                    for entry in ph.dynamic(Le, data)?.unwrap_or_default() {
                        if entry.d_tag(Le) == 0 {
                            break;
                        }
                        if let Some(tag) = entry.tag32(Le) {
                            dynamic.insert(tag, entry.d_val(Le));
                        }
                    }
                }
                elf::PT_GNU_RELRO => {
                    let len = if relro.is_none() && ph.p_filesz(Le) <= ph.p_memsz(Le) {
                        ph.p_filesz(Le)
                    } else {
                        0
                    };
                    relro = Some((start, len, ph.p_offset(Le)));
                }
                elf::PT_GNU_EH_FRAME => unwind_header = ph.data(Le, data).ok().map(|s| (start, s)),
                _ => {}
            }
        }
        let text = segments
            .iter()
            .find(|s| s.flags & elf::PF_X != 0)
            .context("no executable PT_LOAD")?
            .start;
        let mut image = Self {
            relro: relro.and_then(|r| relro::Relro::new(&segments, r)),
            segments,
            sections: elf
                .section_headers(Le, data)
                .ok()
                .filter(|s| s.len() <= 4096)
                .unwrap_or_default(),
            relocations: vec![],
            relocation_index: None,
            readonly_fixups: None,
            modules: HashMap::new(),
            code: None,
            metadata: None,
            exceptions: exception::Sections::default(),
            unwind: None,
        };
        if let Ok(strings) = elf.section_strings(Le, data, image.sections) {
            for s in image.sections {
                if let Ok(name) = strings.get(s.sh_name(Le)) {
                    image.exceptions.register(name, s);
                }
            }
        }
        image.read_relocations(&dynamic, data.len(), buffer)?;
        image.unwind = unwind_header.and_then(|(va, hdr)| {
            let bases = BaseAddresses::default().set_text(text).set_eh_frame_hdr(va);
            let header = EhFrameHdr::new(hdr, gimli::LittleEndian)
                .parse(&bases, 8)
                .ok()?;
            let frames_va = header.eh_frame_ptr().direct().ok()?;
            let frames = EhFrame::new(image.tail(frames_va)?, gimli::LittleEndian);
            Some(Unwind {
                header,
                frames,
                bases: bases.set_eh_frame(frames_va),
            })
        });
        Ok(image)
    }

    fn segment(&self, va: u64) -> Option<&Segment<'a>> {
        self.segments
            .iter()
            .find(|s| va.wrapping_sub(s.start) < s.bytes.len() as u64)
    }

    // File-backed remainder of this single load segment. Callers that
    // move to a new VA must recheck its mapping before reading there.
    pub(crate) fn tail(&self, va: u64) -> Option<&'a [u8]> {
        let s = self.segment(va)?;
        s.bytes.get((va - s.start) as usize..)
    }

    /// Only return ranges fully backed by one file segment. BSS is not code.
    pub fn bytes_at(&self, va: u64, len: usize) -> Option<&'a [u8]> {
        self.tail(va)?.get(..len)
    }

    /// A literal must fit one unambiguous, file-backed, read-only PT_LOAD.
    pub(crate) fn readonly(&self, va: u64, len: usize) -> Option<&'a [u8]> {
        self.immutable_bytes(va, len, None)
    }

    /// Some linkers put both .text and .rodata in one RX segment. Only a
    /// bounded relative dispatch may consult these bytes. Ordinary literal
    /// folding still requires a non-executable segment.
    pub(crate) fn jump_table_bytes(&self, va: u64, len: usize, entry: u64) -> Option<&'a [u8]> {
        self.immutable_bytes(va, len, Some(entry))
    }

    // Some ELF linkers describe immutable literals, unwind metadata and
    // the function region with one RX PROGBITS section. Admit only a
    // dispatch table in its prefix before both unwind tables and the
    // first indexed function. Metadata ordering is additional evidence;
    // bounds, element stride, local targets and CFG checks remain mandatory.
    fn merged_prefix(&self, end: u64, limit: u64, entry: u64) -> Option<()> {
        let unwind = self.unwind.as_ref()?;
        let header = unwind.bases.eh_frame_hdr.section?;
        let frames = unwind.bases.eh_frame.section?;
        let (first, _) = unwind.header.table()?.iter(&unwind.bases).next().ok()??;
        let first = first.direct().ok()?;
        if !(end <= header && header < frames && frames < first && first <= entry && entry < limit)
        {
            return None;
        }
        // A coarse PC lookup can also return the FDE of a containing
        // function. Require exact starts for both the first table entry
        // and this method, including their complete extent in the section.
        for start in [first, entry] {
            let fde = unwind
                .header
                .table()?
                .fde_for_address(
                    &unwind.frames,
                    &unwind.bases,
                    start,
                    EhFrame::cie_from_offset,
                )
                .ok()?;
            if start % 4 != 0
                || fde.initial_address() != start
                || fde.len() == 0
                || start.checked_add(fde.len())? > limit
            {
                return None;
            }
        }
        Some(())
    }

    fn immutable_bytes(&self, va: u64, len: usize, table: Option<u64>) -> Option<&'a [u8]> {
        let end = va.checked_add(len as u64)?;
        if len == 0 {
            return None;
        }
        let mut matches = self
            .segments
            .iter()
            .filter(|s| s.start < end && va < s.memory_end);
        let segment = matches.next()?;
        if matches.next().is_some() {
            return None;
        }
        if segment.flags != elf::PF_R {
            let entry = table?;
            if segment.flags != (elf::PF_R | elf::PF_X) {
                return None;
            }
            // Exactly one allocated section may intersect this range. Require
            // the same file mapping as PT_LOAD, not just matching addresses.
            let alloc = u64::from(elf::SHF_ALLOC);
            let mut sections = self.sections.iter().filter(|s| {
                s.sh_flags(Le) & alloc != 0
                    && s.sh_size(Le) != 0
                    && s.sh_addr(Le) < end
                    && s.sh_addr(Le).saturating_add(s.sh_size(Le)) > va
            });
            let s = sections.next()?;
            let start = s.sh_addr(Le);
            let limit = start.checked_add(s.sh_size(Le))?;
            if sections.next().is_some()
                || s.sh_type(Le) != elf::SHT_PROGBITS
                || start > va
                || limit < end
                || limit > segment.start + segment.bytes.len() as u64
                || s.sh_offset(Le)
                    != segment
                        .offset
                        .checked_add(start.checked_sub(segment.start)?)?
            {
                return None;
            }
            if s.sh_flags(Le) != alloc {
                if s.sh_flags(Le) != (alloc | u64::from(elf::SHF_EXECINSTR)) {
                    return None;
                }
                self.merged_prefix(end, limit, entry)?;
            }
        }
        let fixups = self.readonly_fixups.as_ref()?;
        let pos = fixups.partition_point(|&slot| slot < end);
        if pos > 0 && fixups[pos - 1].saturating_add(8) > va {
            return None;
        }
        let offset = usize::try_from(va.checked_sub(segment.start)?).ok()?;
        segment.bytes.get(offset..)?.get(..len)
    }

    pub fn is_executable(&self, va: u64) -> bool {
        self.segment(va).is_some_and(|s| s.flags & elf::PF_X != 0)
    }

    fn word(&self, va: u64) -> Option<u32> {
        Some(u32::from_le_bytes(self.bytes_at(va, 4)?.try_into().ok()?))
    }

    fn raw(&self, va: u64) -> Option<u64> {
        Some(u64::from_le_bytes(self.bytes_at(va, 8)?.try_into().ok()?))
    }

    /// Dynamic RELA addends are often the only place the pointer is stored.
    /// RELR and unrelocated values already contain the link-time value in situ.
    pub fn pointer(&self, address: u64) -> Option<u64> {
        let position = match &self.relocation_index {
            Some(index) => index.position(address),
            None => self
                .relocations
                .binary_search_by_key(&address, |r| r.0)
                .ok(),
        };
        position
            .map(|i| self.relocations[i].1)
            .or_else(|| self.raw(address))
    }

    /// Walk sorted call sites and CFI rows together. Cold epilogues can
    /// interrupt otherwise identical rows. Only compare facts where there
    /// is a call, and require coverage of every call by this exact FDE.
    /// Limit optional metadata work independently of the function size.
    pub(crate) fn common_frame<T: Eq>(
        &self,
        va: u64,
        mut calls: impl Iterator<Item = u64>,
        read: impl Fn(&gimli::UnwindTableRow<usize>) -> Option<T>,
    ) -> Option<T> {
        let unwind = self.unwind.as_ref()?;
        let fde = unwind
            .header
            .table()?
            .fde_for_address(&unwind.frames, &unwind.bases, va, EhFrame::cie_from_offset)
            .ok()?;
        if fde.initial_address() != va
            || !self.is_executable(va)
            || !self.is_executable(va.checked_add(fde.len())?.checked_sub(1)?)
        {
            return None;
        }
        let mut ctx = gimli::UnwindContext::new();
        let mut rows = fde.rows(&unwind.frames, &unwind.bases, &mut ctx).ok()?;
        let mut pc = calls.next()?;
        let mut common = None;
        for _ in 0..256 {
            let row = rows.next_row().ok()??;
            if !row.contains(pc) {
                continue;
            }
            let fact = read(row)?;
            if common.as_ref().is_some_and(|v| v != &fact) {
                return None;
            }
            common = Some(fact);
            while row.contains(pc) {
                let Some(next) = calls.next() else {
                    return common;
                };
                if next <= pc {
                    return None;
                }
                pc = next;
            }
        }
        None
    }

    /// Exact exclusive end from DWARF. Do not infer a function extent from
    /// the next managed pointer, which could cross thunks and padding.
    pub fn function_end(&self, va: u64) -> Option<u64> {
        self.function_range(va).map(|r| r.end)
    }

    pub(crate) fn function_range(&self, va: u64) -> Option<std::ops::Range<u64>> {
        let frame = self.function_frame(va)?;
        Some(frame.start..frame.end)
    }
}

#[cfg(test)]
pub(crate) mod tests;

impl Native<'_> {
    pub(crate) fn writable_slot(&self, address: u64) -> bool {
        address.is_multiple_of(8)
            && self
                .segment(address)
                .is_some_and(|s| s.flags & (elf::PF_W | elf::PF_X) == elf::PF_W)
    }

    /// Guard flags often live after p_filesz. Do not widen file-backed
    /// metadata or instruction reads to include the zero-filled range.
    pub(crate) fn bss_flag(&self, address: u64) -> bool {
        let mut hits = self
            .segments
            .iter()
            .filter(|s| s.start <= address && address < s.memory_end);
        let Some(s) = hits.next() else { return false };
        hits.next().is_none()
            && s.flags == (elf::PF_R | elf::PF_W)
            && address - s.start >= s.bytes.len() as u64
            && self.readonly_fixups.as_ref().is_some_and(|fixups| {
                let n = fixups.partition_point(|&va| va <= address);
                n == 0 || address - fixups[n - 1] >= 8
            })
    }
}
