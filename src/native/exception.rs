//! Raw Itanium LSDA call-site facts for AArch64. Call-site offsets are
//! relative to the FDE start. Only landing pads are relative to LPStart.
//! Preserve both uncovered gaps and no-handler entries, even between two
//! sites with identical handlers. Neither may inherit an exceptional edge.
use super::{DwarfReader, Native, Unwind};
use gimli::{EhFrame, EndianSlice, Pointer, Reader, UnwindSection};
use object::{LittleEndian as Le, elf, read::elf::SectionHeader};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ExceptionError {
    /// No exact indexed FDE for the requested entry.
    MissingFrame,
    /// A table could not be decoded completely and unambiguously.
    Malformed,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FunctionFrame {
    pub start: u64,
    pub end: u64,
    lsda: Option<Pointer>,
}
impl FunctionFrame {
    pub fn has_lsda(&self) -> bool {
        self.lsda.is_some()
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CatchType {
    /// Only an actual zero entry in the type table means catch-all.
    Any,
    /// Address of a native type, often an IL2CPP wrapper.
    Address(u64),
    /// Unresolved nonzero pointer to an indirect type slot.
    Indirect(u64),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ExceptionAction {
    Cleanup,
    Catch { filter: u64, target: CatchType },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExceptionSite {
    pub start: u64,
    pub end: u64,
    pub landing_pad: Option<u64>,
    pub action_offset: u64,
    pub actions: Vec<ExceptionAction>,
}
impl ExceptionSite {
    pub fn covers(&self, pc: u64) -> bool {
        self.start <= pc && pc < self.end
    }
    pub fn cleanup_only(&self) -> bool {
        self.landing_pad.is_some() && self.actions.iter().all(|a| *a == ExceptionAction::Cleanup)
    }
}

#[derive(Default)]
pub(super) struct Sections {
    // (section VA, length, file offset). Stripped images may lack all names.
    tables: Vec<(u64, u64, u64)>,
    text: Option<u64>,
    got: Option<u64>,
    plt: Option<u64>,
}

impl Sections {
    pub(super) fn register(&mut self, name: &[u8], s: &elf::SectionHeader64<Le>) {
        let start = s.sh_addr(Le);
        match name {
            b".text" => self.text = Some(start),
            b".got" => self.got = Some(start),
            b".got.plt" => self.plt = Some(start),
            _ if name == b".gcc_except_table" || name.starts_with(b".gcc_except_table.") => {
                self.tables.push((start, s.sh_size(Le), s.sh_offset(Le)))
            }
            _ => (),
        }
    }
}

impl Native<'_> {
    /// The indexed FDE may cover an interior address. Check start before
    /// attributing a function's exception sites to a managed entry.
    pub fn function_frame(&self, va: u64) -> Option<FunctionFrame> {
        self.lookup_frame(va).ok()
    }

    pub(crate) fn lookup_frame(&self, va: u64) -> Result<FunctionFrame, ExceptionError> {
        use ExceptionError::*;
        let unwind = self.unwind.as_ref().ok_or(MissingFrame)?;
        let fde = unwind
            .header
            .table()
            .ok_or(MissingFrame)?
            .fde_for_address(&unwind.frames, &unwind.bases, va, EhFrame::cie_from_offset)
            .map_err(|e| {
                if e == gimli::Error::NoUnwindInfoForAddress {
                    MissingFrame
                } else {
                    Malformed
                }
            })?;
        let start = fde.initial_address();
        let end = start.checked_add(fde.len()).ok_or(Malformed)?;
        if end <= va || !self.is_executable(va) || !self.is_executable(end - 1) {
            return Err(Malformed);
        }
        let lsda = match fde.lsda() {
            None => None,
            Some(p) if self.null_lsda(unwind, &fde, p).ok_or(Malformed)? => None,
            other => other,
        };
        Ok(FunctionFrame { start, end, lsda })
    }

    // gimli has already added the relative base even to a raw zero LSDA
    // field. For PC-relative values only a pointer into this very FDE
    // can be such a null. Recover its exact field VA in that rare case.
    fn null_lsda(
        &self,
        u: &Unwind<'_>,
        fde: &gimli::FrameDescriptionEntry<DwarfReader<'_>>,
        ptr: Pointer,
    ) -> Option<bool> {
        let base = match fde.cie().lsda_encoding()?.application() {
            gimli::DW_EH_PE_absptr => 0,
            gimli::DW_EH_PE_textrel => u.bases.eh_frame.text?,
            gimli::DW_EH_PE_datarel => u.bases.eh_frame.data?,
            gimli::DW_EH_PE_funcrel => fde.initial_address(),
            gimli::DW_EH_PE_pcrel => {
                let start = u.bases.eh_frame.section?.checked_add(fde.offset() as u64)?;
                let off = ptr.pointer().wrapping_sub(start);
                if off >= fde.entry_len() as u64 + 12 {
                    return Some(false);
                }
                let mut data = reader(self.tail(start)?);
                let (len, _) = data.read_initial_length().ok()?;
                let prefix = self.tail(start)?.len() - data.len();
                let mut body = data.split(len).ok()?;
                body.skip(4).ok()?; // .eh_frame CIE reference
                let enc = fde
                    .cie()
                    .fde_address_encoding()
                    .unwrap_or(gimli::DW_EH_PE_absptr)
                    .0;
                scalar(&mut body, enc)?;
                scalar(&mut body, enc)?;
                body.read_uleb128().ok()?;
                start.checked_add((prefix + len - body.len()) as u64)?
            }
            _ => return None,
        };
        Some(ptr.pointer() == base)
    }

    /// Distinguish an absent LSDA, an empty table, and a failed decode.
    pub fn exception_sites(&self, va: u64) -> Result<Option<Vec<ExceptionSite>>, ExceptionError> {
        let frame = self.lookup_frame(va)?;
        if frame.start != va {
            return Err(ExceptionError::MissingFrame);
        }
        self.frame_exception_sites(&frame)
    }

    /// Reuse the unwind lookup used to determine the method extent.
    pub fn frame_exception_sites(
        &self,
        frame: &FunctionFrame,
    ) -> Result<Option<Vec<ExceptionSite>>, ExceptionError> {
        let Some(p) = frame.lsda else { return Ok(None) };
        let address = match p {
            Pointer::Direct(a) => a,
            Pointer::Indirect(a) => self
                .pointer(a)
                .filter(|v| *v != 0)
                .ok_or(ExceptionError::Malformed)?,
        };
        self.lsda_bytes(address)
            .and_then(|bytes| parse(self, frame, address, bytes))
            .map(Some)
            .ok_or(ExceptionError::Malformed)
    }

    fn lsda_bytes(&self, va: u64) -> Option<&[u8]> {
        let s = self.segment(va)?;
        if s.flags & (elf::PF_R | elf::PF_W) != elf::PF_R {
            return None;
        }
        let tail = self.tail(va)?;
        let limit = if self.exceptions.tables.is_empty() {
            tail.len()
        } else {
            let mut hits = self
                .exceptions
                .tables
                .iter()
                .filter(|&&(a, n, _)| va.wrapping_sub(a) < n);
            let &(a, n, offset) = hits.next()?;
            if hits.next().is_some()
                || offset.checked_add(va - a)? != s.offset.checked_add(va - s.start)?
            {
                return None;
            }
            usize::try_from(n - (va - a)).ok()?
        };
        tail.get(..limit.min(tail.len()).min(1024 * 1024))
    }
}

fn reader(bytes: &[u8]) -> DwarfReader<'_> {
    EndianSlice::new(bytes, gimli::LittleEndian)
}

fn scalar(r: &mut DwarfReader<'_>, enc: u8) -> Option<i128> {
    Some(match enc & 15 {
        0 | 4 => r.read_u64().ok()? as i128,
        1 => r.read_uleb128().ok()? as i128,
        2 => r.read_u16().ok()? as i128,
        3 => r.read_u32().ok()? as i128,
        9 => r.read_sleb128().ok()? as i128,
        10 => r.read_i16().ok()? as i128,
        11 => r.read_i32().ok()? as i128,
        12 => r.read_i64().ok()? as i128,
        _ => return None,
    })
}

/// Decode a nonzero pointer up to (but excluding) optional indirection.
fn relative(image: &Native<'_>, enc: u8, raw: i128, pc: u64, function: Option<u64>) -> Option<u64> {
    let base = match enc & 0x70 {
        0 => 0,
        0x10 => pc,
        0x20 => image.exceptions.text?,
        0x30 => image.exceptions.got.or(image.exceptions.plt)?,
        0x40 => function?,
        _ => return None,
    };
    let addr = u64::try_from(i128::from(base) + raw).ok()?;
    (raw != 0 && addr != 0).then_some(addr)
}

fn parse(
    image: &Native<'_>,
    frame: &FunctionFrame,
    addr: u64,
    bytes: &[u8],
) -> Option<Vec<ExceptionSite>> {
    const OMIT: u8 = 0xff;
    let mut r = reader(bytes);
    let enc = r.read_u8().ok()?;
    let lp = if enc == OMIT {
        frame.start
    } else {
        let p = relative(
            image,
            enc,
            scalar(&mut r, enc)?,
            addr.checked_add(1)?,
            Some(frame.start),
        )?;
        if enc & 0x80 == 0 {
            p
        } else {
            image.pointer(p).filter(|&v| v != 0)?
        }
    };
    let typ = r.read_u8().ok()?;
    let type_base = if typ == OMIT {
        None
    } else {
        let off = r.read_uleb128().ok()?;
        let base = (bytes.len() - r.len()).checked_add(usize::try_from(off).ok()?)?;
        if base > bytes.len() {
            return None;
        }
        Some(base)
    };
    let format = r.read_u8().ok()?;
    if format == OMIT {
        return None;
    }
    let len = usize::try_from(r.read_uleb128().ok()?).ok()?;
    let mut sites = r.split(len).ok()?;
    let start = bytes.len() - r.len();
    let end = type_base.unwrap_or(bytes.len());
    let mut actions = Actions {
        image,
        bytes: bytes.get(start..end)?,
        addr: addr.checked_add(start as u64)?,
        encoding: typ,
        action_end: 0,
        type_start: end - start,
        remaining: 262144,
    };
    let mut ranges = Vec::new();
    let mut previous = frame.start;
    while !sites.is_empty() {
        if ranges.len() >= 65536 {
            return None;
        }
        // The application bits do not apply to the three scalar offsets.
        let mut read = || u64::try_from(scalar(&mut sites, format)?).ok();
        let start = frame.start.checked_add(read()?)?;
        let end = start.checked_add(read()?)?;
        let pad = read()?;
        let action_offset = sites.read_uleb128().ok()?;
        if start < previous || start >= end || end > frame.end || (start | end) & 3 != 0 {
            return None;
        }
        previous = end;
        let landing_pad = if pad == 0 {
            if action_offset != 0 {
                return None;
            }
            None
        } else {
            let target = lp.checked_add(pad)?;
            let cold = !(frame.start..frame.end).contains(&target);
            if target & 3 != 0
                || (cold && enc == OMIT)
                || !image.is_executable(target)
                || image.bytes_at(target, 4).is_none()
            {
                return None;
            }
            Some(target)
        };
        ranges.push(ExceptionSite {
            start,
            end,
            landing_pad,
            action_offset,
            actions: actions.chain(action_offset)?,
        });
    }
    Some(ranges)
}

struct Actions<'a, 'b> {
    image: &'a Native<'b>,
    bytes: &'a [u8],
    addr: u64,
    encoding: u8,
    // Both tables grow towards each other. Enforce a single split across
    // every chain, independent of which call site touches a type first.
    action_end: usize,
    type_start: usize,
    remaining: usize,
}

impl Actions<'_, '_> {
    fn chain(&mut self, offset: u64) -> Option<Vec<ExceptionAction>> {
        let mut result = Vec::new();
        if offset == 0 {
            return Some(result);
        }
        let mut pos = usize::try_from(offset - 1).ok()?;
        // Bound work even with cyclic links or repeated long suffixes.
        for _ in 0..256 {
            self.remaining = self.remaining.checked_sub(1)?;
            let mut r = reader(self.bytes.get(pos..self.type_start)?);
            let filter = u64::try_from(r.read_sleb128().ok()?).ok()?;
            let link = self.type_start - r.len();
            let delta = r.read_sleb128().ok()?;
            self.action_end = self.action_end.max(self.type_start - r.len());
            result.push(if filter == 0 {
                ExceptionAction::Cleanup
            } else {
                ExceptionAction::Catch {
                    filter,
                    target: self.target(filter)?,
                }
            });
            if delta == 0 {
                return Some(result);
            }
            pos = link.checked_add_signed(isize::try_from(delta).ok()?)?;
        }
        None
    }

    fn target(&mut self, filter: u64) -> Option<CatchType> {
        let width = match self.encoding & 15 {
            0 | 4 | 12 => 8,
            2 | 10 => 2,
            3 | 11 => 4,
            _ => return None,
        };
        let index = usize::try_from(filter).ok()?.checked_mul(width)?;
        let at = self.bytes.len().checked_sub(index)?;
        if at < self.action_end {
            return None;
        }
        self.type_start = self.type_start.min(at);
        let raw = scalar(&mut reader(self.bytes.get(at..)?), self.encoding)?;
        if raw == 0 {
            return Some(CatchType::Any);
        }
        let slot = relative(
            self.image,
            self.encoding,
            raw,
            self.addr.checked_add(at as u64)?,
            None,
        )?;
        if self.encoding & 0x80 == 0 {
            return Some(CatchType::Address(slot));
        }
        // A relocation that will be populated by the loader must not
        // be mistaken for a null type-table entry.
        Some(match self.image.pointer(slot) {
            Some(a) if a != 0 => CatchType::Address(a),
            _ => CatchType::Indirect(slot),
        })
    }
}

#[cfg(test)]
mod tests;
