//! The exported corlib getter reads the first pointer in Il2CppDefaults.
//! These BSS slots contain runtime class pointers, never metadata tokens.
use crate::{
    helpers::{destination, page},
    native::Native,
};
use object::{Object, ObjectSymbol, SymbolKind};

pub(crate) struct Table {
    pub(super) base: u64,
    first_class: u64,
}

impl Table {
    pub(crate) fn find(elf: &[u8], native: &Native<'_>, version: u32) -> Option<Self> {
        let file = object::File::parse(elf).ok()?;
        let mut exports = file.dynamic_symbols().filter(|s| {
            s.kind() == SymbolKind::Text
                && !s.is_undefined()
                && s.is_global()
                && s.name().ok() == Some("il2cpp_get_corlib")
        });
        let start = exports.next()?.address();
        if start == 0 || exports.next().is_some() {
            return None;
        }
        let base = locate(
            start,
            |pc| {
                if !native.is_executable(pc) {
                    return None;
                }
                Some(u32::from_le_bytes(native.bytes_at(pc, 4)?.try_into().ok()?))
            },
            |slot| {
                native
                    .fixed_pointer(slot)
                    .then(|| native.pointer(slot))
                    .flatten()
            },
        )?;
        let table = Self::new(base, version)?;
        // Check the entire prefix we will consult, including the last byte.
        for off in 0..table.first_class.checked_sub(base)?.checked_add(29 * 8)? {
            if !native.bss_flag(base.checked_add(off)?) {
                return None;
            }
        }
        Some(table)
    }

    fn new(base: u64, version: u32) -> Option<Self> {
        let offset = match version {
            24 | 27 => 8,
            29 | 31 | 39 => 16, // corlib_gen follows corlib
            _ => return None,
        };
        base.is_multiple_of(8).then_some(Self {
            base,
            first_class: base.checked_add(offset)?,
        })
    }

    // Only the stable public classes in the checked 64-bit layout prefix.
    pub(super) fn class(&self, slot: u64) -> Option<&'static str> {
        let offset = slot.checked_sub(self.first_class)?;
        if !offset.is_multiple_of(8) {
            return None;
        }
        Some(match offset / 8 {
            0 => "Object",
            1 => "Byte",
            3 => "Boolean",
            4 => "SByte",
            5 => "Int16",
            6 => "UInt16",
            7 => "Int32",
            8 => "UInt32",
            9 => "IntPtr",
            10 => "UIntPtr",
            11 => "Int64",
            12 => "UInt64",
            13 => "Single",
            14 => "Double",
            15 => "Char",
            16 => "String",
            17 => "Enum",
            18 => "Array",
            19 => "Delegate",
            20 => "MulticastDelegate",
            23 => "RuntimeTypeHandle",
            24 => "RuntimeFieldHandle",
            25 => "RuntimeMethodHandle",
            26 => "Type",
            28 => "Exception",
            _ => return None,
        })
    }
}

// Follow a single address chain, with optional entry veneers, ADD and a
// relocated GOT indirection. Reject unrelated instructions and cycles.
fn locate(
    mut pc: u64,
    word: impl Fn(u64) -> Option<u32>,
    fixed: impl Fn(u64) -> Option<u64>,
) -> Option<u64> {
    let mut addr = None;
    let mut relocated = false;
    for _ in 0..12 {
        let w = word(pc)?;
        let rd = w & 31;
        if addr.is_none() {
            if let Some(next) = destination(pc, w, false) {
                pc = next;
                continue;
            }
            if w & 0x9f00_0000 == 0x9000_0000 && rd != 31 {
                addr = Some((rd, page(pc, w)?));
            } else if !matches!(w, 0xd503_201f | 0xd503_245f | 0xd503_249f | 0xd503_24df) {
                return None;
            }
        } else {
            let (rn, base) = addr?;
            if (w >> 5) & 31 != rn || rd == 31 {
                return None;
            }
            let imm = u64::from((w >> 10) & 0xfff);
            match w & 0xffc0_0000 {
                0x9100_0000 => addr = Some((rd, base.checked_add(imm)?)),
                0xf940_0000 => {
                    let slot = base.checked_add(imm * 8)?;
                    if !relocated && let Some(target) = fixed(slot) {
                        relocated = true;
                        addr = Some((rd, target));
                    } else {
                        return (rd == 0 && word(pc.checked_add(4)?)? == 0xd65f_03c0)
                            .then_some(slot);
                    }
                }
                _ => return None,
            }
        }
        pc = pc.checked_add(4)?;
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;
    fn getter(words: &[u32]) -> Option<u64> {
        locate(
            0x2000,
            |pc| words.get((pc.checked_sub(0x2000)? / 4) as usize).copied(),
            |va| (va == 0x2060).then_some(0x5000),
        )
    }
    #[test]
    fn corlib_getter_tracks_only_the_returned_pointer() {
        let body = [
            0x14000002, 0, 0x90000008, 0x91020108, 0xf9400100, 0xd65f03c0,
        ];
        assert_eq!(getter(&body), Some(0x2080));
        assert_eq!(
            getter(&[0x90000008, 0xf9403109, 0xf9400120, 0xd65f03c0]),
            Some(0x5000)
        );
        for (i, w) in [
            (0, 0x14000000),
            (0, 0x94000002),
            (3, 0x91020128),
            (4, 0xf9400101),
            (4, 0xb9400100),
            (5, 0xd503201f),
        ] {
            let mut bad = body;
            bad[i] = w;
            assert_eq!(getter(&bad), None);
        }
    }
    #[test]
    fn versioned_defaults_are_aligned_and_bounded() {
        for (version, off) in [(24, 32), (27, 32), (29, 40), (31, 40), (39, 40)] {
            let t = Table::new(0x2000, version).unwrap();
            assert_eq!(t.class(0x2000 + off), Some("Boolean"));
            assert_eq!(t.class(0x2000 + off + 184), Some("Type"));
            for o in [0, off - 8, off + 1, off + 192, off + 208] {
                assert_eq!(t.class(0x2000 + o), None);
            }
        }
        assert!(Table::new(0x2000, 38).is_none());
        assert!(Table::new(0x2004, 39).is_none());
    }
}
