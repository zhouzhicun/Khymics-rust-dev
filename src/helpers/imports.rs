//! Verify the AArch64 PLT load and branch against a dynamic JUMP_SLOT.
//! Do not assume that PLT entries occur in relocation table order.
use super::{Helper, bind};
use object::{
    Object, ObjectSection, ObjectSegment, ObjectSymbol, ObjectSymbolTable, SegmentFlags,
    SymbolIndex, elf,
};
use std::collections::HashMap;

pub(super) fn prototype(symbol: &str) -> Option<Helper> {
    // Integer ABI entries. libm declarations are restricted to undefined imports.
    let (name, args, returns) = match symbol {
        "__cxa_begin_catch" => ("__cxa_begin_catch", 1, true),
        "__cxa_end_catch" => ("__cxa_end_catch", 0, false),
        "__cxa_rethrow" => ("__cxa_rethrow", 0, false),
        "__cxa_allocate_exception" => ("__cxa_allocate_exception", 1, true),
        "__cxa_free_exception" => ("__cxa_free_exception", 1, false),
        "__cxa_throw" => ("__cxa_throw", 3, false),
        "__cxa_guard_acquire" => ("__cxa_guard_acquire", 1, true),
        "__cxa_guard_release" => ("__cxa_guard_release", 1, false),
        "__cxa_guard_abort" => ("__cxa_guard_abort", 1, false),
        "__stack_chk_fail" => ("__stack_chk_fail", 0, false),
        "_ZSt9terminatev" => ("std_terminate", 0, false),
        "_Unwind_Resume" => ("_Unwind_Resume", 1, false),
        "abort" => ("abort", 0, false),
        "memcpy" => ("memcpy", 3, true),
        "memmove" => ("memmove", 3, true),
        "memset" => ("memset", 3, true),
        "memcmp" => ("memcmp", 3, true),
        "malloc" => ("malloc", 1, true),
        "calloc" => ("calloc", 2, true),
        "realloc" => ("realloc", 2, true),
        "free" => ("free", 1, false),
        "strlen" => ("strlen", 1, true),
        "strcmp" => ("strcmp", 2, true),
        _ => return None,
    };
    Some(Helper::new(name, args, returns))
}

fn slot(pc: u64, words: &[[u8; 4]]) -> Option<u64> {
    let read = |i| words.get(i).copied().map(u32::from_le_bytes);
    let page = read(0)?;
    let load = read(1)?;
    let add = read(2)?;
    if page & 0x9f00_001f != 0x9000_0010
        || load & 0xffc0_03ff != 0xf940_0211
        || add & 0xffc0_03ff != 0x9100_0210
    {
        return None;
    }
    let offset = (load >> 10 & 0xfff) * 8;
    if offset != add >> 10 & 0xfff {
        return None;
    }
    // br x17, with optional autia1716.
    match read(3)? {
        0xd61f0220 => {}
        0xd503219f if read(4) == Some(0xd61f0220) => {}
        _ => return None,
    }
    super::page(pc, page)?.checked_add(u64::from(offset))
}

// DT_JMPREL isolates the small set of PLT relocations, even if the
// linker omitted .rela.plt or combined several relocation sections.
fn jump_slots<'a>(file: &object::File<'_>, n: &super::Native<'a>) -> Option<&'a [[u8; 24]]> {
    let mut base = None;
    let mut len = None;
    let mut format = None;
    let data = file.section_by_name(".dynamic")?.data().ok()?;
    for field in data.as_chunks::<16>().0 {
        let tag = u64::from_le_bytes(field[..8].try_into().ok()?);
        let value = u64::from_le_bytes(field[8..].try_into().ok()?);
        match u32::try_from(tag).ok() {
            Some(elf::DT_NULL) => break,
            Some(elf::DT_JMPREL) => base = Some(value),
            Some(elf::DT_PLTRELSZ) => len = usize::try_from(value).ok(),
            Some(elf::DT_PLTREL) => format = Some(value),
            _ => {}
        }
    }
    let len = len?;
    if format != Some(u64::from(elf::DT_RELA)) || !len.is_multiple_of(24) {
        return None;
    }
    Some(n.bytes_at(base?, len)?.as_chunks::<24>().0)
}

pub(super) fn collect(
    file: &object::File<'_>,
    n: &super::Native<'_>,
    bindings: &mut HashMap<u64, Option<Helper>>,
) {
    let (Some(table), Some(relocations)) = (file.dynamic_symbol_table(), jump_slots(file, n))
    else {
        return;
    };
    // Use the dynamic symbol's own version index. Identical names in
    // different DSOs do not establish the same calling convention.
    let versions = match file {
        object::File::Elf64(f) => f
            .elf_section_table()
            .versions(f.endian(), f.data())
            .ok()
            .flatten()
            .map(|v| (f.endian(), v)),
        _ => None,
    };
    let mut slots = HashMap::new();
    for row in relocations {
        let address = u64::from_le_bytes(row[..8].try_into().unwrap());
        let info = u64::from_le_bytes(row[8..16].try_into().unwrap());
        if info as u32 != elf::R_AARCH64_JUMP_SLOT {
            continue;
        }
        let Ok(symbol) = table.symbol_by_index(SymbolIndex((info >> 32) as usize)) else {
            continue;
        };
        // Preemptible definitions can have PLT slots in their own ELF.
        let helper = symbol.name().ok().and_then(|name| {
            if symbol.is_undefined() {
                prototype(name).or_else(|| {
                    let (endian, versions) = versions.as_ref()?;
                    let i = versions.version_index(*endian, symbol.index());
                    let provider = versions.version(i).ok()??.file()?;
                    let object::SymbolFlags::Elf { st_info, .. } = symbol.flags() else {
                        return None;
                    };
                    super::libm::declaration(name, provider, st_info)
                })
            } else {
                // A local, preemptible runtime API may have a PLT slot too.
                let helper = match name {
                    "il2cpp_class_from_type"
                    | "il2cpp_class_from_il2cpp_type"
                    | "il2cpp_raise_exception" => super::api(name)?,
                    _ => prototype(name)?,
                };
                super::local_contract(n, symbol.address(), symbol.size(), helper)
            }
        });
        bind(&mut slots, address, helper);
    }
    let mut scan = |base: u64, bytes: &[u8]| {
        let words = bytes.as_chunks::<4>().0;
        for (i, &word) in words.iter().enumerate() {
            if u32::from_le_bytes(word) & 0x9f00_001f != 0x9000_0010 {
                continue;
            }
            let Some(pc) = base.checked_add((i as u64) * 4) else {
                break;
            };
            if let Some(address) = slot(pc, &words[i..])
                && let Some(&Some(helper)) = slots.get(&address)
                && n.is_executable(pc)
            {
                let start = if i > 0 && u32::from_le_bytes(words[i - 1]) == 0xd503245f {
                    pc - 4
                } else {
                    pc
                };
                bind(bindings, start, Some(helper));
            }
        }
    };
    let mut named = false;
    for name in [".plt", ".plt.sec"] {
        if let Some(section) = file.section_by_name(name)
            && let Ok(bytes) = section.data()
        {
            named = true;
            scan(section.address(), bytes);
        }
    }
    if !named {
        for segment in file.segments() {
            if matches!(segment.flags(),SegmentFlags::Elf{p_flags} if p_flags&elf::PF_X!=0)
                && let Ok(bytes) = segment.data()
            {
                scan(segment.address(), bytes);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn validated_slot_requires_all_parts_of_the_stub() {
        let mut stub = [0x90000010, 0xf9400a11, 0x91004210, 0xd61f0220].map(u32::to_le_bytes);
        assert_eq!(slot(0x1454, &stub), Some(0x1010));
        assert!(slot(0x1454, &stub[..3]).is_none());
        stub[2] = 0x91002210u32.to_le_bytes();
        assert!(slot(0x1454, &stub).is_none());
        stub[2] = 0x91004210u32.to_le_bytes();
        stub[3] = 0xd61f0200u32.to_le_bytes();
        assert!(slot(0x1454, &stub).is_none());
        assert!(prototype("sinf").is_none());
    }
}
