//! Runtime identities anchored at ELF dynamic function symbols. Look through
//! exact AArch64 thunks only; do not decode or walk managed call graphs.
use crate::native::Native;
use gimli::{BaseAddresses, EhFrameHdr, LittleEndian};
use object::{Object, ObjectSection, ObjectSymbol, SymbolKind};
use std::collections::HashMap;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct Helper {
    pub name: &'static str,
    pub args: u8,
    pub returns: bool,
}

const BARRIER: Helper = Helper {
    name: "il2cpp_codegen_write_barrier",
    args: 2,
    returns: false,
};

const DIRTY: Helper = Helper {
    name: "il2cpp_codegen_write_barrier_dirty",
    args: 1,
    returns: false,
};
const ARRAY32: Helper = Helper {
    name: "il2cpp_codegen_array_new_specific_u32",
    args: 2,
    returns: true,
};

fn api(name: &str) -> Option<Helper> {
    const APIS: &[(&str, u8, bool)] = &[
        ("il2cpp_object_new", 1, true),
        ("il2cpp_array_new", 2, true),
        ("il2cpp_array_new_specific", 2, true),
        ("il2cpp_array_new_full", 3, true),
        ("il2cpp_runtime_class_init", 1, false),
        ("il2cpp_runtime_object_init", 1, false),
        ("il2cpp_gc_wbarrier_set_field", 3, false),
        ("il2cpp_value_box", 2, true),
        ("il2cpp_object_unbox", 1, true),
        ("il2cpp_object_get_class", 1, true),
        ("il2cpp_class_get_type", 1, true),
        ("il2cpp_class_is_assignable_from", 2, true),
        ("il2cpp_type_get_object", 1, true),
        ("il2cpp_string_new", 1, true),
        ("il2cpp_string_new_len", 2, true),
        ("il2cpp_string_new_utf16", 2, true),
        ("il2cpp_resolve_icall", 1, true),
        ("il2cpp_runtime_invoke", 4, true),
        ("il2cpp_raise_exception", 1, false),
        ("il2cpp_get_exception_argument_null", 1, true),
        ("il2cpp_exception_from_name_msg", 4, true),
    ];
    // Runtime compatibility exports with the same C argument protocol.
    let name = match name {
        "mono_object_unbox_internal" | "mono_object_unbox" => "il2cpp_object_unbox",
        "il2cpp_string_new_wrapper" => "il2cpp_string_new",
        _ => name,
    };
    let &(name, args, returns) = APIS.iter().find(|e| e.0 == name)?;
    Some(Helper {
        name,
        args,
        returns,
    })
}

fn word(native: &Native<'_>, pc: u64) -> Option<u32> {
    Some(u32::from_le_bytes(native.bytes_at(pc, 4)?.try_into().ok()?))
}

fn branch(native: &Native<'_>, pc: u64, link: bool) -> Option<u64> {
    let w = word(native, pc)?;
    if w >> 26 != if link { 0b100101 } else { 0b000101 } {
        return None;
    }
    let delta = ((w << 6) as i32) >> 4;
    let va = pc.checked_add_signed(i64::from(delta))?;
    native.is_executable(va).then_some(va)
}

#[derive(PartialEq, Eq)]
enum Adapter {
    Identity,
    DropOwner,
    StoreField,
    Length32,
}

struct Wrapper {
    target: u64,
    end: u64,
    adapter: Adapter,
}

impl Wrapper {
    /// Downstream signature when walking from a named C export into the VM.
    fn callee(&self, api: Helper) -> Option<Helper> {
        match self.adapter {
            Adapter::Identity => Some(api),
            Adapter::DropOwner if api.name == "il2cpp_gc_wbarrier_set_field" => Some(BARRIER),
            Adapter::StoreField if api == BARRIER => Some(DIRTY),
            _ => None,
        }
    }

    /// Inverse direction: require a known VM entry and preserve ABI changes.
    fn caller(&self, vm: Helper) -> Option<Helper> {
        match self.adapter {
            Adapter::Identity => Some(vm),
            Adapter::Length32 if vm.name == "il2cpp_array_new_specific" => Some(ARRAY32),
            Adapter::StoreField if vm == DIRTY => Some(BARRIER),
            _ => None,
        }
    }
}

fn wrapper(native: &Native<'_>, start: u64) -> Option<Wrapper> {
    let mut pc = start;
    if matches!(word(native, pc)?, 0xd503245f | 0xd503249f | 0xd50324df) {
        pc = pc.checked_add(4)?; // BTI
    }
    let first = word(native, pc)?;
    let adapter = match first {
        // mov x0,x1; mov x1,x2
        0xaa0103e0 if word(native, pc.checked_add(4)?)? == 0xaa0203e1 => {
            pc = pc.checked_add(8)?;
            Adapter::DropOwner
        }
        0xf9000001 => {
            // str x1,[x0] before GC dirty marking
            pc = pc.checked_add(4)?;
            Adapter::StoreField
        }
        0x2a0103e1 => {
            // mov w1,w1 clears the high half
            pc = pc.checked_add(4)?;
            Adapter::Length32
        }
        0xd503233f | 0xf81f0ffe => {
            // [paciasp]; str lr,[sp,#-16]!; bl; ldr lr,[sp],#16; [autiasp]; ret
            let pac = first == 0xd503233f;
            if pac {
                pc = pc.checked_add(4)?;
            }
            if word(native, pc)? != 0xf81f0ffe {
                return None;
            }
            let target = branch(native, pc.checked_add(4)?, true)?;
            if word(native, pc.checked_add(8)?)? != 0xf84107fe {
                return None;
            }
            pc = pc.checked_add(12)?;
            if pac {
                if word(native, pc)? != 0xd50323bf {
                    return None;
                }
                pc = pc.checked_add(4)?;
            }
            if word(native, pc)? != 0xd65f03c0 {
                return None;
            }
            return Some(Wrapper {
                target,
                end: pc.checked_add(4)?,
                adapter: Adapter::Identity,
            });
        }
        _ if first >> 26 == 0b000101 => Adapter::Identity,
        _ => return None,
    };
    Some(Wrapper {
        target: branch(native, pc, false)?,
        end: pc.checked_add(4)?,
        adapter,
    })
}

// A linker may fold unrelated implementations to a single body. Include
// unclassified exports in the conflict check: e.g. many unrelated getters
// reduce to exactly the same "ldr x0,[x0]; ret".
fn bind(map: &mut HashMap<u64, Option<Helper>>, address: u64, h: Option<Helper>) {
    map.entry(address)
        .and_modify(|old| {
            if *old != h {
                *old = None
            }
        })
        .or_insert(h);
}

pub(crate) fn discover(elf: &[u8], native: &Native<'_>) -> HashMap<u64, Helper> {
    let Ok(file) = object::File::parse(elf) else {
        return HashMap::new();
    };
    let mut anchors = HashMap::new();
    for symbol in file.dynamic_symbols() {
        let start = symbol.address();
        if symbol.kind() != SymbolKind::Text
            || symbol.is_undefined()
            || start == 0
            || !native.is_executable(start)
        {
            continue;
        }
        let helper = symbol.name().ok().and_then(api);
        bind(&mut anchors, start, helper);
        if let Some(w) = wrapper(native, start)
            && w.end - start <= symbol.size()
            && start != w.target
        {
            bind(&mut anchors, w.target, helper.and_then(|h| w.callee(h)));
        }
    }
    // The public write barrier has two adapters: discard owner, then
    // perform the store. GC_dirty itself only receives the destination.
    let dirty: Vec<_> = anchors
        .iter()
        .filter(|(_, h)| **h == Some(BARRIER))
        .filter_map(|(&start, _)| {
            let w = wrapper(native, start)?;
            (w.callee(BARRIER) == Some(DIRTY) && native.function_end(start) == Some(w.end))
                .then_some(w.target)
        })
        .collect();
    for address in dirty {
        bind(&mut anchors, address, Some(DIRTY));
    }
    let mut known: HashMap<_, _> = anchors
        .iter()
        .filter_map(|(&k, &v)| Some((k, v?)))
        .collect();
    if known.is_empty() {
        return known;
    }
    let Some(header) = file.section_by_name(".eh_frame_hdr") else {
        return known;
    };
    let Ok(data) = header.data() else {
        return known;
    };
    let bases = BaseAddresses::default().set_eh_frame_hdr(header.address());
    let Ok(parsed) = EhFrameHdr::new(data, LittleEndian).parse(&bases, 8) else {
        return known;
    };
    let Some(table) = parsed.table() else {
        return known;
    };
    let mut entries = table.iter(&bases);
    while let Ok(Some((pointer, _))) = entries.next() {
        let Ok(start) = pointer.direct() else {
            continue;
        };
        if let Some(w) = wrapper(native, start)
            && let Some(&Some(vm)) = anchors.get(&w.target)
            && let Some(helper) = w.caller(vm)
            && !anchors.contains_key(&start)
            && native.function_end(start) == Some(w.end)
        {
            known.insert(start, helper);
        }
    }
    known
}

#[cfg(test)]
mod tests {
    use super::*;

    fn thunk(adapter: Adapter) -> Wrapper {
        Wrapper {
            target: 0,
            end: 0,
            adapter,
        }
    }

    #[test]
    fn folded_getters_cannot_restore_an_ambiguous_identity() {
        let mut bindings = HashMap::new();
        let getter = api("il2cpp_object_get_class");
        bind(&mut bindings, 4, getter);
        bind(&mut bindings, 4, None);
        bind(&mut bindings, 4, getter);
        assert_eq!(bindings[&4], None);
        bind(&mut bindings, 8, api("il2cpp_object_unbox"));
        bind(&mut bindings, 8, api("mono_object_unbox_internal"));
        assert_eq!(bindings[&8], api("il2cpp_object_unbox"));
    }

    #[test]
    fn barrier_signatures_do_not_duplicate_the_field_store() {
        let owner = api("il2cpp_gc_wbarrier_set_field").unwrap();
        let store = thunk(Adapter::DropOwner).callee(owner).unwrap();
        let dirty = thunk(Adapter::StoreField).callee(store).unwrap();
        assert_eq!((owner.args, store.args, dirty.args), (3, 2, 1));
        assert_eq!(thunk(Adapter::StoreField).caller(dirty), Some(store));
        assert_eq!(thunk(Adapter::StoreField).caller(store), None);
    }

    #[test]
    fn narrowing_is_specific_to_the_array_length_parameter() {
        let narrowed = thunk(Adapter::Length32);
        assert_eq!(
            narrowed.caller(api("il2cpp_array_new_specific").unwrap()),
            Some(ARRAY32)
        );
        assert_eq!(narrowed.caller(api("il2cpp_value_box").unwrap()), None);
    }
}
