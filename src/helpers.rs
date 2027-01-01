//! Runtime identities anchored at ELF dynamic function symbols. Look through
//! exact AArch64 thunks only; do not decode or walk managed call graphs.
mod cast;
mod classes;
mod exceptions;
mod imports;
mod interface;
pub(crate) mod libm;
pub(crate) mod memory;
mod metadata;
mod rectangular;
pub(crate) mod shared;
mod sites;
mod stub_async;
mod stub_ctor;
pub(crate) use stub_async::collect as async_delegates;
pub(crate) mod type_lookup;

pub(crate) use classes::guarded_initializers;
pub(crate) use exceptions::{exception_wrapper, unwind_resume};
pub(crate) use interface::interface_count_offset;

use crate::native::Native;
use gimli::{BaseAddresses, EhFrameHdr, LittleEndian};
use object::{Object, ObjectSection, ObjectSymbol, SymbolKind};
use std::collections::HashMap;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct Helper {
    pub name: &'static str,
    /// General-purpose arguments only. FP inputs use a separate bank.
    pub args: u8,
    pub math: Option<libm::Math>,
    pub returns: bool,
}

impl Helper {
    pub(crate) const fn new(name: &'static str, args: u8, returns: bool) -> Self {
        Self {
            name,
            math: None,
            args,
            returns,
        }
    }
    pub(crate) fn noreturn(self) -> bool {
        self.exception().is_some()
            || matches!(
                self.name,
                "__stack_chk_fail"
                    | "__cxa_throw"
                    | "__cxa_rethrow"
                    | "_Unwind_Resume"
                    | "std_terminate"
                    | "abort"
                    | "il2cpp_raise_exception"
                    | "il2cpp_codegen_raise_exception"
                    | "il2cpp_codegen_rethrow"
                    | "il2cpp_codegen_raise_exception_reset_trace"
                    | "il2cpp_codegen_throw_null_reference_exception_message"
                    | "il2cpp_codegen_raise_invalid_cast_exception"
                    | "cxa_terminate_caught"
            )
    }

    pub(crate) fn exception(self) -> Option<&'static str> {
        Some(match self.name {
            "il2cpp_codegen_throw_null_reference_exception" => "NullReferenceException",
            "il2cpp_codegen_throw_index_out_of_range_exception" => "IndexOutOfRangeException",
            "il2cpp_codegen_throw_array_type_mismatch_exception" => "ArrayTypeMismatchException",
            _ => return None,
        })
    }
}

const BARRIER: Helper = Helper::new("il2cpp_codegen_write_barrier", 2, false);

const DIRTY: Helper = Helper::new("il2cpp_codegen_write_barrier_dirty", 1, false);
pub(crate) const RECTANGULAR: Helper = Helper::new("il2cpp_codegen_array_new_rectangular", 2, true);
const ARRAY32: Helper = Helper::new("il2cpp_codegen_array_new_specific_u32", 2, true);

fn api(name: &str) -> Option<Helper> {
    const APIS: &[(&str, u8, bool)] = &[
        ("il2cpp_object_new", 1, true),
        ("il2cpp_get_corlib", 0, true),
        ("il2cpp_class_is_inited", 1, true),
        ("il2cpp_array_new", 2, true),
        ("il2cpp_array_new_specific", 2, true),
        ("il2cpp_array_new_full", 3, true),
        ("il2cpp_runtime_class_init", 1, false),
        ("il2cpp_runtime_object_init", 1, false),
        ("il2cpp_gc_wbarrier_set_field", 3, false),
        ("il2cpp_value_box", 2, true),
        ("il2cpp_object_unbox", 1, true),
        ("il2cpp_object_get_virtual_method", 2, true),
        ("il2cpp_object_get_class", 1, true),
        ("il2cpp_class_get_type", 1, true),
        ("il2cpp_class_from_type", 1, true),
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
        "il2cpp_class_from_il2cpp_type" => "il2cpp_class_from_type",
        "il2cpp_string_new_wrapper" => "il2cpp_string_new",
        _ => name,
    };
    let &(name, args, returns) = APIS.iter().find(|e| e.0 == name)?;
    Some(Helper::new(name, args, returns))
}

pub(crate) fn page(pc: u64, word: u32) -> Option<u64> {
    let imm = ((word >> 5 & 0x7ffff) << 2) | (word >> 29 & 3);
    let delta = ((i64::from(imm) << 43) >> 43) << 12;
    (pc & !0xfff).checked_add_signed(delta)
}

fn word(native: &Native<'_>, pc: u64) -> Option<u32> {
    Some(u32::from_le_bytes(native.bytes_at(pc, 4)?.try_into().ok()?))
}

pub(crate) fn destination(pc: u64, w: u32, link: bool) -> Option<u64> {
    if w >> 26 != if link { 0b100101 } else { 0b000101 } {
        return None;
    }
    let delta = ((w << 6) as i32) >> 4;
    pc.checked_add_signed(i64::from(delta))
}

fn branch(native: &Native<'_>, pc: u64, link: bool) -> Option<u64> {
    let va = destination(pc, word(native, pc)?, link)?;
    native.is_executable(va).then_some(va)
}

#[derive(PartialEq, Eq)]
enum Adapter {
    Identity,
    BalancedCall,
    DropOwner,
    StoreField,
    Length32,
    ZeroBounds,
    ThrowOnError,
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
            Adapter::BalancedCall if !api.noreturn() => Some(api),
            Adapter::ThrowOnError if api.name == "il2cpp_class_from_type" => {
                Some(Helper::new("il2cpp_vm_class_from_type", 2, true))
            }
            Adapter::DropOwner if api.name == "il2cpp_gc_wbarrier_set_field" => Some(BARRIER),
            Adapter::StoreField if api == BARRIER => Some(DIRTY),
            _ => None,
        }
    }

    /// Inverse direction: require a known VM entry and preserve ABI changes.
    fn caller(&self, vm: Helper) -> Option<Helper> {
        match self.adapter {
            Adapter::Identity => Some(vm),
            Adapter::BalancedCall if !vm.noreturn() => Some(vm),
            Adapter::ThrowOnError if vm.name == "il2cpp_vm_class_from_type" => {
                Some(Helper::new("il2cpp_class_from_type", 1, true))
            }
            Adapter::ZeroBounds if vm.name == "il2cpp_array_new_full" => Some(RECTANGULAR),
            Adapter::Length32 if vm.name == "il2cpp_array_new_specific" => Some(ARRAY32),
            Adapter::StoreField if vm == DIRTY => Some(BARRIER),
            _ => None,
        }
    }
}

fn wrapper(native: &Native<'_>, start: u64) -> Option<Wrapper> {
    wrapper_at(native, sites::Entry::read(native, start)?)
}

fn wrapper_at(native: &Native<'_>, entry: sites::Entry<'_>) -> Option<Wrapper> {
    let mut pc = entry.pc;
    let first = entry.first;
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
        0x52800021 => {
            // Class::FromIl2CppType(type, throwOnError: true).
            pc = pc.checked_add(4)?;
            Adapter::ThrowOnError
        }
        0xaa1f03e2 => {
            // GenArrayNew uses NewFull(klass, lengths, nullptr).
            pc = pc.checked_add(4)?;
            Adapter::ZeroBounds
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
                adapter: Adapter::BalancedCall,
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

/// Local definitions can shadow an imported contract with a return stub.
/// This is a veto on named anchors, never a way to infer noreturn by itself.
fn consistent_exit(words: &[[u8; 4]]) -> bool {
    let Some(&last) = words.last() else {
        return false;
    };
    if words
        .iter()
        .copied()
        .map(u32::from_le_bytes)
        .any(|w| w & 0xffff_fc1f == 0xd65f_0000 || matches!(w, 0xd65f0bff | 0xd65f0fff))
    {
        return false;
    }
    let last = u32::from_le_bytes(last);
    matches!(last >> 26, 5 | 0x25) || last & 0xffe0001f == 0xd4200000
}

fn exit_body_matches(n: &Native<'_>, start: u64, len: u64) -> bool {
    if len == 0 || !len.is_multiple_of(4) || len > 4096 {
        return false;
    }
    n.bytes_at(start, len as usize)
        .is_some_and(|data| consistent_exit(data.as_chunks::<4>().0))
}

fn local_contract(n: &Native<'_>, start: u64, size: u64, helper: Helper) -> Option<Helper> {
    (!helper.noreturn() || exit_body_matches(n, start, size)).then_some(helper)
}

fn plausible_vm_exit(n: &Native<'_>, a: u64) -> bool {
    n.function_end(a)
        .and_then(|end| end.checked_sub(a))
        .is_some_and(|len| exit_body_matches(n, a, len))
}

/// Use the same displacement as the validated guarded adapter. The
/// cctor field is not at the same offset in all builds of one version.
pub(crate) fn class_init_offset(native: &Native<'_>, known: &HashMap<u64, Helper>) -> Option<i64> {
    let mut found = None;
    for (&pc, h) in known {
        if h.name != "il2cpp_codegen_runtime_class_init_guarded" {
            continue;
        }
        let load = word(native, sites::head(native, pc)?)?;
        if load & 0xffc003ff != 0xb9400008 {
            return None;
        }
        let offset = i64::from((load >> 10) & 4095) * 4;
        if found.is_some_and(|old| old != offset) {
            return None;
        }
        found = Some(offset);
    }
    found
}

pub(crate) fn discover(elf: &[u8], native: &Native<'_>) -> HashMap<u64, Helper> {
    let Ok(file) = object::File::parse(elf) else {
        return HashMap::new();
    };
    let mut anchors = HashMap::new();
    imports::collect(&file, native, &mut anchors);
    for symbol in file.dynamic_symbols() {
        let start = symbol.address();
        if symbol.kind() != SymbolKind::Text
            || symbol.is_undefined()
            || start == 0
            || !native.is_executable(start)
        {
            continue;
        }
        let helper = symbol
            .name()
            .ok()
            .and_then(|s| api(s).or_else(|| imports::prototype(s)))
            .and_then(|h| local_contract(native, start, symbol.size(), h));
        bind(&mut anchors, start, helper);
        if let Some(w) = wrapper(native, start)
            && w.end - start <= symbol.size()
            && start != w.target
        {
            bind(
                &mut anchors,
                w.target,
                helper
                    .and_then(|h| w.callee(h))
                    .filter(|h| !h.noreturn() || plausible_vm_exit(native, w.target)),
            );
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
    let mut wrappers = Vec::new();
    let mut sites = sites::Sites::default();
    while let Ok(Some((pointer, _))) = entries.next() {
        let Ok(start) = pointer.direct() else {
            continue;
        };
        let Some(entry) = sites::Entry::read(native, start) else {
            continue;
        };
        sites.consider(native, start, entry);
        if let Some(w) = wrapper_at(native, entry)
            && !anchors.contains_key(&start)
        {
            wrappers.push((start, w));
        }
    }
    exceptions::collect(native, &sites, &mut known);
    cast::collect(native, &sites, &mut known);
    metadata::collect(native, &sites, &mut known);
    let inits = interface::collect(native, &sites, &mut known);
    known.retain(|a, _| !matches!(anchors.get(a), Some(None)));
    // A class-init guard can branch to a runtime_class_init thunk.
    propagate(native, &mut wrappers, &mut known);
    classes::collect(native, &sites, &mut known, inits);
    known.retain(|a, _| !matches!(anchors.get(a), Some(None)));
    // Only proven targets can supply an identity. An unanchored cycle
    // remains unresolved even if all of its edges are transparent.
    for _ in 0..3 {
        if !propagate(native, &mut wrappers, &mut known) {
            break;
        }
    }
    // Bounds failures, type checks and dirty marking often go through
    // distinct veneers. Only inspect compound helpers after their leaves.
    memory::collect(native, &sites, &mut known);
    shared::collect(native, &sites, &mut known);
    stub_ctor::collect(native, &file, &sites, &mut known);
    known.retain(|a, _| !matches!(anchors.get(a), Some(None)));
    propagate(native, &mut wrappers, &mut known);
    known
}

fn propagate(n: &Native<'_>, wrappers: &mut Vec<(u64, Wrapper)>, known: &mut sites::Known) -> bool {
    let mut found = Vec::new();
    wrappers.retain(|(start, w)| {
        let Some(helper) = known.get(&w.target).and_then(|&vm| w.caller(vm)) else {
            return true;
        };
        if n.function_end(*start) == Some(w.end)
            && (w.adapter != Adapter::ZeroBounds || rectangular::body(n, w.target))
        {
            found.push((*start, helper));
        }
        false
    });
    let changed = !found.is_empty();
    known.extend(found);
    changed
}

// The dynamic API supplies layout evidence independently of managed call
// binding. A duplicated or absent symbol cannot establish a field offset.
pub(crate) fn layout_getters(elf: &[u8], n: &Native<'_>) -> (Option<u64>, Option<i64>) {
    let Ok(file) = object::File::parse(elf) else {
        return (None, None);
    };
    let mut corlib = None;
    let mut element = None;
    for s in file.dynamic_symbols() {
        if s.kind() != SymbolKind::Text || s.is_undefined() || !s.is_global() {
            continue;
        }
        let slot = match s.name().ok() {
            Some("il2cpp_get_corlib") => &mut corlib,
            Some("il2cpp_class_get_element_class") => &mut element,
            _ => continue,
        };
        *slot = Some(if slot.is_some() { 0 } else { s.address() });
    }
    let offset = element
        .filter(|&pc| pc != 0)
        .and_then(|pc| element_offset(pc, |p| n.is_executable(p).then(|| word(n, p)).flatten()));
    (corlib.filter(|&pc| pc != 0), offset)
}

fn element_offset(mut pc: u64, read: impl Fn(u64) -> Option<u32>) -> Option<i64> {
    for _ in 0..6 {
        let w = read(pc)?;
        if let Some(next) = destination(pc, w, false) {
            pc = next;
            continue;
        }
        if matches!(w, 0xd503201f | 0xd503245f | 0xd503249f | 0xd50324df) {
            pc = pc.checked_add(4)?;
            continue;
        }
        // LDR X0, [X0, #offset]; RET
        let offset = i64::from((w >> 10) & 0xfff) * 8;
        return (w & 0xffc0_03ff == 0xf940_0000
            && offset != 0
            && read(pc.checked_add(4)?)? == 0xd65f_03c0)
            .then_some(offset);
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn array_element_offset_requires_an_exact_pointer_getter() {
        let getter = |words: &[u32]| element_offset(0, |pc| words.get((pc / 4) as usize).copied());
        let load = 0xf9402000;
        let ret = 0xd65f03c0;
        assert_eq!(getter(&[0x14000002, 0, 0xd503245f, load, ret]), Some(64));
        assert_eq!(getter(&[0xf9401000, ret]), Some(32));
        for op in [0xb9402000, 0xf9402001, 0xf9402020, 0xf9400000, 0x14000000] {
            assert_eq!(getter(&[op, ret]), None);
        }
        assert_eq!(getter(&[load]), None);
        assert_eq!(getter(&[load, 0xd503201f, ret]), None);
    }

    fn thunk(adapter: Adapter) -> Wrapper {
        Wrapper {
            target: 0,
            end: 0,
            adapter,
        }
    }

    #[test]
    fn local_return_stubs_override_the_noreturn_symbol_contract() {
        for ret in [0xd65f03c0, 0xd65f0000, 0xd65f0bff, 0xd65f0fff] {
            assert!(!consistent_exit(&[ret].map(u32::to_le_bytes)));
            assert!(!consistent_exit(&[0x94000004, ret].map(u32::to_le_bytes)));
            assert!(!consistent_exit(&[ret, 0x94000004].map(u32::to_le_bytes)));
        }
        assert!(consistent_exit(
            &[0xf81f0ffe, 0x94000004].map(u32::to_le_bytes)
        ));
        assert!(!consistent_exit(&[]));
    }

    #[test]
    fn noreturn_does_not_cross_a_balanced_call_wrapper() {
        let raise = api("il2cpp_raise_exception").unwrap();
        assert!(raise.noreturn());
        assert!(thunk(Adapter::BalancedCall).callee(raise).is_none());
        assert!(thunk(Adapter::BalancedCall).caller(raise).is_none());
        assert_eq!(thunk(Adapter::Identity).callee(raise), Some(raise));
        assert!(!api("il2cpp_runtime_class_init").unwrap().noreturn());
    }

    #[test]
    fn a_tail_jump_cannot_replace_an_intermediate_call() {
        assert_eq!(destination(0x110, 0x97fffffc, true), Some(0x100));
        assert_eq!(destination(0x110, 0x17fffffc, false), Some(0x100));
        assert_eq!(destination(0x110, 0x17fffffc, true), None);
        assert_eq!(destination(0x110, 0x97fffffc, false), None);
        assert_eq!(destination(4, 0x97fffffc, true), None);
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
    fn class_from_type_adapters_preserve_the_throw_argument() {
        let public = api("il2cpp_class_from_type").unwrap();
        assert_eq!(api("il2cpp_class_from_il2cpp_type"), Some(public));
        let adapter = thunk(Adapter::ThrowOnError);
        let vm = adapter.callee(public).unwrap();
        assert_eq!((public.args, vm.args), (1, 2));
        assert_eq!(adapter.caller(vm), Some(public));
        assert_eq!(adapter.caller(public), None);
        assert_eq!(adapter.callee(api("il2cpp_object_new").unwrap()), None);
        for (mov, ok) in [
            (0x52800021u32, true),
            (0x52800001, false),
            (0x52800022, false),
        ] {
            let mut bytes = crate::native::tests::example();
            bytes[0x100..0x104].copy_from_slice(&mov.to_le_bytes());
            bytes[0x104..0x108].copy_from_slice(&0x14000004u32.to_le_bytes());
            let n = Native::read_image(&bytes).unwrap();
            assert_eq!(
                wrapper(&n, 0x4100).is_some_and(|w| w.adapter == Adapter::ThrowOnError
                    && w.end == 0x4108
                    && w.target == 0x4114),
                ok
            );
        }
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

    #[test]
    fn landing_pads_preserve_the_site_and_require_a_balanced_signed_call() {
        for bti in [0xd503245f, 0xd503249f, 0xd50324df] {
            let mut bytes = crate::native::tests::example();
            let code = [
                bti,
                0xd503233f,
                sites::PUSH_LR,
                0x94000005,
                sites::POP_LR,
                0xd50323bf,
                sites::RET,
            ];
            for (i, op) in code.into_iter().enumerate() {
                bytes[0x100 + i * 4..0x104 + i * 4].copy_from_slice(&op.to_le_bytes());
            }
            let n = Native::read_image(&bytes).unwrap();
            let mut candidates = sites::Sites::default();
            candidates.consider(&n, 0x4100, sites::Entry::read(&n, 0x4100).unwrap());
            assert_eq!(candidates.calls, [0x4100]);
            let w = wrapper(&n, 0x4100).unwrap();
            assert_eq!((w.target, w.end), (0x4120, 0x411c));
            assert!(w.adapter == Adapter::BalancedCall);
            bytes[0x114..0x118].copy_from_slice(&sites::RET.to_le_bytes());
            let n = Native::read_image(&bytes).unwrap();
            assert!(wrapper(&n, 0x4100).is_none());
        }
    }

    #[test]
    fn short_tail_jump_at_segment_end_is_not_a_three_word_site() {
        let mut bytes = crate::native::tests::example();
        bytes[0x1f8..0x1fc].copy_from_slice(&0xd503245fu32.to_le_bytes());
        bytes[0x1fc..0x200].copy_from_slice(&0x17ffffffu32.to_le_bytes());
        let n = Native::read_image(&bytes).unwrap();
        let mut candidates = sites::Sites::default();
        candidates.consider(&n, 0x41f8, sites::Entry::read(&n, 0x41f8).unwrap());
        assert!(candidates.calls.is_empty());
        assert_eq!(wrapper(&n, 0x41f8).unwrap().target, 0x41f8);
        assert_eq!(wrapper(&n, 0x41fc).unwrap().end, 0x4200);
        assert!(wrapper(&n, 0x4200).is_none());

        // The matching prefix alone must not borrow its third word
        // from an adjacent, unrelated range in the file.
        bytes[0x1f8..0x1fc].copy_from_slice(&sites::PUSH_LR.to_le_bytes());
        bytes[0x1fc..0x200].copy_from_slice(&0x97ffffffu32.to_le_bytes());
        let n = Native::read_image(&bytes).unwrap();
        candidates.consider(&n, 0x41f8, sites::Entry::read(&n, 0x41f8).unwrap());
        assert!(candidates.calls.is_empty());
    }
}
