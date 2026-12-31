//! Registration discovery from linked count/pointer pairs. This avoids
//! dependence on exported symbols, section names, and fixed image bases.
use super::{Native, TypeInfo};
use anyhow::{Result, ensure};
use object::elf;
use std::collections::{HashMap, HashSet};

mod context;
mod generic;

pub(super) struct Module {
    address: u64,
    methods: Table,
}

#[derive(Clone, Copy)]
pub(super) struct Table {
    base: u64,
    count: u32,
}

impl Table {
    fn slot(self, index: u32) -> Option<u64> {
        self.row(index, 8)
    }
    fn row(self, index: u32, stride: u64) -> Option<u64> {
        if index >= self.count {
            return None;
        }
        self.base.checked_add(u64::from(index).checked_mul(stride)?)
    }
}

pub(super) struct Metadata {
    address: u64,
    types: Table,
    offsets: Table,
    sizes: Table,
    by_ref_bit: u8,
}

/// Only actual value representations carry the new valuetype bit. A run
/// of by-reference entries can precede all ordinary structs. Ignore both
/// possible byref positions until the layout itself is established.
fn infer_byref(entries: impl Iterator<Item = Option<u32>>) -> Option<u8> {
    let (mut values, mut flagged) = (0, 0);
    for bits in entries {
        let bits = bits?;
        if (bits >> 16) as u8 != 0x11 || bits & (3 << 29) != 0 {
            continue;
        }
        values += 1;
        flagged += bits >> 31;
        if values == 256 {
            break;
        }
    }
    Some(if flagged * 2 < values { 30 } else { 29 })
}

impl<'a> Native<'a> {
    pub fn registration(&self) -> (Option<u64>, Option<u64>) {
        (self.code, self.metadata.as_ref().map(|m| m.address))
    }

    pub fn module_count(&self) -> usize {
        self.modules.len()
    }

    /// Each codegen module owns an independent 1-based MethodDef row space.
    pub fn method_address(&self, image: &str, token: u32) -> Option<u64> {
        self.method_lookup(image)(token)
    }

    // Resolve the immutable per-image table once when binding a full
    // metadata image, retaining all per-token validity checks.
    pub(crate) fn method_lookup(&self, image: &str) -> impl Fn(u32) -> Option<u64> + '_ {
        let table = self.modules.get(image).map(|m| m.methods);
        move |token| {
            if token >> 24 != 0x06 {
                return None;
            }
            let row = (token & 0x00ff_ffff).checked_sub(1)?;
            let slot = table?.slot(row)?;
            let address = self.pointer(slot)?;
            (address != 0 && address % 4 == 0 && self.is_executable(address)).then_some(address)
        }
    }

    pub fn type_count(&self) -> u32 {
        self.metadata.as_ref().map_or(0, |m| m.types.count)
    }

    pub fn definition_count(&self) -> u32 {
        self.metadata.as_ref().map_or(0, |m| m.offsets.count)
    }

    // Il2CppTypeDefinitionSizes starts with the boxed instance size
    // and the unmanaged value size. Require both to describe the same
    // payload before using a static RVA field as raw array data.
    pub(crate) fn rva_size(&self, definition: u32) -> Option<u32> {
        let address = self.pointer(self.metadata.as_ref()?.sizes.slot(definition)?)?;
        if address == 0 {
            return None;
        }
        let size = self.word(address.checked_add(4)?)?;
        (size != 0 && self.word(address)? == size.checked_add(16)?).then_some(size)
    }

    pub(crate) fn type_address(&self, index: u32) -> Option<u64> {
        self.pointer(self.metadata.as_ref()?.types.slot(index)?)
            .filter(|&p| p != 0)
    }
    pub fn type_info(&self, index: u32) -> Option<TypeInfo> {
        self.type_at(self.type_address(index)?)
    }

    pub fn type_at(&self, address: u64) -> Option<TypeInfo> {
        if address == 0 {
            return None;
        }
        let metadata = self.metadata.as_ref()?;
        let data = self.pointer(address)?;
        let bits = self.word(address.checked_add(8)?)?;
        let kind = (bits >> 16) as u8;
        let definition = match kind {
            0x11 | 0x12 => Some(data as u32),
            0x15 if data != 0 => {
                // Newer Il2CppGenericClass starts with an Il2CppType pointer.
                // Older runtimes store a direct definition index instead.
                let first = self.pointer(data)?;
                if first < u64::from(metadata.offsets.count) {
                    Some(first as u32)
                } else {
                    let base_kind = (self.word(first.checked_add(8)?)? >> 16) as u8;
                    matches!(base_kind, 0x11 | 0x12).then_some(self.word(first)?)
                }
            }
            _ => None,
        }
        .filter(|&index| index < metadata.offsets.count);
        Some(TypeInfo {
            kind,
            attributes: bits as u16,
            by_ref: bits & (1 << metadata.by_ref_bit) != 0,
            definition,
            data,
        })
    }

    /// Ordinal is relative to the declaring type's first field. Negative
    /// offsets preserve the thread-static flag for the metadata consumer.
    pub fn field_offset(&self, definition: u32, field_ordinal: u32) -> Option<i32> {
        let slot = self.metadata.as_ref()?.offsets.slot(definition)?;
        let base = self.pointer(slot)?;
        if base == 0 {
            return None;
        }
        self.word(base.checked_add(u64::from(field_ordinal) * 4)?)
            .map(|v| v as i32)
    }

    /// A registration pointer must cover the whole table, not just its first entry.
    fn table(&self, address: u64, stride: usize) -> Option<Table> {
        let count = u32::try_from(self.raw(address)?).ok()?;
        // RELA often leaves zeros in pointer slots. A relocated value
        // cannot itself be the count on an empty table.
        if count == 0 && self.pointer(address)? != 0 {
            return None;
        }
        let base = self.pointer(address.checked_add(8)?)?;
        if count != 0 {
            if base == 0 {
                return None;
            }
            self.bytes_at(base, (count as usize).checked_mul(stride)?)?;
        }
        Some(Table { base, count })
    }

    fn module(&self, addr: u64) -> Option<(&'a str, Module)> {
        if addr == 0 {
            return None;
        }
        let name = self.tail(self.pointer(addr)?)?;
        let len = name.iter().take(1024).position(|&x| x == 0)?;
        let name = std::str::from_utf8(&name[..len]).ok()?;
        if !name.ends_with(".dll") && name != "__Generated" {
            return None;
        }
        // An all-null method array (interfaces, abstract methods) may be
        // emitted into BSS. Validate its in-memory range without reading it.
        let methods = Table {
            count: u32::try_from(self.raw(addr.checked_add(8)?)?).ok()?,
            base: self.pointer(addr.checked_add(16)?)?,
        };
        if methods.count > 0xffffff {
            return None;
        }
        if methods.count != 0 {
            let end = methods.base.checked_add(u64::from(methods.count) * 8)?;
            if methods.base == 0
                || !self
                    .segments
                    .iter()
                    .any(|s| s.start <= methods.base && end <= s.memory_end)
            {
                return None;
            }
        }
        Some((
            name,
            Module {
                address: addr,
                methods,
            },
        ))
    }

    fn modules_at(&self, addr: u64) -> Option<HashMap<&'a str, Module>> {
        let table = self.table(addr, 8)?;
        let mut modules = HashMap::new();
        for i in 0..table.count {
            let (name, methods) = self.module(self.pointer(table.slot(i)?)?)?;
            if modules.insert(name, methods).is_some() {
                return None;
            }
        }
        Some(modules)
    }

    fn executable_table(&self, at: u64) -> Option<Table> {
        let table = self.table(at, 8)?;
        let mut seen = false;
        for i in 0..table.count.min(32) {
            let p = self.pointer(table.slot(i)?)?;
            if p != 0 {
                if !self.is_executable(p) || p % 4 != 0 {
                    return None;
                }
                seen = true;
            }
        }
        seen.then_some(table)
    }

    // The number of interop tables and presence of adjustor thunks vary.
    // Verify the generic and invoker arrays before accepting a layout.
    fn code_base(&self, modules_at: u64) -> Option<u64> {
        for (distance, invokers_at) in [(0x78, 0x28), (0x68, 0x28), (0x60, 0x20), (0x70, 0x20)] {
            let Some(base) = modules_at.checked_sub(distance) else {
                continue;
            };
            if self.table(base, 8).is_some()
                && self.executable_table(base + 0x10).is_some()
                && self.executable_table(base + invokers_at).is_some()
            {
                return Some(base);
            }
        }
        None
    }

    fn metadata_at(&self, fields: u64) -> Option<Metadata> {
        let address = fields.checked_sub(0x50)?;
        // A run of Il2CppGenericInst can also look like repeated
        // (count, pointer) pairs. Check all preceding registration tables.
        self.table(address, 8)?;
        self.table(address + 0x10, 8)?;
        self.table(address + 0x20, 12)?;
        self.table(address + 0x40, 12)?;
        let types = self.table(address + 0x30, 8)?;
        let offsets = self.table(fields, 8)?;
        let sizes = self.table(fields.checked_add(16)?, 8)?;
        if offsets.count != sizes.count || offsets.count > types.count {
            return None;
        }
        // Reject accidental repeated counts, including arrays of field sizes.
        for i in 0..types.count.min(32) {
            let ty = self.pointer(types.slot(i)?)?;
            if ty == 0 {
                return None;
            }
            let kind = (self.word(ty.checked_add(8)?)? >> 16) as u8;
            if !(1..=0x21).contains(&kind) {
                return None;
            }
        }
        let by_ref_bit = infer_byref((0..types.count).map(|i| {
            let ty = self.pointer(types.slot(i)?)?;
            self.word(ty.checked_add(8)?)
        }))?;
        Some(Metadata {
            address,
            types,
            offsets,
            sizes,
            by_ref_bit,
        })
    }

    pub(super) fn discover(&mut self, images: &[String]) -> Result<()> {
        let requested: HashSet<_> = images.iter().map(String::as_str).collect();
        let mut best = (0, 0);
        for segment in self.segments.iter().filter(|s| s.flags & elf::PF_W != 0) {
            let padding = segment.start.wrapping_neg() as usize & 7;
            let Some(data) = segment.bytes.get(padding..) else {
                continue;
            };
            let words = data.as_chunks::<8>().0;
            for (i, word) in words.iter().enumerate() {
                let count = u64::from_le_bytes(*word);
                if count == 0 || count > u32::MAX as u64 {
                    continue;
                }
                let addr = segment.start + (padding + i * 8) as u64;
                // fieldOffsets and typeDefinitionsSizes are indexed by the same definitions.
                if count > u64::from(self.definition_count())
                    && words.get(i + 2) == Some(word)
                    && let Some(meta) = self.metadata_at(addr)
                {
                    self.metadata = Some(meta);
                }
                if count > 65536 || count < best.0 as u64 {
                    continue;
                }
                let Some(modules) = self.modules_at(addr) else {
                    continue;
                };
                let overlap = modules
                    .keys()
                    .filter(|name| requested.contains(**name))
                    .count();
                let score = (overlap, modules.len());
                if score > best && (requested.is_empty() || overlap > 0) {
                    best = score;
                    self.code = self.code_base(addr);
                    self.modules = modules;
                }
            }
        }
        ensure!(
            !self.modules.is_empty(),
            "could not locate a matching IL2CPP codegen module table"
        );
        Ok(())
    }
}

impl Native<'_> {
    fn method_spec_row(&self, index: u32) -> Option<u64> {
        let address = self.metadata.as_ref()?.address.checked_add(0x40)?;
        self.table(address, 12)?.row(index, 12)
    }
    pub(crate) fn method_spec(&self, index: u32) -> Option<u32> {
        self.word(self.method_spec_row(index)?)
    }

    /// Concrete arguments of a method-only MethodSpec. A class instance
    /// needs a separate type context and cannot be silently discarded.
    pub(crate) fn method_arguments(&self, index: u32, arity: u32) -> Option<Vec<u64>> {
        let row = self.method_spec_row(index)?;
        if self.word(row + 4)? != u32::MAX || arity == 0 || arity > u32::from(u16::MAX) {
            return None;
        }
        let insts = self.table(self.metadata.as_ref()?.address.checked_add(0x10)?, 8)?;
        let inst = self.pointer(insts.slot(self.word(row + 8)?)?)?;
        self.inst_arguments(inst, arity)
    }

    /// A MethodSpec with both class_inst and method_inst must describe
    /// precisely the class carried by the actual unboxed receiver.
    pub(crate) fn member_arguments(
        &self,
        spec: u32,
        owner: TypeInfo,
        class_arity: u32,
        method_arity: u32,
    ) -> Option<Vec<u64>> {
        if !(1..=32).contains(&class_arity) || !(1..=32).contains(&method_arity) || owner.by_ref {
            return None;
        }
        let row = self.method_spec_row(spec)?;
        let insts = self.table(self.metadata.as_ref()?.address.checked_add(16)?, 8)?;
        let inst = |n| self.pointer(insts.slot(self.word(row + n)?)?);
        if self.inst_arguments(inst(4)?, class_arity)?
            != self.class_arguments(owner, class_arity)?
        {
            return None;
        }
        self.inst_arguments(inst(8)?, method_arity)
    }

    /// Il2CppGenericClass.context is (class_inst, method_inst) on ARM64.
    pub(crate) fn class_arguments(&self, t: TypeInfo, arity: u32) -> Option<Vec<u64>> {
        if t.kind != 0x15 || t.definition.is_none() || arity == 0 || arity > u32::from(u16::MAX) {
            return None;
        }
        self.inst_arguments(self.pointer(t.data.checked_add(8)?)?, arity)
    }

    fn inst_arguments(&self, inst: u64, arity: u32) -> Option<Vec<u64>> {
        if inst == 0 {
            return None;
        }
        let args = self.table(inst, 8)?;
        if args.count != arity {
            return None;
        }
        (0..arity)
            .map(|i| self.pointer(args.slot(i)?).filter(|&p| p != 0))
            .collect()
    }

    pub(crate) fn type_indices(&self) -> HashMap<u64, i32> {
        let mut result = HashMap::with_capacity((self.type_count() as usize).min(256 * 1024));
        self.type_pointers(|i, p| {
            result.entry(p).or_insert(i);
        });
        result
    }

    /// Visit potential constructed types in registration order. Reading the
    /// flags first avoids resolving the data pointer of every unrelated type.
    pub(crate) fn constructed_candidates(&self, mut visit: impl FnMut(i32, Option<u32>)) {
        self.type_pointers(|i, p| {
            if let Some(bits) = p.checked_add(8).and_then(|a| self.word(a))
                && matches!((bits >> 16) as u8, 0x15 | 0x1d)
                && let Some(t) = self.type_at(p)
                && !t.by_ref
                && (t.kind == 0x1d || t.definition.is_some())
            {
                visit(i, t.definition);
            }
        });
    }

    fn type_pointers(&self, mut visit: impl FnMut(i32, u64)) {
        let Some(m) = &self.metadata else { return };
        // The type table and relocations are both ordered by slot address.
        // Walk them together instead of searching the entire image for every type.
        let mut cursor = self.relocations.partition_point(|&(a, _)| a < m.types.base);
        for i in 0..m.types.count.min(i32::MAX as u32) {
            let Some(slot) = m.types.slot(i) else { break };
            while self.relocations.get(cursor).is_some_and(|r| r.0 < slot) {
                cursor += 1;
            }
            let pointer = match self.relocations.get(cursor) {
                Some(&(a, p)) if a == slot => {
                    if self
                        .relocations
                        .get(cursor + 1)
                        .is_some_and(|r| r.0 == slot)
                    {
                        self.pointer(slot)
                    } else {
                        Some(p)
                    }
                }
                _ => self.raw(slot),
            };
            if let Some(p) = pointer
                && p != 0
            {
                visit(i as i32, p);
            }
        }
    }
}

#[test]
fn method_spec_stride_differs_from_pointer_stride() {
    let table = Table {
        base: 0x1000,
        count: 5,
    };
    assert_eq!(table.row(2, 12), Some(0x1018));
    assert_eq!(table.slot(2), Some(0x1010));
    assert_eq!(table.row(5, 12), None);
}

#[test]
fn byref_prefix_cannot_vote_against_the_value_type_layout() {
    for (prefix, ordinary, bit) in [(0x20110002, 0x80110000, 29), (0x40110002, 0x00110000, 30)] {
        let entries = std::iter::repeat_n(Some(prefix), 512).chain([Some(ordinary); 8]);
        assert_eq!(infer_byref(entries), Some(bit));
    }
    assert_eq!(infer_byref([Some(0x00120000)].into_iter()), Some(29));
    assert_eq!(infer_byref([None].into_iter()), None);
}

#[test]
fn mixed_method_spec_requires_exact_owner_and_both_arities() {
    let check = |owner_arg, class, method, n, k| {
        let mut elf = crate::native::tests::example();
        let mut put = |at: usize, x: u64| elf[at..at + 8].copy_from_slice(&x.to_le_bytes());
        put(0x510, 2);
        put(0x608, 0x760);
        put(0x640, u64::from(class) << 32);
        put(0x648, u64::from(method));
        put(0x688, 0x110000);
        put(0x690, 0x700);
        put(0x698, 0x150000);
        put(0x700, 0x680);
        put(0x708, 0x720);
        put(0x720, 1);
        put(0x728, 0x730);
        put(0x730, owner_arg);
        put(0x760, 2);
        put(0x768, 0x770);
        put(0x770, 0x6a0);
        put(0x778, 0x6b0);
        let native = Native::read_image(&elf)
            .unwrap()
            .register(&["A.dll".into(), "B.dll".into()])
            .unwrap();
        let ty = native.type_info(1).unwrap();
        assert_eq!(native.method_arguments(0, 2), None);
        native.member_arguments(0, ty, n, k)
    };
    assert_eq!(check(0x680, 0u32, 1u32, 1, 2), Some(vec![0x6a0, 0x6b0]));
    assert_eq!(check(0x6a0, 0, 1, 1, 2), None);
    assert_eq!(check(0x680, 0, 1, 2, 1), None);
    assert_eq!(check(0x680, 0, 1, 1, 1), None);
    assert_eq!(check(0x680, 0, u32::MAX, 1, 2), None);
    assert_eq!(check(0x680, 1, 0, 1, 2), None);
}
