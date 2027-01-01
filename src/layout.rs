//! AArch64 IL2CPP object layouts. Registration offsets on values include
//! the object header; their storage size and alignment as members do not.
//! Generic definitions frequently have only zero placeholders in both tables.
use crate::{
    infer::{Field, reference},
    metadata::TypeDef,
    model::Model,
    native::TypeInfo,
};

mod auto;
pub(crate) use auto::{indirect_prefix, input_width, reference_record, scalar_record};
mod closed;
pub(crate) use closed::{Buffer, ContextClass, context_type, receiver_storage, shared_buffers};
mod invariant;
use closed::Resolved;
pub(crate) use invariant::{
    generic_reference_field, method_reference, shared_fields, shared_reference_pair,
};

const HEADER: i64 = 16;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Storage {
    bytes: i64,
    align: i64,
}

fn scalar(m: &Model<'_>, t: TypeInfo) -> Option<Storage> {
    let bytes = if reference(m, t) || t.by_ref {
        8
    } else {
        match t.kind {
            2 | 4 | 5 => 1,
            3 | 6 | 7 => 2,
            8 | 9 | 12 => 4,
            10 | 11 | 13 | 0xf | 0x10 | 0x18 | 0x19 | 0x1b => 8,
            _ => return None,
        }
    };
    Some(Storage {
        bytes,
        align: bytes,
    })
}

fn registered_size(m: &Model<'_>, id: u32) -> Option<i64> {
    let boxed = i64::from(m.boxed_size(id)?);
    // An uninflated size slot can be -1 or a header with no payload.
    (boxed > HEADER && boxed <= i64::from(i32::MAX)).then_some(boxed - HEADER)
}

pub(crate) fn width(m: &Model<'_>, t: TypeInfo) -> Option<i64> {
    if let Some(s) = scalar(m, t) {
        return Some(s.bytes);
    }
    let id = t.definition?;
    let d = m.md.types.get(id as usize)?;
    if t.kind == 0x11
        && d.generic_container < 0
        && d.bitfield & 3 == 1
        && let Some(bytes) = registered_size(m, id)
    {
        return Some(bytes);
    }
    Walker::new(m).measure(t, None).map(|s| s.bytes)
}

/// Only declared fields. Callers walk parents separately. No recursive
/// measurement ever calls fields(), including for malformed self references.
pub(crate) fn fields<'a>(m: &'a Model<'_>, ty: i32) -> Option<&'a [Field]> {
    let t = m.info(ty as u32)?;
    let id = t.definition?;
    let d = m.md.types.get(id as usize)?;
    // A generic reference still has ordinary registered members and parents.
    // Empty lists must let the caller continue to its base (e.g. delegates).
    if d.bitfield & 1 != 0 && (d.generic_container >= 0 || t.kind == 0x15) {
        // Never reuse a definition's field types/offsets for another instantiation.
        return m
            .instantiated_fields
            .get(ty as usize)?
            .get_or_init(|| {
                let mut result = Vec::new();
                Walker::new(m).measure(t, Some(&mut result))?;
                Some(Instance {
                    fields: result.into_boxed_slice(),
                    arrays: Box::default(),
                })
            })
            .as_ref()
            .map(|i| i.fields.as_ref());
    }
    let registered = m.fields.get(id as usize)?.get_or_init(|| {
        (0..d.field_count)
            .filter_map(|i| {
                let number = d.field_start.checked_add(i)? as usize;
                let ty = m.md.fields.get(number)?.type_index;
                let info = m.info(ty as u32)?;
                if info.attributes & 0x40 != 0 {
                    return None;
                }
                let offset = i64::from(m.native.field_offset(id, i)?);
                let is_static = info.attributes & 0x10 != 0;
                if offset < 0 || (!is_static && offset < HEADER) {
                    return None;
                }
                Some(Field {
                    number,
                    ty,
                    offset,
                    is_static,
                    width: width(m, info).unwrap_or(0),
                })
            })
            .collect()
    });
    if t.kind == 0x15 && !t.by_ref && d.bitfield & 1 == 0 {
        return Some(
            m.instantiated_fields
                .get(ty as usize)?
                .get_or_init(|| closed::class_fields(m, t, registered))
                .as_ref()
                .map(|i| i.fields.as_ref())
                .unwrap_or(registered),
        );
    }
    Some(registered)
}

fn align_up(value: i64, alignment: i64) -> Option<i64> {
    Some(value.checked_add(alignment - 1)? & -alignment)
}

pub(crate) fn pack(d: &TypeDef) -> Option<i64> {
    match (d.bitfield >> 6) & 15 {
        0 => Some(8),
        n @ 1..=8 => Some(1 << (n - 1)),
        _ => None,
    }
}

pub(crate) fn arguments(m: &Model<'_>, t: TypeInfo, d: &TypeDef) -> Option<Vec<i32>> {
    if t.kind != 0x15 {
        // Open definitions may have an invariant layout, e.g. T* followed by int.
        return Some(Vec::new());
    }
    let c = m.md.generic_containers.get(d.generic_container as usize)?;
    if c.is_method || Some(c.owner) != t.definition {
        return None;
    }
    let addresses = m.native.class_arguments(t, c.parameter_count)?;
    let ids = m.type_ids.get_or_init(|| m.native.type_indices());
    addresses
        .into_iter()
        .map(|p| ids.get(&p).copied())
        .collect()
}

// Lookup keys use runtime identities, not rendered names. The table is needed
// only when a field itself has a type expression such as Inner<T> or T[].
#[derive(Default)]
pub(crate) struct Constructed {
    by_definition: std::collections::HashMap<Option<u32>, Candidates>,
}

#[derive(Default)]
struct Candidates {
    indices: Vec<i32>,
    by_arguments: std::sync::OnceLock<std::collections::HashMap<Vec<i32>, i32>>,
}

/// A stripped SZARRAY registration does not invalidate the element of
/// a closed T[] declaration. Keep the shape outside the type-indexed
/// field list: callers needing the actual array type still fail closed.
#[derive(Debug, Copy, Clone)]
pub(crate) struct ArrayField {
    pub number: usize,
    pub element: i32,
    offset: i64,
}
pub(crate) struct Instance {
    fields: Box<[Field]>,
    arrays: Box<[ArrayField]>,
}
pub(crate) type FieldCache = std::sync::OnceLock<Option<Instance>>;
pub(crate) fn array_field(m: &Model<'_>, ty: i32, offset: i64) -> Option<ArrayField> {
    if offset < HEADER || offset % 8 != 0 || m.info(ty as u32)?.kind != 0x15 {
        return None;
    }
    fields(m, ty)?;
    let instance = m.instantiated_fields.get(ty as usize)?.get()?.as_ref()?;
    instance.arrays.iter().find(|a| a.offset == offset).copied()
}

pub(crate) fn expression(m: &Model<'_>, t: TypeInfo) -> Option<Vec<i32>> {
    match t.kind {
        0x15 => arguments(m, t, m.md.types.get(t.definition? as usize)?),
        0x1d => Some(vec![
            *m.type_ids
                .get_or_init(|| m.native.type_indices())
                .get(&t.data)?,
        ]),
        _ => None,
    }
}

/// Preserve the runtime identity of a closed reference element. The
/// definition index would turn C<int> into C<T>, and a jagged array has
/// no definition at all. Do not propagate a generic aggregate loaded
/// into a register as an address into the array's unboxed storage.
pub(crate) fn array_element(m: &Model<'_>, address: u64, elem: TypeInfo) -> Option<i32> {
    if elem.by_ref {
        return None;
    }
    match elem.kind {
        0x11 | 0x12 => Some(m.md.types.get(elem.definition? as usize)?.byval_type),
        2 | 0xe | 0x15 | 0x1c | 0x1d
            if (elem.kind == 2 || reference(m, elem)) && closed_element(m, elem) =>
        {
            m.type_ids
                .get_or_init(|| m.native.type_indices())
                .get(&address)
                .copied()
        }
        _ => None,
    }
}

/// The runtime supplies these interfaces for vectors even though there is
/// no interface list on a vector TypeInfo. Require the same closed argument
/// in the registration table. Do not infer covariance or erase T to object.
pub(crate) fn array_collection(m: &Model<'_>, src: TypeInfo, dst: TypeInfo) -> Option<()> {
    if src.kind != 0x1d || dst.kind != 0x15 || src.by_ref || dst.by_ref {
        return None;
    }
    let id = dst.definition? as usize;
    let d = m.md.types.get(id)?;
    if d.flags & 0x20 == 0
        || d.bitfield & 1 != 0
        || d.namespace != "System.Collections.Generic"
        || !matches!(
            d.name.as_str(),
            "IEnumerable`1"
                | "ICollection`1"
                | "IList`1"
                | "IReadOnlyCollection`1"
                | "IReadOnlyList`1"
        )
        || !matches!(
            m.md.images.get(*m.image_of_type.get(id)?)?.name.as_str(),
            "mscorlib.dll" | "System.Private.CoreLib.dll"
        )
        || !closed_element(m, src)
    {
        return None;
    }
    let element = *m
        .type_ids
        .get_or_init(|| m.native.type_indices())
        .get(&src.data)?;
    (arguments(m, dst, d)?.as_slice() == [element]).then_some(())
}

/// An exact reference or a direct, closed interface implementation. The
/// registration is authoritative even when distinct types print alike.
pub(crate) fn reference_store(m: &Model<'_>, src: TypeInfo, dst: TypeInfo) -> bool {
    if !reference(m, src) || !closed_element(m, src) {
        return false;
    }
    let same = |t: TypeInfo| !t.by_ref && t.kind == dst.kind && t.data == dst.data;
    if same(src) {
        return true;
    }
    let Some(d) = src.definition.and_then(|id| m.md.types.get(id as usize)) else {
        return false;
    };
    let matches = |index: i32| -> Option<()> {
        let interface = m.info(index as u32)?;
        if same(interface) {
            return Some(());
        }
        if interface.kind != 0x15
            || dst.kind != 0x15
            || interface.by_ref
            || interface.definition != dst.definition
        {
            return None;
        }
        // Compare the supplied bindings directly. Building or looking
        // up every constructed type just to compare one interface is
        // expensive on a cold model. Nested substitutions stay unknown.
        let args = arguments(m, src, d)?;
        let pattern = expression(m, interface)?;
        let target = expression(m, dst)?;
        if pattern.len() != target.len() || target.is_empty() {
            return None;
        }
        let mut walker = Walker::new(m);
        for (open, expected) in pattern.into_iter().zip(target) {
            if open == expected {
                continue;
            }
            if m.info(open as u32)?.kind != 0x13
                || !matches!(walker.substitute(d,&args,open,0)?,Resolved::Type(ty) if ty==expected)
            {
                return None;
            }
        }
        Some(())
    };
    m.md.interfaces
        .iter()
        .skip(d.interface_start as usize)
        .take(d.interface_count as usize)
        .any(|&i| matches(i).is_some())
}

/// Only a fully closed element can be named at a specialized call site.
/// Share a budget across siblings so malformed generic graphs stay bounded.
pub(crate) fn closed_element(m: &Model<'_>, t: TypeInfo) -> bool {
    fn check(m: &Model<'_>, t: TypeInfo, depth: u8, budget: &mut usize) -> Option<()> {
        *budget = budget.checked_sub(1)?;
        if depth > 12 || (depth > 0 && t.by_ref) {
            return None;
        }
        match t.kind {
            2..=14 | 0x18 | 0x19 | 0x1c => Some(()),
            0x11 | 0x12 => {
                (m.md.types.get(t.definition? as usize)?.generic_container == -1).then_some(())
            }
            0x15 if depth < 5 => {
                let parts = expression(m, t)?;
                if parts.is_empty() || parts.len() > 32 {
                    return None;
                }
                for index in parts {
                    check(m, m.info(index as u32)?, depth + 1, budget)?;
                }
                Some(())
            }
            0x14 | 0x1d => {
                let ptr = if t.kind == 0x14 {
                    m.native.pointer(t.data)?
                } else {
                    t.data
                };
                let index = *m
                    .type_ids
                    .get_or_init(|| m.native.type_indices())
                    .get(&ptr)?;
                check(m, m.info(index as u32)?, depth + 1, budget)
            }
            _ => None,
        }
    }
    check(m, t, 0, &mut 128).is_some()
}

/// Resolve only the requested generic definition (None is SZARRAY).
/// Building a group may read registrations and type IDs, but must never
/// call layout or substitution: those can re-enter the same OnceLock.
pub(crate) fn constructed_type(
    m: &Model<'_>,
    definition: Option<u32>,
    parts: &[i32],
) -> Option<i32> {
    let types = m.constructed_types.get_or_init(|| {
        let mut index = Constructed::default();
        m.native.constructed_candidates(|i, key| {
            index.by_definition.entry(key).or_default().indices.push(i);
        });
        index
    });
    let group = types.by_definition.get(&definition)?;
    let by_arguments = group.by_arguments.get_or_init(|| {
        let mut result = std::collections::HashMap::new();
        for &i in &group.indices {
            if let Some(t) = m.info(i as u32)
                && let Some(args) = expression(m, t)
            {
                // Keep the first registration, including aliased pointers.
                result.entry(args).or_insert(i);
            }
        }
        result
    });
    by_arguments.get(parts).copied()
}

/// A ref to a value type points at its unboxed storage even when the
/// by-value ABI would use one register or the floating-point bank. The
/// by-value identity is only for field lookup, never for argument placement.
pub(crate) fn referenced_struct(m: &Model<'_>, t: TypeInfo) -> Option<i32> {
    if !t.by_ref || !matches!(t.kind, 0x11 | 0x15) {
        return None;
    }
    let d = m.md.types.get(t.definition? as usize)?;
    if d.bitfield & 3 != 1 || d.flags & 0x10 != 0 {
        return None;
    }
    let byval = match t.kind {
        0x11 if d.generic_container == -1 => d.byval_type,
        0x15 => constructed_type(m, t.definition, &expression(m, t)?)?,
        _ => return None,
    };
    let target = m.info(byval as u32)?;
    (!target.by_ref && target.kind == t.kind && target.definition == t.definition).then_some(byval)
}

struct Walker<'m, 'a> {
    m: &'m Model<'a>,
    path: Vec<(u8, u64)>,
    remaining: u32,
    bound_auto_size: bool,
    arrays: Vec<ArrayField>,
}

impl<'m, 'a> Walker<'m, 'a> {
    fn new(m: &'m Model<'a>) -> Self {
        Self {
            m,
            path: Vec::new(),
            remaining: 4096,
            bound_auto_size: false,
            arrays: Vec::new(),
        }
    }

    fn measure(&mut self, t: TypeInfo, out: Option<&mut Vec<Field>>) -> Option<Storage> {
        self.measure_with(t, None, out)
    }

    fn measure_with(
        &mut self,
        t: TypeInfo,
        bound: Option<&[i32]>,
        out: Option<&mut Vec<Field>>,
    ) -> Option<Storage> {
        if !matches!(t.kind, 0x11 | 0x15) || t.by_ref {
            return None;
        }
        let key = (t.kind, t.data);
        if self.path.len() == 16 || self.path.contains(&key) {
            return None;
        }
        self.path.push(key);
        let result = self.record(t, bound, out);
        self.path.pop();
        result
    }

    fn record(
        &mut self,
        t: TypeInfo,
        bound: Option<&[i32]>,
        mut out: Option<&mut Vec<Field>>,
    ) -> Option<Storage> {
        let m = self.m;
        let id = t.definition?;
        let d = m.md.types.get(id as usize)?;
        // Explicit offsets or unknown base-class layouts cannot be inferred
        // from declaration order. Known non-generic offsets are handled above.
        let class = d.bitfield & 1 == 0;
        if d.flags & 0x10 != 0 || (class && (out.is_none() || t.kind != 0x15)) {
            return None;
        }
        self.remaining = self.remaining.checked_sub(d.field_count)?;
        let declared;
        let args = if let Some(bound) = bound {
            bound
        } else {
            declared = arguments(m, t, d)?;
            declared.as_slice()
        };
        let pack = pack(d)?;
        let mut end = HEADER;
        let mut align = if class { 8 } else { 1 };
        let mut count = 0;
        let check_order = self.bound_auto_size && d.generic_container >= 0 && d.flags & 0x18 == 0;
        let mut upper = 0i64;
        for i in 0..d.field_count {
            let number = d.field_start.checked_add(i)? as usize;
            let index = m.md.fields.get(number)?.type_index;
            let raw = m.info(index as u32)?;
            if raw.attributes & 0x50 != 0 {
                continue; // literal and static fields never consume instance space
            }
            // An enclosing struct only needs this field's size. Even an
            // open reference (e.g. Task<T> in a generic builder) occupies
            // one pointer. Never expose it as a closed field identity.
            let resolved = if out.is_none() && reference(m, raw) {
                Resolved::Anonymous(scalar(m, raw)?)
            } else {
                self.substitute(d, args, index, 0)?
            };
            let (ty, s) = match resolved {
                Resolved::Type(ty) => {
                    let info = m.info(ty as u32)?;
                    if d.bitfield & 2 != 0 && (info.by_ref || !matches!(info.kind, 4..=11)) {
                        return None;
                    }
                    (
                        Some(ty),
                        scalar(m, info).or_else(|| self.measure(info, None))?,
                    )
                }
                Resolved::Anonymous(s) if d.bitfield & 2 == 0 => (None, s),
                Resolved::Anonymous(_) => return None,
            };
            if check_order {
                // Each field fits an independently rounded slot. This
                // bounds any reordering without assuming field offsets.
                upper = upper.checked_add(align_up(s.bytes, pack.min(8))?)?;
            }
            let alignment = s.align.min(pack);
            let offset = align_up(end, alignment)?;
            if let Some(registered) = m.native.field_offset(id, i)
                && registered != 0
                && i64::from(registered) != offset
            {
                return None;
            }
            end = offset.checked_add(s.bytes)?;
            align = align.max(alignment);
            count += 1;
            // Only the outermost measured class can publish shapes.
            // substitute already verified the variable owner, ordinal
            // and closed argument. Discard the whole cache on any later
            // offset, size or parent disagreement.
            if class
                && out.is_some()
                && ty.is_none()
                && raw.kind == 0x1d
                && !raw.by_ref
                && let Some(param) = m.native.type_at(raw.data)
                && param.kind == 0x13
                && !param.by_ref
                && let Some(p) = m.md.generic_parameters.get(param.data as usize)
                && let Some(&element) = args.get(p.number as usize)
                && let Some(e) = m.info(element as u32)
                && !e.by_ref
                && (reference(m, e) || matches!(e.kind, 2..=13))
                && closed_element(m, e)
            {
                self.arrays.push(ArrayField {
                    number,
                    element,
                    offset,
                });
            }
            if let Some(fields) = &mut out
                && let Some(ty) = ty
            {
                fields.push(Field {
                    number,
                    ty,
                    offset,
                    width: s.bytes,
                    is_static: false,
                });
            }
        }
        if d.bitfield & 2 != 0 && count != 1 {
            return None;
        }
        let bytes = align_up((end - HEADER).max(1), align)?;
        // Only disjoint-frame proofs request the bound. They emit
        // a typed lvalue, never a byte copy of the conservative size.
        let bytes = if check_order && count > 1 {
            bytes.max(upper)
        } else {
            bytes
        };
        if bytes > i64::from(i32::MAX)
            || (d.generic_container < 0 && registered_size(m, id).is_some_and(|n| n != bytes))
        {
            return None;
        }
        Some(Storage { bytes, align })
    }
}

/// A whole-record zero store needs an exact storage footprint, independent
/// of ABI classification. Closed generic fields have no reliable size on
/// the uninstantiated definition, so measure them with their own arguments.
pub(crate) fn complete_value(m: &Model<'_>, t: TypeInfo, bytes: i64) -> bool {
    let Some(id) = t.definition else { return false };
    let Some(d) = m.md.types.get(id as usize) else {
        return false;
    };
    !t.by_ref
        && d.bitfield & 3 == 1
        && d.flags & 0x18 == 8
        && (t.kind == 0x15 || t.kind == 0x11 && registered_size(m, id) == Some(bytes))
        && closed_element(m, t)
        && Walker::new(m)
            .measure(t, None)
            .is_some_and(|s| s.bytes == bytes)
}

/// Auto-layout has no portable declaration order. Accept a concrete
/// unboxed owner only when the registration proves every instance offset
/// and the entire footprint agrees with the independent field walk.
pub(crate) fn registered_auto(m: &Model<'_>, t: TypeInfo) -> Option<()> {
    let id = t.definition?;
    let d = m.md.types.get(id as usize)?;
    if t.kind != 0x11
        || t.by_ref
        || d.bitfield & 3 != 1
        || d.generic_container >= 0
        || d.flags & 0x18 != 0
        || !closed_element(m, t)
    {
        return None;
    }
    let expected = registered_size(m, id)?;
    let mut members = Vec::new();
    let extent = Walker::new(m).measure(t, Some(&mut members))?;
    if extent.bytes != expected || members.is_empty() {
        return None;
    }
    for f in members {
        let i = u32::try_from(f.number).ok()?.checked_sub(d.field_start)?;
        if i64::from(m.native.field_offset(id, i)?) != f.offset {
            return None;
        }
    }
    Some(())
}

/// AAPCS64 places the same small aggregate in a single X register both
/// as a parameter and as a result. A failed HFA query is not evidence:
/// a closed generic of floats may have an unresolved definition-level HFA.
/// Require a concrete integer, enum or reference member and a complete
/// layout. Return the number of fields so a consumer can distinguish a
/// scalar wrapper from several packed components.
pub(crate) fn single_gpr_fields(m: &Model<'_>, t: TypeInfo) -> Option<usize> {
    gpr_layout(m, t, 1..=8).map(|(_, count)| count)
}

/// A closed, measured non-HFA occupying two consecutive integer
/// registers. Include ABI tail padding, but never a third partial word.
pub(crate) fn pair_size(m: &Model<'_>, t: TypeInfo) -> Option<u8> {
    gpr_layout(m, t, 9..=16).map(|(bytes, _)| bytes)
}

// An explicitly laid out subrecord can stop recursive layout without
// making its containing record ambiguous. Never reinterpret the nested
// storage. Require registered widths and an unbroken tiling of the outer
// sequential value. Five non-empty members rule out a 4-lane HFA.
pub(crate) fn large_record(m: &Model<'_>, t: crate::native::TypeInfo) -> Option<u8> {
    let id = t.definition?;
    let d = m.typedef(id);
    let bytes = u8::try_from(width(m, t)?).ok()?;
    if t.by_ref
        || t.kind != 0x11
        || d.generic_container >= 0
        || d.bitfield & 3 != 1
        || d.flags & 0x18 != 8
        || bytes <= 32
        || !(5..=128).contains(&d.field_count)
    {
        return None;
    }
    let mut cursor = 16;
    let mut n = 0;
    for i in 0..d.field_count {
        let field = m.md.fields.get(d.field_start.checked_add(i)? as usize)?;
        let f = m.info(field.type_index as u32)?;
        if f.attributes & 0x50 != 0 {
            continue;
        }
        let len = width(m, f)?;
        if f.by_ref
            || len <= 0
            || !matches!(f.kind, 2..=13 | 0x11)
            || i64::from(m.native.field_offset(id, i)?) != cursor
        {
            return None;
        }
        cursor += len;
        n += 1;
    }
    (n > 4 && cursor == 16 + i64::from(bytes)).then_some(bytes)
}

/// For a by-value non-HFA larger than two words the ABI passes a copy
/// indirectly. Keep positive non-floating evidence and the layout checks.
pub(crate) fn indirect_size(m: &Model<'_>, t: TypeInfo) -> Option<u8> {
    gpr_layout(m, t, 17..=255).map(|(n, _)| n)
}

pub(crate) fn auto_return(m: &Model<'_>, t: TypeInfo) -> Option<u8> {
    let d = m.md.types.get(t.definition? as usize)?;
    if t.kind != 0x15 || d.flags & 0x18 != 0 {
        return None;
    }
    measured_abi(m, t, 9..=255, true).map(|p| p.0)
}

fn gpr_layout(
    m: &Model<'_>,
    t: TypeInfo,
    sizes: std::ops::RangeInclusive<i64>,
) -> Option<(u8, usize)> {
    measured_abi(m, t, sizes, false)
}

fn measured_abi(
    m: &Model<'_>,
    t: TypeInfo,
    sizes: std::ops::RangeInclusive<i64>,
    return_only: bool,
) -> Option<(u8, usize)> {
    let owner = t.definition?;
    let d = m.md.types.get(owner as usize)?;
    if t.by_ref
        || d.bitfield & 3 != 1
        || d.flags & 0x10 != 0
        || !matches!(t.kind, 0x11 | 0x15)
        || !closed_element(m, t)
        || matches!(
            d.name.as_str(),
            "__Il2CppFullySharedGenericType" | "__Il2CppFullySharedGenericStructType"
        )
    {
        return None;
    }
    // Reject oversized non-generic values before walking their fields.
    let pair = *sizes.start() > 8;
    if (t.kind == 0x11 && !sizes.contains(&registered_size(m, owner)?))
        || (t.kind == 0x15
            && d.flags & 0x18 != 8
            && (!(return_only && d.field_count == 2
                || matches!(d.field_count, 2 | 3) && sizes.contains(&16))
                || !m.layout_ctors.contains_key(&owner)))
    {
        return None;
    }
    let mut members = Vec::new();
    let Storage { bytes, align } = Walker::new(m).measure(t, Some(&mut members))?;
    if !sizes.contains(&bytes) || align > 8 {
        return None;
    }
    // Auto-layout needs positive evidence for the instantiation. Neither
    // a matching total size nor a zero-filled offset row proves field order.
    if t.kind == 0x15 && d.flags & 0x18 != 8 {
        let proven = if d.field_count == 2 && !return_only {
            auto::float_reference(m, t, &members, bytes).is_some()
        } else {
            auto::confirmed(m, t, &members, bytes)
        };
        if !proven {
            return None;
        }
    }

    let mut general = false;
    let count = members.len();
    let mut members = members.iter().peekable();
    for i in 0..d.field_count {
        let number = d.field_start.checked_add(i)? as usize;
        if m.info(m.md.fields.get(number)?.type_index as u32)?
            .attributes
            & 0x50
            != 0
        {
            continue;
        }
        // A nested constructed field without a registration has no
        // exposed type. Walker has still measured its complete storage.
        // Another, resolved field must prove an integer-register ABI.
        if pair && t.kind == 0x15 && members.peek().is_none_or(|f| f.number != number) {
            continue;
        }
        let field = members.next()?;
        let value = m.info(field.ty as u32)?;
        if field.number != number
            || value.by_ref
            || (t.kind == 0x11 && i64::from(m.native.field_offset(owner, i)?) != field.offset)
        {
            return None;
        }
        match value.kind {
            2..=11 | 0x18 | 0x19 => general = true,
            12 | 13 => {}
            0x11 if crate::infer::enum_storage(m, field.ty).is_some() => general = true,
            _ if reference(m, value) && closed_element(m, value) => general = true,
            // Nested records were measured recursively. They may be HFAs
            // themselves, so require positive non-FP evidence elsewhere.
            0x11 | 0x15 if pair && !reference(m, value) && closed_element(m, value) => {}
            _ => return None,
        }
    }
    // More than four measured, registered instance fields rule out a
    // homogeneous aggregate, even for a record made entirely of floats.
    let too_many_lanes = bytes > 16 && t.kind == 0x11 && count > 4;
    (general || too_many_lanes).then_some((bytes as u8, count))
}

/// Byte offset of a value's only managed reference, relative to unboxed
/// storage. Some(None) proves a reference-free record. Missing information
/// and multiple references cannot justify folding a single card mark.
pub(crate) fn reference_offset(m: &Model<'_>, ty: i32, bytes: i64) -> Option<Option<i64>> {
    fn walk(m: &Model<'_>, ty: i32, bytes: i64, depth: u8) -> Option<Option<i64>> {
        let t = m.info(ty as u32)?;
        let id = t.definition?;
        let d = m.md.types.get(id as usize)?;
        if depth > 3
            || t.by_ref
            || d.bitfield & 3 != 1
            || !closed_element(m, t)
            || !matches!(t.kind, 0x11 | 0x15)
            || t.kind == 0x11 && registered_size(m, id) != Some(bytes)
        {
            return None;
        }
        let mut members = Vec::new();
        if Walker::new(m).measure(t, Some(&mut members))?.bytes != bytes
            || t.kind == 0x15 && d.flags & 0x18 != 8 && !auto::storage_order(m, t, &members, bytes)
        {
            return None;
        }
        // Measurement can determine the width of an anonymous member
        // without resolving its type. Every instance member must be known.
        // For non-generic values require registration even for auto layout.
        let mut fields = members.iter();
        let mut slot = None;
        for i in 0..d.field_count {
            let number = d.field_start.checked_add(i)? as usize;
            if m.info(m.md.fields.get(number)?.type_index as u32)?
                .attributes
                & 0x50
                != 0
            {
                continue;
            }
            let f = fields.next()?;
            let info = m.info(f.ty as u32)?;
            if f.number != number
                || info.by_ref
                || t.kind == 0x11 && i64::from(m.native.field_offset(id, i)?) != f.offset
            {
                return None;
            }
            let base = f.offset.checked_sub(HEADER)?;
            let address = if reference(m, info) && f.width == 8 {
                base
            } else if matches!(info.kind, 2..=13) || crate::infer::enum_storage(m, f.ty).is_some() {
                continue;
            } else {
                let Some(delta) = walk(m, f.ty, f.width, depth + 1)? else {
                    continue;
                };
                base.checked_add(delta)?
            };
            if slot.replace(address).is_some() {
                return None;
            }
        }
        fields.next().is_none().then_some(slot)
    }
    walk(m, ty, bytes, 0)
}

// A fixed MethodSpec can retain the exact substitutions even when no
// closed TypeInfo survived stripping. Consult measured storage only for
// sequential value types. A header-relative field is not a stack offset.
pub(crate) fn receiver_reference(
    m: &Model<'_>,
    mid: usize,
    spec: u32,
    offset: i64,
) -> Option<(i64, i32)> {
    let (buffer, args) = receiver_storage(m, mid, spec)?;
    let f = m.md.methods.get(mid)?;
    let d = m.md.types.get(f.declaring_type as usize)?;
    if d.flags & 0x18 != 8 || offset < 0 || offset + 8 > buffer.size {
        return None;
    }
    let mut walker = Walker::new(m);
    let mut fields = Vec::new();
    let mut ty = m.info(d.byval_type as u32)?;
    let mut bound = Some(args.as_slice());
    let mut at = offset;
    for _ in 0..4 {
        let class = m.md.types.get(ty.definition? as usize)?;
        if class.flags & 0x18 != 8 || class.bitfield & 3 != 1 {
            return None;
        }
        fields.clear();
        walker.measure_with(ty, bound.take(), Some(&mut fields))?;
        let field = fields.iter().find(|field| {
            field.offset <= HEADER + at && field.offset + field.width >= HEADER + at + 8
        })?;
        at -= field.offset - HEADER;
        ty = m.info(field.ty as u32)?;
        if field.width == 8 && at == 0 && reference(m, ty) && closed_element(m, ty) {
            return Some((buffer.size, field.ty));
        }
    }
    None
}

#[cfg(test)]
mod tests;
