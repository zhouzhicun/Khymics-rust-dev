//! Propagate types on SSA identities before rendering. A disagreement at
//! a join kills the fact. No inference depends on emitted variable names.
mod abstract_slots;
mod aggregate_operator;
pub(crate) use aggregate_operator::operator as arithmetic_symbol;
mod atomic;
mod checked_cast;
mod unboxed;
pub(crate) use checked_cast::Destination as CastDestination;
pub(crate) use unboxed::guard as unbox_guard;
mod context;
mod delegate;
pub(crate) use delegate::{declaration as delegate_declaration, invoke as delegate_invoke};
mod direct_results;
mod elements;
pub(crate) mod enumeration;
pub(crate) use elements::ScalarPath;
mod generic;
pub(crate) use generic::Indirect;
mod indirect;
mod invoker;
pub(crate) mod lookup;
pub(crate) use indirect::enum_storage;
mod nested;
mod offsets;
mod replica;
pub(crate) use nested::container;
mod shared_refs;
mod static_value;
pub(crate) use static_value::StaticGetters;
mod span;
use crate::layout::{fields, width};
use crate::semantic::array::cursor::CheckedIndex;
use crate::{
    arm64::{Flow, Op},
    graph::{Graph, Id, SP, Step, reg},
    model::Model,
    native::TypeInfo,
    stack,
    usage::Facts,
};
pub(crate) use span::Span;
use std::collections::HashMap;

// IL2CPP arm64 compiled_layouts in the Khymics Unity profiles. Only use
// offsets common to all profiles of each listed metadata version.
#[derive(Clone, Copy)]
struct Layout {
    statics: i64,
    vtable: i64,
}
pub(crate) fn statics_offset(version: u32) -> Option<i64> {
    Some(layout(version)?.statics)
}
fn layout(version: u32) -> Option<Layout> {
    match version {
        24 => Some(Layout {
            statics: 184,
            vtable: 304,
        }),
        27 | 29 | 31 | 39 => Some(Layout {
            statics: 184,
            vtable: 312,
        }),
        _ => None,
    }
}

#[derive(Clone, Copy, Debug)]
pub(crate) struct Field {
    pub number: usize,
    pub ty: i32,
    pub offset: i64,
    pub width: i64,
    pub is_static: bool,
}
pub(crate) fn reference(m: &Model<'_>, t: TypeInfo) -> bool {
    !t.by_ref
        && (matches!(t.kind, 0xe | 0x12 | 0x14 | 0x1c | 0x1d)
            || t.kind == 0x15
                && t.definition
                    .and_then(|i| m.md.types.get(i as usize))
                    .is_some_and(|d| d.bitfield & 1 == 0))
}
fn field(m: &Model<'_>, mut ty: i32, mut offset: i64, bytes: i64, static_: bool) -> Option<Field> {
    let t = m.info(ty as u32)?;
    let mut class = t.definition?;
    if !static_ && m.md.types.get(class as usize)?.bitfield & 1 != 0 {
        offset = offset.checked_add(16)?; // registration uses boxed offsets
    }
    for _ in 0..16 {
        let d = m.md.types.get(class as usize)?;
        // A union may have multiple fields at the same byte address.
        if d.flags & 0x10 != 0 {
            return None;
        }
        let mut matches = fields(m, ty)?
            .iter()
            .filter(|f| f.is_static == static_ && f.offset == offset);
        if let Some(f) = matches.next() {
            return (matches.next().is_none() && f.width == bytes).then_some(*f);
        }
        if static_ || d.bitfield & 1 != 0 {
            return None;
        }
        ty = d.parent_type;
        class = m.info(ty as u32)?.definition?;
    }
    None
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
enum Tag {
    Pending,
    #[default]
    Unknown,
    Null,
    Value(i32),
    // Known closed T[] element, without an array TypeIndex.
    Vector(i32),
    Class(i32),
    Statics(i32),
}
fn merge(a: Tag, b: Tag, m: &Model<'_>) -> Tag {
    use Tag::*;
    match (a, b) {
        (Pending, x) | (x, Pending) => x,
        (a, b) if a == b => a,
        (Vector(t), Null) | (Null, Vector(t)) => Vector(t),
        (Null, Value(t)) | (Value(t), Null)
            if m.info(t as u32).is_some_and(|v| reference(m, v)) =>
        {
            Value(t)
        }
        (Value(a), Value(b))
            if m.info(a as u32)
                .zip(m.info(b as u32))
                .is_some_and(|(a, b)| {
                    a.kind == b.kind && a.data == b.data && a.by_ref == b.by_ref
                }) =>
        {
            Value(a.min(b))
        }
        _ => Unknown,
    }
}

#[derive(Debug, Copy, Clone)]
pub(crate) enum Access {
    Member(Id, Field),
    Selected {
        root: Id,
        offset: Id,
        first: Field,
        second: Field,
    },
    VectorField(Id, crate::layout::ArrayField),
    Nested(Id, usize, Field),
    Static(i32, Field),
    Length(Id),
    Index {
        base: Id,
        subscript: Option<Id>,
        extend: Option<bool>,
        delta: i64,
        element: Option<i32>,
        member: Option<usize>,
    },
}
use crate::semantic::memory::Address as Origin;
pub(crate) struct VirtualJoin {
    pub target: Id,
    pub methods: [usize; 2],
    pub first: u64,
    pub private: std::collections::HashSet<Id>,
}
pub(crate) enum DelegateOperand {
    Value(Id),
    Bool(bool),
}
#[derive(Default)]
pub(crate) struct DelegateJoin {
    pub target: Id,
    pub private: Vec<Id>,
    pub edges: Vec<(u64, Id, DelegateOperand)>,
}
#[derive(Default)]
pub(crate) struct Analysis {
    pub(crate) dimensions: crate::semantic::array::dimensions::Dimensions,
    pub delegate_joins: Vec<DelegateJoin>,
    pub virtual_joins: HashMap<u64, VirtualJoin>,
    pub(crate) enumeration: Option<Box<enumeration::Enumeration>>,
    tags: Vec<Tag>,
    nullable_casts: HashMap<Id, i32>,
    offsets: HashMap<(Id, u8), Id>,
    guarded_subscripts: HashMap<u64, CheckedIndex>,
    returned_references: HashMap<Id, i32>,
    reference_spills: HashMap<Id, Id>,
    pub(crate) spilled_values: std::collections::HashSet<Id>,
    shared_fields: Vec<Field>,
    has_float_pair: bool,
    pub(crate) context_reads: Vec<Id>,
    pub(crate) static_reads: HashMap<u64, static_value::Read>,
    static_joins: HashMap<Id, nested::ClassOrigin>,
    copies: HashMap<Id, Id>,
    addresses: HashMap<Id, Origin>,
    loads: HashMap<Id, Origin>,
    integer_conversions: HashMap<Id, (bool, i64)>,
    indexed_constants: HashMap<Id, u64>,
    selected_offsets: HashMap<Id, [i32; 2]>,
    pub stack_interfaces: HashMap<u64, indirect::Outgoing>,
    // Exact incoming addresses only. A value-type tag alone could instead
    // name a scalar, a register aggregate, or the result of a previous load.
    addressable_values: [bool; 8],
    pub equality_tails: Vec<(u64, Id)>,
    pub current_tails: Vec<u64>,
    pub shared_pair: Option<Box<[(i32, String); 2]>>,
    pub calls: HashMap<u64, usize>,
    // This evidence survives argument refinement. Uses, phis and consumed
    // values, on the other hand, must still be checked at the match site.
    pub(crate) has_registered_static: bool,
    pub shared_refs: HashMap<u64, shared_refs::Borrows>,
    pub(crate) register_operators: HashMap<u64, &'static str>,
    pub(crate) conversions: HashMap<u64, Option<usize>>,
    pub(crate) aggregate_operators: HashMap<u64, (i32, &'static str)>,
    pub(crate) static_accessors: HashMap<u64, usize>,
    pub(crate) field_getters: HashMap<u64, (String, usize)>,
    pub(crate) predicates: HashMap<u64, shared_refs::Predicate>,
    pub(crate) shared_results: HashMap<u64, shared_refs::ResultCall>,
    // Open MethodInfo loads have variable arity. Keep them separate from
    // the four-ID class-context tuples consumed by list projection.
    pub(crate) open_reads: Vec<Id>,
    pub open_allocations: HashMap<u64, u64>,
    pub open_calls: HashMap<u64, invoker::Dispatch>,
    pub invokers: HashMap<u64, invoker::Invocation>,
    pub invoker_reads: HashMap<Id, Id>,
    // Exact reference-arm load PC, joined argv value and type parameter.
    pub(crate) invoker_arguments: HashMap<u64, (Id, String)>,
    context_classes: HashMap<Id, crate::layout::ContextClass>,
    tail_restores: std::collections::HashSet<u64>,
    dispatch_reads: HashMap<u64, (Id, Id)>,
    pub runtime_invoke: Option<(u64, i32, bool)>,
    delegate_inputs: HashMap<u64, [Id; 3]>,
    pub embedded_args: HashMap<u64, bool>,
    embedded_receivers: HashMap<Id, (usize, Field)>,
    pub buffered_delegates: HashMap<u64, delegate::Buffered>,
    pub delegate_receivers: HashMap<u64, Id>,
    pub checked_receivers: HashMap<u64, i32>,
    pub static_owners: HashMap<u64, i32>,
    pub forwarded_interfaces: HashMap<u64, Option<i32>>,
    pub auto_pairs: std::collections::HashSet<u64>,
    pub indirect_values: HashMap<u64, Indirect>,
    vector_results: HashMap<u64, i32>,
    pub specialized: HashMap<u64, (crate::metadata::MethodDef<'static>, String)>,
}
fn op_id(s: &Step, n: usize) -> Option<Id> {
    s.read(reg(s.ins.operands.get(n)?)?)
}
fn literal(s: &str) -> Option<i64> {
    match s.strip_prefix("#0x") {
        Some(hex) => i64::from_str_radix(hex, 16).ok(),
        None => s.strip_prefix('#')?.parse().ok(),
    }
}
impl Analysis {
    pub fn root(&self, id: Id) -> Id {
        self.copies.get(&id).copied().unwrap_or(id)
    }
    fn origin(&self, id: Id) -> Origin {
        let id = self.root(id);
        self.addresses
            .get(&id)
            .copied()
            .unwrap_or_else(|| Origin::plain(id))
    }
    // The transfer and writeback use the old SSA base. Constrained
    // unpredictable register overlap cannot establish either address.
    fn writeback(&self, s: &Step) -> Option<(Id, Origin)> {
        let mem = s.ins.memory.as_ref()?;
        if !mem.writeback || mem.index.is_some() || !matches!(s.ins.op, Op::Load | Op::Store) {
            return None;
        }
        let base = reg(&mem.base).filter(|&r| r < SP)?;
        let (_, count) = stack::layout(&s.ins)?;
        if s.ins
            .operands
            .get(..count)?
            .iter()
            .any(|r| reg(r) == Some(base))
        {
            return None;
        }
        Some((
            s.written(base)?,
            self.origin(s.read(base)?).plus(mem.offset)?,
        ))
    }
    /// Effective byte offset from the incoming receiver. An indexed
    /// address is insufficient evidence for a fixed field initializer.
    pub(crate) fn receiver_offset(&self, s: &Step) -> Option<i64> {
        let (root, offset) = self.fixed_location(s)?;
        (root == 0).then_some(offset)
    }
    pub(crate) fn fixed_location(&self, s: &Step) -> Option<(Id, i64)> {
        let a = self.memory(s, 0, 1)?;
        a.index.is_none().then_some((a.root, a.offset))
    }
    fn memory(&self, s: &Step, n: usize, bytes: i64) -> Option<Origin> {
        let mem = s.ins.memory.as_ref()?;
        if mem.writeback {
            self.writeback(s)?;
        }
        let base = s.read(reg(&mem.base)?)?;
        let offset = if mem.post_index { 0 } else { mem.offset };
        let mut a = self.origin(base).plus(offset)?.lane(bytes, n)?.address;
        if let Some(r) = mem.index.as_deref() {
            a = a.indexed(
                self.root(s.read(reg(r)?)?),
                mem.shift,
                mem.extend.as_deref(),
            )?;
            if bytes == 8
                && n == 0
                && a.offset == 0
                && matches!(a.index, Some((_, 3, None)))
                && let Some(&CheckedIndex::Unbiased(counter)) =
                    self.guarded_subscripts.get(&s.ins.pc)
            {
                a.offset = 32;
                a.index = Some((counter, 3, None));
            }
        }
        Some(a)
    }
    // An array store and its card mark can compute the element address
    // independently, adding the header before or after the scaled index.
    // Require the very same SSA root, index, extension and byte offset.
    pub(crate) fn indexed_element_address(&self, store: &Step, slot: Id) -> bool {
        let Some(a) = self.memory(store, 0, 8) else {
            return false;
        };
        let b = self.origin(slot);
        matches!(a.index, Some((_, 3, _))) && a == b
    }

    fn track(&mut self, g: &Graph) {
        // A large field can exceed the immediate displacement of LDRB
        // or STRB. Remember only MOVZ definitions actually used as indices.
        // Register reuse or a phi changes the SSA id and defeats the proof.
        let mut movz = [None; 31];
        for s in &g.steps {
            let ops = &s.ins.operands;
            let word = s.ins.word;
            self.has_float_pair |= static_value::float_pair(word);
            if word & 0x7f80_0000 == 0x5280_0000 && s.ins.mnemonic == "movz" {
                let rd = (word & 31) as u8;
                if rd < 31
                    && let Some(id) = s.written(rd)
                {
                    let shift = ((word >> 21) & 3) * 16;
                    movz[rd as usize] = Some((id, u64::from((word >> 5) & 65535) << shift));
                }
            } else if s.ins.mnemonic == "csel" {
                // Both sources are the exact MOVZ definitions read by this
                // select. Restrict to positive Int32 displacements: W/X and
                // all index extensions then denote the same byte offset.
                let constant = |n: usize| -> Option<i32> {
                    let r = reg(ops.get(n)?)?;
                    let (id, bits) = (*movz.get(r as usize)?)?;
                    (s.read(r) == Some(id)).then_some(i32::try_from(bits).ok()?)
                };
                if let (Some(first), Some(second), Some(out)) =
                    (constant(1), constant(2), s.written((word & 31) as u8))
                    && first != second
                {
                    self.selected_offsets.insert(out, [first, second]);
                }
            } else if let Some(mem) = &s.ins.memory
                && let Some(r) = mem.index.as_deref().and_then(reg)
                && let Some(&Some((id, value))) = movz.get(r as usize)
                && s.read(r) == Some(id)
            {
                self.indexed_constants.insert(id, value);
            }
            if let Some((dst, updated)) = self.writeback(s) {
                self.addresses.insert(dst, updated);
            }
            if matches!(s.ins.mnemonic.as_str(), "scvtf" | "ucvtf")
                && ops.len() == 2
                && let Some(id) = op_id(s, 1)
                && g.uses[id as usize] == 1
                && ops[1].starts_with(['s', 'd'])
            {
                self.integer_conversions.insert(
                    id,
                    (
                        s.ins.mnemonic == "scvtf",
                        if ops[1].starts_with('s') { 4 } else { 8 },
                    ),
                );
            }
            if s.ins.op == Op::Load
                && let Some((8, count)) = stack::layout(&s.ins)
            {
                for n in 0..count {
                    if let Some(dst) = ops
                        .get(n)
                        .filter(|r| r.starts_with('x'))
                        .and_then(|v| reg(v))
                        .and_then(|r| s.written(r))
                        && let Some(addr) = self.memory(s, n, 8)
                    {
                        self.loads.insert(dst, addr);
                    }
                }
            }
            let Some(dst) = ops
                .first()
                .filter(|r| r.starts_with('x'))
                .and_then(|v| reg(v))
                .and_then(|r| s.written(r))
            else {
                continue;
            };
            let Some(base) = op_id(s, 1) else { continue };
            if s.ins.mnemonic == "mov" && ops[1].starts_with('x') {
                self.copies.insert(dst, self.root(base));
            } else if matches!(s.ins.mnemonic.as_str(), "add" | "sub") && ops.len() >= 3 {
                let a = self.origin(base);
                let m = ops.get(3).map(|v| v.as_str());
                let scale = m
                    .and_then(|v| v.split_once(' '))
                    .and_then(|(_, v)| literal(v))
                    .unwrap_or(0);
                let addr = if let Some(n) = literal(&ops[2])
                    && (0..24).contains(&scale)
                {
                    a.plus(if s.ins.mnemonic == "add" {
                        n << scale
                    } else {
                        -(n << scale)
                    })
                } else if s.ins.mnemonic == "add"
                    && let Some(index) = op_id(s, 2)
                {
                    a.indexed(
                        self.root(index),
                        scale as u8,
                        m.and_then(|v| v.split_whitespace().next()),
                    )
                } else {
                    None
                };
                if let Some(a) = addr {
                    self.addresses.insert(dst, a);
                }
            }
        }
    }
    pub fn ty(&self, id: Id) -> Option<i32> {
        match self.tags[id as usize] {
            Tag::Value(t) => Some(t),
            _ => None,
        }
    }
    pub fn class(&self, id: Id) -> Option<i32> {
        match self.tags[id as usize] {
            Tag::Class(t) => Some(t),
            _ => None,
        }
    }
    pub(crate) fn shared_variable(&self, m: &Model<'_>, t: TypeInfo) -> bool {
        t.kind == 0x13
            && !t.by_ref
            && self.shared_fields.iter().any(|f| {
                m.info(f.ty as u32)
                    .is_some_and(|i| i.kind == t.kind && i.data == t.data)
            })
    }

    // Resolve a displacement only when its defining MOVZ is still the
    // actual SSA index. Preserve the extension before scaling, including
    // sign extension of a W index, and refuse wrapping address arithmetic.
    fn member_offset(&self, m: &Model<'_>, info: TypeInfo, a: Origin) -> Option<i64> {
        let Some((index, shift, extend)) = a.index else {
            return Some(a.offset);
        };
        if !reference(m, info) || shift > 4 {
            return None;
        }
        let bits = *self.indexed_constants.get(&index)?;
        let index = match extend {
            Some(true) => i64::from(bits as i32),
            Some(false) => i64::from(bits as u32),
            None => bits as i64,
        };
        a.offset.checked_add(index.checked_mul(1i64 << shift)?)
    }

    pub(crate) fn inferred_vector(&self, id: Id) -> bool {
        matches!(self.tags[id as usize], Tag::Vector(_))
    }
    pub(crate) fn array_element_address(&self, m: &Model<'_>, id: Id) -> Option<u64> {
        match self.tags[id as usize] {
            Tag::Value(t) => {
                let info = m.info(t as u32)?;
                (info.kind == 0x1d && !info.by_ref).then_some(info.data)
            }
            Tag::Vector(elem) => m.native.type_address(elem as u32),
            _ => None,
        }
    }
    fn array_access(
        &self,
        m: &Model<'_>,
        a: Origin,
        bytes: i64,
        load: bool,
        address: u64,
    ) -> Option<Access> {
        if a.offset == 24 && a.index.is_none() && load && matches!(bytes, 4 | 8) {
            return Some(Access::Length(a.root));
        }
        let elem = m.native.type_at(address)?;
        let mut a = a;
        if a.offset == 0
            && bytes == 8
            && let Some((cursor, scale, None)) = a.index
            && let Some(&counter) = self.offsets.get(&(cursor, scale))
            && reference(m, elem)
            && crate::layout::closed_element(m, elem)
        {
            a.offset = 32;
            a.index = Some((counter, 3, None));
        }
        if a.offset < 32 {
            return None;
        }
        let stride = width(m, elem)?;
        if load && matches!(bytes, 4 | 8) && stride > bytes && matches!(elem.kind, 0x11 | 0x15) {
            return elements::record_slot(m, address, elem, a, stride, bytes);
        }
        if stride != bytes || (a.offset - 32) % bytes != 0 {
            return None;
        }
        if let Some((_, scale, _)) = a.index
            && 1i64.checked_shl(scale.into())? != bytes
        {
            return None;
        }
        let element = crate::layout::array_element(m, address, elem);
        Some(Access::Index {
            base: a.root,
            subscript: a.index.map(|v| v.0),
            extend: a.index.and_then(|v| v.2),
            delta: (a.offset - 32) / bytes,
            element,
            member: None,
        })
    }
    fn classify(&self, m: &Model<'_>, a: Origin, bytes: i64, load: bool) -> Option<Access> {
        match self.tags[a.root as usize] {
            Tag::Vector(elem) => {
                self.array_access(m, a, bytes, load, m.native.type_address(elem as u32)?)
            }
            Tag::Statics(t) if a.index.is_none() => {
                Some(Access::Static(t, field(m, t, a.offset, bytes, true)?))
            }
            Tag::Value(t) => {
                let info = m.info(t as u32)?;
                if info.kind == 0x1d && !info.by_ref {
                    self.array_access(m, a, bytes, load, info.data)
                } else if !info.by_ref {
                    if load
                        && a.offset == 0
                        && let Some((index, 0, _)) = a.index
                        && let Some(&[x, y]) = self.selected_offsets.get(&index)
                        && reference(m, info)
                        && !self.spilled_values.contains(&a.root)
                    {
                        let first = field(m, t, i64::from(x), bytes, false)?;
                        let second = field(m, t, i64::from(y), bytes, false)?;
                        let ty = m.info(first.ty as u32)?;
                        if first.ty == second.ty
                            && first.number != second.number
                            && !ty.by_ref
                            && (reference(m, ty) || matches!(ty.kind, 8..=13))
                        {
                            return Some(Access::Selected {
                                root: a.root,
                                offset: index,
                                first,
                                second,
                            });
                        }
                        return None;
                    }
                    let offset = self.member_offset(m, info, a)?;
                    if let Some(f) = field(m, t, offset, bytes, false).or_else(|| {
                        // An open class can have a proven invariant prefix even when
                        // another member depends on an unknown type argument.
                        crate::layout::generic_reference_field(m, t, offset).filter(|f| {
                            f.width == bytes
                                && (load
                                    || m.info(f.ty as u32)
                                        .is_some_and(|t| t.attributes & 0x20 == 0))
                        })
                    }) {
                        return Some(Access::Member(a.root, f));
                    }
                    if load
                        && bytes == 8
                        && info.kind == 0x15
                        && !self.spilled_values.contains(&a.root)
                        && let Some(f) = crate::layout::array_field(m, t, offset)
                    {
                        return Some(Access::VectorField(a.root, f));
                    }
                    if a.root == 0
                        && let Some(&f) = self
                            .shared_fields
                            .iter()
                            .find(|f| f.offset == offset && f.width == bytes)
                        && (load || m.info(f.ty as u32)?.attributes & 0x20 == 0)
                    {
                        return Some(Access::Member(0, f));
                    }
                    nested::member(
                        m,
                        a.root,
                        t,
                        offset,
                        bytes,
                        load,
                        self.addressable_values
                            .get(a.root as usize)
                            .copied()
                            .unwrap_or(false),
                    )
                } else {
                    None
                }
            }
            _ => None,
        }
    }
    /// Interlocked<T> must take a real writable field, never a dynamic
    /// receiver, a boxed copy or an inherited field hidden by name.
    pub(crate) fn atomic_field(
        &self,
        m: &Model<'_>,
        addr: Id,
        method: usize,
    ) -> Option<(Access, i32)> {
        let owner = m.md.methods.get(method)?;
        let d = m.md.types.get(owner.declaring_type as usize)?;
        let access = self.classify(m, self.origin(addr), 8, false)?;
        let f = match access {
            Access::Member(0, f) if owner.flags & 16 == 0 && d.bitfield & 1 == 0 => f,
            Access::Static(t, f) if t == d.byval_type => f,
            _ => return None,
        };
        let num = u32::try_from(f.number).ok()?;
        if num.checked_sub(d.field_start)? >= d.field_count {
            return None;
        }
        let declared = m.info(m.md.fields.get(f.number)?.type_index as u32)?;
        let t = m.info(f.ty as u32)?;
        if declared.attributes & 0x60 != 0
            || !reference(m, t)
            || !crate::layout::closed_element(m, t)
        {
            return None;
        }
        Some((self.reference_access(m, addr, t)?, f.ty))
    }
    /// An address of a field is a managed lvalue only if both its extent
    /// and its element type match. Width alone would confuse int and float.
    pub fn reference_access(&self, m: &Model<'_>, id: Id, mut element: TypeInfo) -> Option<Access> {
        element.by_ref = false;
        let address = self.origin(id);
        let bytes = width(m, element)?;
        let access = self.classify(m, address, bytes, false)?;
        let actual = match access {
            Access::Member(_, f) | Access::Nested(_, _, f) | Access::Static(_, f) => {
                // Readonly belongs to the field declaration, not to the
                // type argument substituted for an open field.
                let declared = m.md.fields.get(f.number)?.type_index;
                if m.info(declared as u32)?.attributes & 0x20 != 0 {
                    return None;
                }
                m.info(f.ty as u32)?
            }
            Access::Index { base, .. } => m.native.type_at(m.info(self.ty(base)? as u32)?.data)?,
            Access::Selected { .. } | Access::VectorField(..) | Access::Length(_) => return None,
        };
        (!actual.by_ref && element.kind == actual.kind && element.data == actual.data)
            .then_some(access)
    }

    // GPR bits can initialize an array element without converting its
    // numeric value. Keep this separate from load and argument typing.
    pub(crate) fn float_array_store(
        &self,
        m: &Model<'_>,
        s: &Step,
        n: usize,
        bytes: i64,
    ) -> Option<Access> {
        if s.ins.op != Op::Store || !s.ins.operands.get(n)?.starts_with(['w', 'x']) {
            return None;
        }
        let a = self.memory(s, n, bytes)?;
        let info = m.info(self.ty(a.root)? as u32)?;
        if info.kind != 0x1d || info.by_ref {
            return None;
        }
        let element = m.native.type_at(info.data)?;
        if element.by_ref || !matches!((element.kind, bytes), (12, 4) | (13, 8)) {
            return None;
        }
        let index = self.classify(m, a, bytes, false)?;
        matches!(index, Access::Index { .. }).then_some(index)
    }

    // Array lengths are nonnegative in both the managed Int32 and Int64
    // views. A same-width SCVTF or UCVTF reads those integer bits even when
    // the load targets S/D. Require the original SSA definition and its
    // sole use so arithmetic, bitcasts and wider lane reads stay opaque.
    fn converted_length(&self, s: &Step, n: usize, bytes: i64) -> bool {
        if s.ins.op != Op::Load {
            return false;
        }
        let Some(operand) = s.ins.operands.get(n) else {
            return false;
        };
        if !matches!(
            (operand.as_bytes().first(), bytes),
            (Some(b's'), 4) | (Some(b'd'), 8)
        ) {
            return false;
        }
        reg(operand)
            .and_then(|r| s.written(r))
            .and_then(|id| self.integer_conversions.get(&id))
            .is_some_and(|&(_, size)| size == bytes)
    }

    pub fn access(&self, m: &Model<'_>, s: &Step, n: usize, bytes: i64) -> Option<Access> {
        if n == 0
            && bytes == 4
            && s.ins.op == Op::Load
            && let Some(&CheckedIndex::Last { base, length }) =
                self.guarded_subscripts.get(&s.ins.pc)
        {
            let base = self.root(base);
            let addr = self.array_element_address(m, base)?;
            let elem = m.native.type_at(addr)?;
            if !elem.by_ref && matches!(elem.kind, 8 | 9) {
                return Some(Access::Index {
                    base,
                    subscript: Some(length),
                    extend: Some(true),
                    delta: -1,
                    element: crate::layout::array_element(m, addr, elem),
                    member: None,
                });
            }
        }
        if !self.embedded_receivers.is_empty()
            && bytes == 8
            && n == 0
            && s.ins.op == Op::Load
            && let Some(id) = s.written(reg(s.ins.operands.first()?)?)
            && let Some(&(outer, f)) = self.embedded_receivers.get(&id)
        {
            return Some(Access::Nested(0, outer, f));
        }
        let a = self.memory(s, n, bytes)?;
        let load = s.ins.op == Op::Load;
        let access = self.classify(m, a, bytes, load)?;
        let operand = s.ins.operands.get(n)?;
        let fp = operand.starts_with(['s', 'd', 'q', 'v']);
        let info = match access {
            Access::Selected { first: f, .. }
            | Access::Member(_, f)
            | Access::Nested(_, _, f)
            | Access::Static(_, f) => m.info(f.ty as u32)?,
            Access::Index {
                member: Some(_),
                element: Some(ty),
                ..
            } => m.info(ty as u32)?,
            Access::Index { base, .. } => m.native.type_at(self.array_element_address(m, base)?)?,
            Access::VectorField(..) => return (load && operand.starts_with('x')).then_some(access),
            Access::Length(_) => {
                return (!fp || self.converted_length(s, n, bytes)).then_some(access);
            }
        };
        // A nested enum retains its managed identity. The instruction
        // must use its physical bank, width and extension semantics.
        let info = if info.kind == 0x11
            && load
            && bytes == 4
            && let Access::Nested(_, _, f) = access
        {
            m.info(enum_storage(m, f.ty)? as u32)?
        } else {
            info
        };
        // Register transfers across banks are bit reinterpretations, not
        // assignments of the declared managed type. Do not invent a cast.
        if fp != (!info.by_ref && matches!(info.kind, 12 | 13)) {
            // A GPR can initialize an FP field using its exact IEEE bits.
            // The emitter must do the conversion for those stores.
            // A single SCVTF/UCVTF consumer reads the integer bits in
            // the SIMD bank. Other consumers still require a bitcast.
            if fp
                && load
                && let Some(id) = reg(operand).and_then(|r| s.written(r))
                && let Some(&(signed, size)) = self.integer_conversions.get(&id)
                && size == bytes
                && matches!((signed, info.kind), (true, 8 | 10) | (false, 9 | 11))
            {
                return Some(access);
            }
            if load || fp || matches!(access, Access::Index { .. }) {
                return None;
            }
        }
        if load && !info.by_ref {
            let signed = matches!(
                s.ins.mnemonic.as_str(),
                "ldrsb" | "ldursb" | "ldrsh" | "ldursh" | "ldrsw" | "ldursw" | "ldpsw"
            );
            match info.kind {
                4 | 6 if !signed && matches!(access, Access::Index { .. }) => return None,
                2 | 3 | 5 | 7 | 9 if signed => return None,
                _ => {}
            }
        }
        Some(access)
    }
    /// Count uses already expressed as a symbolic metadata value or
    /// field. A class guard can account for additional phi-edge uses.
    pub fn address_use_counts(
        &self,
        g: &Graph,
        m: &Model<'_>,
        facts: &Facts,
        guard: Option<&crate::guard::Guard>,
        caller: u32,
        accounted: &mut HashMap<Id, u32>,
    ) {
        // Each edge records an address computation whose input can be
        // retired only after all uses of the output have been accounted
        // for. No phi edges or loops are traversed here.
        let mut derived = Vec::new();
        for (i, s) in g.steps.iter().enumerate() {
            if guard.is_some() && g.blocks[1].ops.contains(&i) {
                for &(_, id) in &s.inputs {
                    if facts.slots.contains_key(&id) {
                        *accounted.entry(id).or_insert(0u32) += 1;
                    }
                }
                continue;
            }
            let Some(mem) = &s.ins.memory else {
                if !facts.classes.is_empty()
                    && matches!(s.ins.mnemonic.as_str(), "mov" | "add" | "sub")
                    && let [(_, dst)] = s.outputs[..]
                    && let [(_, src)] = s.inputs[..]
                    && g.uses[dst as usize] != 0
                    && matches!(self.tags[self.origin(dst).root as usize], Tag::Statics(_))
                    && (self.copies.contains_key(&dst) || self.addresses.contains_key(&dst))
                {
                    derived.push((src, dst));
                }
                continue;
            };
            let Some(base) = reg(&mem.base) else { continue };
            let Some(id) = s.read(base) else { continue };
            if mem.index.is_some() {
                continue;
            }
            let Some((bytes, count)) = stack::layout(&s.ins) else {
                continue;
            };
            if !mem.writeback
                && facts.slots.contains_key(&id)
                && s.ins.op == Op::Load
                && count == 1
                && let Some(dst) = s
                    .ins
                    .operands
                    .first()
                    .and_then(|r| reg(r))
                    .and_then(|r| s.written(r))
                && facts.derefs.contains_key(&dst)
            {
                *accounted.entry(id).or_insert(0) += 1;
            } else if let Tag::Statics(_) = self.tags[self.origin(id).root as usize]
                && !(s.ins.op == Op::Store
                    && s.ins
                        .operands
                        .iter()
                        .take(count)
                        .any(|r| reg(r) == Some(base)))
                && (self.static_reads.contains_key(&s.ins.pc)
                    || (0..count).all(|j| {
                        matches!(self.access(m, s, j, bytes), Some(Access::Static(..)))
                            || self.static_leaf(m, s, j, bytes, caller, facts).is_some()
                    }))
            {
                if mem.writeback {
                    // The access uses the pre-update address. The updated
                    // address may still escape or feed an unbound helper.
                    if let Some((updated, _)) = self.writeback(s) {
                        derived.push((id, updated));
                    }
                } else {
                    *accounted.entry(id).or_insert(0) += 1;
                }
            }
        }
        for (src, dst) in derived.into_iter().rev() {
            if g.uses[dst as usize] == 0 || accounted.get(&dst) == Some(&g.uses[dst as usize]) {
                *accounted.entry(src).or_default() += 1;
            }
        }
    }
    fn loaded(&self, m: &Model<'_>, a: Origin, bytes: i64) -> Tag {
        use Tag::*;
        match self.tags[a.root as usize] {
            Pending => return Pending,
            Class(t)
                if bytes == 8
                    && a.index.is_none()
                    && layout(m.md.version).is_some_and(|l| l.statics == a.offset) =>
            {
                return Statics(t);
            }
            Value(t)
                if bytes == 8
                    && a.index.is_none()
                    && a.offset == 0
                    && m.info(t as u32).is_some_and(|i| reference(m, i)) =>
            {
                return Class(t);
            }
            _ => {}
        }
        match self.classify(m, a, bytes, true) {
            Some(Access::VectorField(_, f)) => Vector(f.element),
            Some(
                Access::Selected { first: f, .. }
                | Access::Member(_, f)
                | Access::Nested(_, _, f)
                | Access::Static(_, f),
            ) => Value(f.ty),
            Some(Access::Index {
                element: Some(t), ..
            }) => Value(t),
            _ => Unknown,
        }
    }
    fn solve(&mut self, g: &Graph, m: &Model<'_>, method: usize, facts: &Facts) {
        use Tag::*;
        enum Expr<'a> {
            Phi(&'a [(Option<usize>, Id)]),
            Select(Id, Id),
            Copy(Id),
            Spill(Id),
            Memory(Origin, i64),
            Alloc(Id),
            Atomic(Id),
            As(Id),
        }
        // Only a whole pointer field is a receiver. Never propagate the
        // aggregate type itself (or a packed scalar) as an object address.
        let reference_words = |ty| {
            let mut words = [None; 2];
            if m.pair_size(ty).is_some()
                && let Some(members) = fields(m, ty)
            {
                for f in members {
                    if !f.is_static
                        && f.width == 8
                        && matches!(f.offset, 16 | 24)
                        && m.info(f.ty as u32).is_some_and(|t| reference(m, t))
                    {
                        words[(f.offset as usize - 16) / 8] = Some(f.ty);
                    }
                }
            }
            words
        };
        self.tags.fill(Unknown);
        for (r, is_receiver, t) in m.abi_inputs(&m.md.methods[method]) {
            if r < SP
                && let Some(storage) = m
                    .info(t as u32)
                    .and_then(|i| crate::layout::referenced_struct(m, i))
            {
                if r < 8 && m.info(t as u32).is_some_and(|i| i.attributes & 3 == 0) {
                    self.addressable_values[r as usize] = true;
                }
                self.tags[r as usize] = Value(storage);
                continue;
            }
            if r < SP
                && (is_receiver
                    || m.info(t as u32).is_some_and(|i| {
                        reference(m, i) || i.kind == 2
                            // AAPCS64 B.4 passes large non-HFA composites by
                            // pointer to an unboxed copy. Small values use registers.
                            || (!i.by_ref && matches!(i.kind,0x11|0x15)
                                && width(m,i).is_some_and(|size|size>16) && m.hfa(t).is_none())
                    }))
            {
                if r < 8
                    && m.info(t as u32).is_some_and(|i| {
                        matches!(i.kind, 0x11 | 0x15)
                            && (is_receiver || crate::layout::indirect_size(m, i).is_some())
                    })
                {
                    self.addressable_values[r as usize] = true;
                }
                self.tags[r as usize] = Value(t)
            } else if r < 7 {
                for (i, ty) in reference_words(t).into_iter().enumerate() {
                    if let Some(ty) = ty {
                        self.tags[r as usize + i] = Value(ty);
                    }
                }
            }
        }
        let mut rules = vec![];
        for b in &g.blocks {
            for p in &b.phis {
                if let Some(&ty) = self.nullable_casts.get(&p.id) {
                    self.tags[p.id as usize] = Value(ty);
                } else if p.reg < SP {
                    rules.push((p.id, Expr::Phi(&p.args)))
                }
            }
            for s in &g.steps[b.ops.clone()] {
                if matches!(s.ins.flow, Flow::Call(_) | Flow::CallIndirect) {
                    let Some(out) = s.written(0) else { continue };
                    if let Some(&ty) = facts.resolved_classes.get(&out) {
                        self.tags[out as usize] = Class(ty);
                        continue;
                    }
                    let target = if let Flow::Call(a) = s.ins.flow {
                        m.unique(a).or_else(|| {
                            self.calls
                                .get(&s.ins.pc)
                                .copied()
                                .filter(|_| self.specialized.contains_key(&s.ins.pc))
                        })
                    } else {
                        self.calls.get(&s.ins.pc).copied()
                    };
                    if self.buffered_delegates.contains_key(&s.ins.pc) {
                        continue;
                    }
                    if let Some(id) = target {
                        if !self.vector_results.is_empty()
                            && let Some(&element) = self.vector_results.get(&s.ins.pc)
                        {
                            self.tags[out as usize] = Vector(element);
                            continue;
                        }
                        let ty = self
                            .specialized
                            .get(&s.ins.pc)
                            .map_or(m.md.methods[id].return_type, |x| x.0.return_type);
                        if m.info(ty as u32)
                            .is_some_and(|i| reference(m, i) || i.kind == 2)
                        {
                            self.tags[out as usize] = Value(ty)
                        } else {
                            for (i, ty) in reference_words(ty).into_iter().enumerate() {
                                if let (Some(ty), Some(id)) = (ty, s.written(i as u8)) {
                                    self.tags[id as usize] = Value(ty);
                                }
                            }
                        }
                    } else if let Flow::Call(t) = s.ins.flow
                        && let Some(h) = m.helpers.get(&t)
                        && matches!(
                            h.name,
                            "il2cpp_object_new"
                                | "il2cpp_array_new_specific"
                                | "il2cpp_codegen_array_new_specific_u32"
                        )
                        && let Some(src) = s.read(0)
                    {
                        if h.name == "il2cpp_object_new"
                            && let Some(&ty) = facts.joined_classes.get(&self.root(src))
                            && m.info(ty as u32)
                                .is_some_and(|t| !t.by_ref && t.kind == 0x12)
                        {
                            self.tags[out as usize] = Value(ty);
                        } else {
                            rules.push((out, Expr::Alloc(src)));
                        }
                    } else if let Flow::Call(t) = s.ins.flow
                        && m.helpers
                            .get(&t)
                            .is_some_and(|h| h.name == "il2cpp_codegen_isinst")
                        && let Some(src) = s.read(1)
                    {
                        rules.push((out, Expr::As(src)));
                    } else if let Flow::Call(t) = s.ins.flow
                        && m.helpers.get(&t) == Some(&crate::helpers::memory::CAS)
                        && let Some(addr) = s.read(0)
                    {
                        rules.push((out, Expr::Atomic(addr)));
                    }
                    continue;
                }
                if s.ins.op == Op::Load
                    && let Some((bytes, count)) = stack::layout(&s.ins)
                {
                    for n in 0..count {
                        if let Some(out) = s
                            .ins
                            .operands
                            .get(n)
                            .and_then(|v| reg(v))
                            .filter(|&r| r < SP)
                            .and_then(|r| s.written(r))
                        {
                            if let Some(&t) = facts.classes.get(&out) {
                                self.tags[out as usize] = Class(t)
                            } else if let Some(e) =
                                self.enumeration.as_ref().filter(|e| e.current == out)
                            {
                                self.tags[out as usize] = Value(e.element);
                            } else if let Some(&ty) = self.returned_references.get(&out) {
                                self.tags[out as usize] = Value(ty);
                            } else if let Some(&src) = self.reference_spills.get(&out) {
                                rules.push((out, Expr::Spill(src)))
                            } else if let Some(a) = self.memory(s, n, bytes) {
                                rules.push((out, Expr::Memory(a, bytes)))
                            }
                        }
                    }
                    continue;
                }
                if let Some(out) = s
                    .ins
                    .operands
                    .first()
                    .and_then(|v| reg(v))
                    .filter(|&r| r < SP)
                    .and_then(|r| s.written(r))
                {
                    if let Some(&src) = self.copies.get(&out) {
                        rules.push((out, Expr::Copy(src)))
                    } else if s.ins.mnemonic == "csel"
                        && s.ins.operands[0].starts_with('x')
                        && let (Some(a), Some(b)) = (op_id(s, 1), op_id(s, 2))
                    {
                        rules.push((out, Expr::Select(a, b)))
                    } else if matches!(s.ins.mnemonic.as_str(), "mov" | "movz")
                        && s.ins
                            .operands
                            .get(1)
                            .is_some_and(|a| matches!(a.as_str(), "wzr" | "xzr" | "#0x0"))
                    {
                        self.tags[out as usize] = Null
                    }
                }
            }
        }
        for (id, _) in &rules {
            self.tags[*id as usize] = Pending
        }
        // All rule outputs start Pending. A use of a later definition
        // (including a loop back edge) must see Pending in the first
        // sweep. Only these readers can be stale at the next sweep's
        // start. After the first change, process the suffix in order.
        let mut delayed = Vec::new();
        for strict in [false, true] {
            let mut done = false;
            for round in 0..16 {
                let mut changed = false;
                let mut cursor = 0;
                let mut retry = 0;
                loop {
                    if round != 0 && !changed {
                        let Some(&index) = delayed.get(retry) else {
                            break;
                        };
                        cursor = index;
                        retry += 1;
                    }
                    let Some(&(dst, ref e)) = rules.get(cursor) else {
                        break;
                    };
                    let mut pending = false;
                    let mut get = |i: Id| {
                        let t = self.tags[i as usize];
                        pending |= t == Pending;
                        t
                    };
                    let t = match *e {
                        Expr::Phi(edges) => edges
                            .iter()
                            .fold(Pending, |a, &(_, id)| merge(a, get(id), m)),
                        Expr::Select(a, b) => merge(get(a), get(b), m),
                        Expr::Copy(id) => get(id),
                        Expr::Spill(id) => match get(id) {
                            Value(t) if m.info(t as u32).is_some_and(|i| reference(m, i)) => {
                                Value(t)
                            }
                            Pending => Pending,
                            _ => Unknown,
                        },
                        Expr::As(src) => match get(src) {
                            Class(t) if m.info(t as u32).is_some_and(|i| reference(m, i)) => {
                                Value(t)
                            }
                            Pending => Pending,
                            _ => Unknown,
                        },
                        Expr::Atomic(addr) => match get(self.origin(addr).root) {
                            Pending => Pending,
                            _ => self
                                .atomic_field(m, addr, method)
                                .map_or(Unknown, |(_, ty)| Value(ty)),
                        },
                        Expr::Alloc(src) => match get(src) {
                            Class(t) => Value(t),
                            Pending => Pending,
                            _ => Unknown,
                        },
                        Expr::Memory(a, width) => self.loaded(m, a, width),
                    };
                    // A load only consults the base tag. loaded() returns
                    // Pending immediately when the base is still pending.
                    if !strict && round == 0 && (pending || t == Pending) {
                        delayed.push(cursor);
                    }
                    cursor += 1;
                    // Visibility at emission must also be checked through
                    // subsequent field reads, copies and merged receivers.
                    if !self.reference_spills.is_empty() && matches!(t, Value(_)) {
                        let via = |id| self.spilled_values.contains(&id);
                        let spilled = match *e {
                            Expr::Spill(_) => true,
                            Expr::Memory(a, _) => via(a.root),
                            Expr::Copy(id) | Expr::As(id) => via(id),
                            Expr::Phi(edges) => edges.iter().any(|&(_, id)| via(id)),
                            Expr::Select(a, b) => via(a) || via(b),
                            _ => false,
                        };
                        changed |= spilled && self.spilled_values.insert(dst);
                    }
                    let next = if strict && t == Pending { Unknown } else { t };
                    let v = &mut self.tags[dst as usize];
                    if *v != next {
                        *v = next;
                        changed = true
                    }
                }
                if !changed || delayed.is_empty() {
                    done = true;
                    break;
                }
            }
            if !done {
                for &(id, _) in &rules {
                    self.tags[id as usize] = Unknown
                }
                break;
            }
            if strict
                || delayed.is_empty()
                || !rules
                    .iter()
                    .any(|(id, _)| self.tags[*id as usize] == Pending)
            {
                break;
            }
            for &(id, _) in &rules {
                if self.tags[id as usize] == Pending {
                    self.tags[id as usize] = Unknown
                }
            }
        }
    }
    pub fn new(g: &Graph, m: &Model<'_>, method: usize, facts: &Facts) -> Self {
        let mut a = Self {
            tags: vec![Tag::Unknown; g.uses.len()],
            ..Default::default()
        };
        if let Some(first) = g.blocks.first() {
            a.shared_fields =
                crate::layout::shared_fields(m, method, first.start).unwrap_or_default();
        }
        a.track(g);
        a.track_offsets(g);
        a.guarded_subscripts = crate::semantic::array::cursor::checked_subscripts(g);
        a.has_registered_static = facts.fixed_specs.iter().any(|id| {
            facts
                .specs
                .get(id)
                .is_some_and(|&spec| m.registered_static(spec).is_some())
        });
        if a.has_registered_static {
            a.bind_static_copies(g, m, facts);
        }
        a.constructed_results(g, m, facts);
        if g.steps.iter().any(|s| s.ins.flow == Flow::CallIndirect) {
            a.returned_references = stack::returned_references(g, m);
            a.reference_spills = stack::reference_spills(g, m, |_| false);
        }
        a.solve(g, m, method, facts);
        if let Some(e) = a.enumeration(g, m, facts) {
            a.enumeration = Some(e);
            a.solve(g, m, method, facts);
        }
        if a.bind_nullable_casts(g, m, facts, method) {
            a.solve(g, m, method, facts);
        }
        a.bind_calls(g, m, facts, method);
        a.runtime_invoke = a.runtime_trampoline(g, m, method);
        a.bind_reference_copies(g, m, facts);
        a.bind_context_methods(g, m, facts);
        a.bind_invokers(g, m, method);
        a.bind_static_accessors(g, m, method);
        a.track_static_joins(g, m, facts);
        a.dimensions = crate::semantic::array::dimensions::Dimensions::build(g, m, &a);
        a
    }
}

#[cfg(test)]
mod length_tests {
    use super::*;

    fn converted(words: &[u32], bytes: i64) -> bool {
        let data = words
            .iter()
            .copied()
            .chain([0xd65f03c0])
            .flat_map(u32::to_le_bytes)
            .collect::<Vec<_>>();
        let g = Graph::build(0x1000, &data, |_| 0, 1 << 32).unwrap();
        let mut a = Analysis::default();
        a.track(&g);
        a.converted_length(&g.steps[0], 0, bytes)
    }

    const LOAD_S: u32 = 0xbd401902; // ldr s2, [x8, #24]
    const LOAD_D: u32 = 0xfd400d02; // ldr d2, [x8, #24]
    const SIGNED: u32 = 0x5e21d840; // scvtf s0, s2
    const UNSIGNED: u32 = 0x7e21d840; // ucvtf s0, s2

    #[test]
    fn scalar_length_conversion_observes_only_the_matching_integer_lane() {
        assert!(converted(&[LOAD_S, SIGNED], 4));
        assert!(converted(&[LOAD_S, UNSIGNED], 4));
        assert!(converted(&[LOAD_D, SIGNED | 1 << 22], 8));
        assert!(converted(&[LOAD_D, UNSIGNED | 1 << 22], 8));
        assert!(!converted(&[LOAD_S, SIGNED | 1 << 22], 4));
        assert!(!converted(&[LOAD_D, UNSIGNED], 8));
        assert!(!converted(&[LOAD_S, SIGNED], 8));
    }

    #[test]
    fn scalar_length_conversion_requires_one_consumer_of_this_definition() {
        assert!(!converted(&[LOAD_S, 0x1e222840], 4)); // fadd s0, s2, s2
        assert!(!converted(&[LOAD_S, SIGNED | 1, UNSIGNED], 4));
        assert!(!converted(&[LOAD_S, LOAD_S, SIGNED], 4));
        assert!(!converted(&[LOAD_S, SIGNED ^ 32], 4));
        assert!(!converted(&[LOAD_S, 0x1e220040], 4)); // scvtf s0, w2
    }
}

#[cfg(test)]
mod choice_tests {
    use super::*;
    #[test]
    fn selected_field_displacements_are_tied_to_ssa_inputs() {
        let check = |second, select, gap| {
            let words = [0x52800408, second, select, gap, 0xf8686a74, 0xd65f03c0];
            let data = words
                .into_iter()
                .flat_map(u32::to_le_bytes)
                .collect::<Vec<_>>();
            let g = Graph::build(0x1000, &data, |_| 0, 1 << 20).unwrap();
            let mut a = Analysis::default();
            a.track(&g);
            let index = a.memory(&g.steps[4], 0, 8).unwrap().index.unwrap().0;
            a.selected_offsets.get(&index).copied()
        };
        const SELECT: u32 = 0x9A881128;
        const NOP: u32 = 0xd503201f;
        assert_eq!(check(0x52800609, SELECT, NOP), Some([48, 32]));
        assert_eq!(check(0x52800609, SELECT, 0xaa0303e8), None);
        assert_eq!(check(0xaa0303e9, SELECT, NOP), None);
        assert_eq!(check(0x52800609, SELECT | 0x400, NOP), None);
        assert_eq!(check(0xd2e00029, SELECT, NOP), None);
    }
}
