//! Propagate types on SSA identities before rendering. A disagreement at
//! a join kills the fact. No inference depends on emitted variable names.
mod generic;
use crate::{
    arm64::{Flow, Op},
    graph::{Graph, Id, SP, Step, reg},
    model::Model,
    native::TypeInfo,
    stack,
    usage::Facts,
};
use std::collections::HashMap;

// IL2CPP arm64 compiled_layouts in the Khymics Unity profiles. Only use
// offsets common to all profiles of each listed metadata version.
#[derive(Clone, Copy)]
struct Layout {
    statics: i64,
    vtable: i64,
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
fn width(m: &Model<'_>, t: TypeInfo) -> Option<i64> {
    if reference(m, t) || t.by_ref {
        return Some(8);
    }
    Some(match t.kind {
        2 | 4 | 5 => 1,
        3 | 6 | 7 => 2,
        8 | 9 | 12 => 4,
        10 | 11 | 13 | 0xf | 0x10 | 0x18 | 0x19 => 8,
        0x11 | 0x15 => m.boxed_size(t.definition?)?.checked_sub(16)? as i64,
        _ => return None,
    })
}

fn fields<'a>(m: &'a Model<'_>, class: u32) -> Option<&'a [Field]> {
    let d = m.md.types.get(class as usize)?;
    Some(m.fields.get(class as usize)?.get_or_init(|| {
        (0..d.field_count)
            .filter_map(|i| {
                let number = (d.field_start + i) as usize;
                let ty = m.md.fields.get(number)?.type_index;
                let info = m.info(ty as u32)?;
                if info.attributes & 0x40 != 0 {
                    return None;
                }
                let offset = i64::from(m.native.field_offset(class, i)?);
                if offset < 0 {
                    return None;
                }
                Some(Field {
                    number,
                    ty,
                    offset,
                    is_static: info.attributes & 0x10 != 0,
                    width: width(m, info).unwrap_or(0),
                })
            })
            .collect()
    }))
}

fn field(m: &Model<'_>, ty: i32, mut offset: i64, bytes: i64, static_: bool) -> Option<Field> {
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
        let mut matches = fields(m, class)?
            .iter()
            .filter(|f| f.is_static == static_ && f.offset == offset);
        if let Some(f) = matches.next() {
            return (matches.next().is_none() && f.width == bytes).then_some(*f);
        }
        if static_ || d.bitfield & 1 != 0 {
            return None;
        }
        class = m.info(d.parent_type as u32)?.definition?;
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
    Class(i32),
    Statics(i32),
}
fn merge(a: Tag, b: Tag, m: &Model<'_>) -> Tag {
    use Tag::*;
    match (a, b) {
        (Pending, x) | (x, Pending) => x,
        (a, b) if a == b => a,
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
    Static(i32, Field),
    Length(Id),
    Index {
        base: Id,
        subscript: Option<Id>,
        extend: Option<bool>,
        delta: i64,
        element: Option<i32>,
    },
}
#[derive(Debug, Clone, Copy)]
struct Origin {
    root: Id,
    offset: i64,
    index: Option<(Id, u8, Option<bool>)>,
}
impl Origin {
    fn plain(root: Id) -> Self {
        Self {
            root,
            offset: 0,
            index: None,
        }
    }
    fn plus(mut self, off: i64) -> Option<Self> {
        self.offset = self.offset.checked_add(off)?;
        Some(self)
    }
    fn indexed(mut self, id: Id, shift: u8, extend: Option<&str>) -> Option<Self> {
        if self.index.is_some() {
            return None;
        }
        let ext = match extend {
            Some("sxtw") => Some(true),
            Some("uxtw") => Some(false),
            None | Some("lsl") | Some("sxtx") | Some("uxtx") => None,
            _ => return None,
        };
        self.index = Some((id, shift, ext));
        Some(self)
    }
}
#[derive(Default)]
pub(crate) struct Analysis {
    tags: Vec<Tag>,
    copies: HashMap<Id, Id>,
    addresses: HashMap<Id, Origin>,
    loads: HashMap<Id, Origin>,
    pub calls: HashMap<u64, usize>,
    pub specialized: HashMap<u64, (crate::metadata::MethodDef, String)>,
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
    fn memory(&self, s: &Step, n: usize, bytes: i64) -> Option<Origin> {
        let mem = s.ins.memory.as_ref()?;
        if mem.writeback {
            return None;
        }
        let base = s.read(reg(&mem.base)?)?;
        let mut a = self.origin(base).plus(mem.offset + bytes * n as i64)?;
        if let Some(r) = mem.index.as_deref() {
            a = a.indexed(
                self.root(s.read(reg(r)?)?),
                mem.shift,
                mem.extend.as_deref(),
            )?;
        }
        Some(a)
    }
    fn track(&mut self, g: &Graph) {
        for s in &g.steps {
            let ops = &s.ins.operands;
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
    fn classify(&self, m: &Model<'_>, a: Origin, bytes: i64, load: bool) -> Option<Access> {
        match self.tags[a.root as usize] {
            Tag::Statics(t) if a.index.is_none() => {
                Some(Access::Static(t, field(m, t, a.offset, bytes, true)?))
            }
            Tag::Value(t) => {
                let info = m.info(t as u32)?;
                if info.kind == 0x1d && !info.by_ref {
                    if a.offset == 24 && a.index.is_none() && load && matches!(bytes, 4 | 8) {
                        return Some(Access::Length(a.root));
                    }
                    let elem = m.native.type_at(info.data)?;
                    if a.offset < 32 || width(m, elem)? != bytes || (a.offset - 32) % bytes != 0 {
                        return None;
                    }
                    if let Some((_, scale, _)) = a.index
                        && 1i64.checked_shl(scale.into())? != bytes
                    {
                        return None;
                    }
                    let element = elem
                        .definition
                        .and_then(|d| m.md.types.get(d as usize))
                        .map(|d| d.byval_type);
                    Some(Access::Index {
                        base: a.root,
                        subscript: a.index.map(|v| v.0),
                        extend: a.index.and_then(|v| v.2),
                        delta: (a.offset - 32) / bytes,
                        element,
                    })
                } else if a.index.is_none() && !info.by_ref {
                    Some(Access::Member(a.root, field(m, t, a.offset, bytes, false)?))
                } else {
                    None
                }
            }
            _ => None,
        }
    }
    pub fn access(&self, m: &Model<'_>, s: &Step, n: usize, bytes: i64) -> Option<Access> {
        let a = self.memory(s, n, bytes)?;
        let load = s.ins.op == Op::Load;
        let access = self.classify(m, a, bytes, load)?;
        let operand = s.ins.operands.get(n)?;
        let fp = operand.starts_with(['s', 'd', 'q', 'v']);
        let info = match access {
            Access::Member(_, f) | Access::Static(_, f) => m.info(f.ty as u32)?,
            Access::Index { base, .. } => m.native.type_at(m.info(self.ty(base)? as u32)?.data)?,
            Access::Length(_) => return (!fp).then_some(access),
        };
        // Register transfers across banks are bit reinterpretations, not
        // assignments of the declared managed type. Do not invent a cast.
        if fp != (!info.by_ref && matches!(info.kind, 12 | 13)) {
            // A GPR can initialize an FP field using its exact IEEE bits.
            // The emitter must do the conversion for those stores.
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
    /// Retire address temporaries only when every use is already expressed
    /// as a symbolic metadata value or field. Aliases, phis and escaping
    /// addresses still need the explicit low-level load.
    pub fn consumed_addresses(
        &self,
        g: &Graph,
        m: &Model<'_>,
        facts: &Facts,
        guard: Option<&crate::guard::Guard>,
    ) -> std::collections::HashSet<Id> {
        let mut accounted = HashMap::new();
        for (i, s) in g.steps.iter().enumerate() {
            if guard.is_some() && g.blocks[1].ops.contains(&i) {
                for &(_, id) in &s.inputs {
                    if facts.slots.contains_key(&id) {
                        *accounted.entry(id).or_insert(0u32) += 1;
                    }
                }
                continue;
            }
            let Some(mem) = &s.ins.memory else { continue };
            let Some(base) = reg(&mem.base) else { continue };
            let Some(id) = s.read(base) else { continue };
            if mem.writeback || mem.index.is_some() {
                continue;
            }
            let Some((bytes, count)) = stack::layout(&s.ins) else {
                continue;
            };
            if facts.slots.contains_key(&id)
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
            } else if let Tag::Statics(_) = self.tags[id as usize]
                && !(s.ins.op == Op::Store
                    && s.ins
                        .operands
                        .iter()
                        .take(count)
                        .any(|r| reg(r) == Some(base)))
                && (0..count)
                    .all(|j| matches!(self.access(m, s, j, bytes), Some(Access::Static(..))))
            {
                *accounted.entry(id).or_insert(0) += 1;
            }
        }
        accounted
            .into_iter()
            .filter_map(|(id, n)| (g.uses[id as usize] == n).then_some(id))
            .collect()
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
            Some(Access::Member(_, f) | Access::Static(_, f)) => Value(f.ty),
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
            Memory(Origin, i64),
            Alloc(Id),
            As(Id),
        }
        self.tags.fill(Unknown);
        for (r, label, t) in m.params(&m.md.methods[method]) {
            if r < SP
                && (label == "this"
                    || m.info(t as u32)
                        .is_some_and(|i| reference(m, i) || i.kind == 2))
            {
                self.tags[r as usize] = Value(t)
            }
        }
        let mut rules = vec![];
        for b in &g.blocks {
            for p in &b.phis {
                if p.reg < SP {
                    rules.push((p.id, Expr::Phi(&p.args)))
                }
            }
            for s in &g.steps[b.ops.clone()] {
                if matches!(s.ins.flow, Flow::Call(_) | Flow::CallIndirect) {
                    let Some(out) = s.written(0) else { continue };
                    let target = if let Flow::Call(a) = s.ins.flow {
                        m.unique(a)
                    } else {
                        self.calls.get(&s.ins.pc).copied()
                    };
                    if let Some(id) = target {
                        let ty = self
                            .specialized
                            .get(&s.ins.pc)
                            .map_or(m.md.methods[id].return_type, |x| x.0.return_type);
                        if m.info(ty as u32)
                            .is_some_and(|i| reference(m, i) || i.kind == 2)
                        {
                            self.tags[out as usize] = Value(ty)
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
                        rules.push((out, Expr::Alloc(src)));
                    } else if let Flow::Call(t) = s.ins.flow
                        && m.helpers
                            .get(&t)
                            .is_some_and(|h| h.name == "il2cpp_codegen_isinst")
                        && let Some(src) = s.read(1)
                    {
                        rules.push((out, Expr::As(src)));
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
        // Transfer only when inputs are known. Phi can seed a loop with its
        // entry edge. Collapse unresolved cycles before a final propagation.
        for strict in [false, true] {
            let mut done = false;
            for _ in 0..16 {
                let mut changed = false;
                for &(dst, ref e) in &rules {
                    let get = |i: Id| self.tags[i as usize];
                    let t = match *e {
                        Expr::Phi(edges) => edges
                            .iter()
                            .fold(Pending, |a, &(_, id)| merge(a, get(id), m)),
                        Expr::Select(a, b) => merge(get(a), get(b), m),
                        Expr::Copy(id) => get(id),
                        Expr::As(src) => match get(src) {
                            Class(t) if m.info(t as u32).is_some_and(|i| reference(m, i)) => {
                                Value(t)
                            }
                            Pending => Pending,
                            _ => Unknown,
                        },
                        Expr::Alloc(src) => match get(src) {
                            Class(t) => Value(t),
                            Pending => Pending,
                            _ => Unknown,
                        },
                        Expr::Memory(a, width) => self.loaded(m, a, width),
                    };
                    let next = if strict && t == Pending { Unknown } else { t };
                    let v = &mut self.tags[dst as usize];
                    if *v != next {
                        *v = next;
                        changed = true
                    }
                }
                if !changed {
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
    fn virtual_method(m: &Model<'_>, ty: i32, slot: u32) -> Option<usize> {
        let info = m.info(ty as u32)?;
        let d = m.md.types.get(info.definition? as usize)?;
        let mid = if d.flags & 0x20 != 0 {
            // Interface slots are relative to the declaring interface, not
            // indices in the concrete type's dispatch array.
            let mut found = (d.method_start..d.method_start + d.method_count).filter(|&i| {
                m.md.methods
                    .get(i as usize)
                    .is_some_and(|f| u32::from(f.slot) == slot && f.flags & 0x10 == 0)
            });
            let index = found.next()?;
            if found.next().is_some() {
                return None;
            }
            index as usize
        } else {
            if slot >= d.vtable_count {
                return None;
            }
            let token = *m.md.vtable_methods.get((d.vtable_start + slot) as usize)?;
            let index = (token & 0x1fff_ffff) >> u32::from(m.md.version > 24);
            match token >> 29 {
                3 => index as usize,
                6 => m.native.method_spec(index)? as usize,
                _ => return None,
            }
        };
        let method = m.md.methods.get(mid)?;
        (method.flags & 0x50 == 0x40 && u32::from(method.slot) == slot).then_some(mid)
    }
    /// Il2Cpp's interface lookup can either return the pair directly or join
    /// an inline search. In the latter case, also require the same receiver,
    /// slot and pair stride on the fast side of the phi.
    fn interfaces(&self, g: &Graph, m: &Model<'_>) -> HashMap<Id, (Id, usize)> {
        let mut found = HashMap::new();
        let Some(layout) = layout(m.md.version) else {
            return found;
        };
        if !g.steps.iter().any(|s| s.ins.flow == Flow::CallIndirect) {
            return found;
        }
        let mut constants = HashMap::new();
        for s in &g.steps {
            let ops = &s.ins.operands;
            if matches!(s.ins.mnemonic.as_str(), "mov" | "movz")
                && ops.len() == 2
                && let Some(dst) = reg(&ops[0]).and_then(|r| s.written(r))
                && let Some(value) = match ops[1].as_str() {
                    "wzr" | "xzr" => Some(0),
                    text => literal(text).and_then(|i| u16::try_from(i).ok()),
                }
            {
                constants.insert(dst, u32::from(value));
            }
            if let Flow::Call(pc) = s.ins.flow
                && m.helpers
                    .get(&pc)
                    .is_some_and(|h| h.name == "il2cpp_codegen_get_interface_invoke_data")
                && let (Some(rx), Some(klass), Some(arg), Some(out)) =
                    (s.read(0), s.read(1), s.read(2), s.written(0))
                && let Some(t) = self.class(klass)
                && let Some(d) = m
                    .info(t as u32)
                    .and_then(|v| v.definition)
                    .and_then(|i| m.md.types.get(i as usize))
                && d.flags & 0x20 != 0
                && let Some(&slot) = constants.get(&self.root(arg))
                && let Some(id) = Self::virtual_method(m, t, slot)
            {
                found.insert(out, (self.root(rx), id));
            }
        }
        if found.is_empty() {
            return found;
        }
        for phi in g.blocks.iter().flat_map(|b| &b.phis) {
            let [(_, left), (_, right)] = phi.args[..] else {
                continue;
            };
            for (slow, fast) in [(left, right), (right, left)] {
                let Some(&(rx, mid)) = found.get(&self.root(slow)) else {
                    continue;
                };
                let a = self.origin(fast);
                if let Some((_, 4, _)) = a.index
                    && a.offset == layout.vtable + 16 * i64::from(m.md.methods[mid].slot)
                    && let Some(object) = self.loads.get(&a.root)
                    && object.offset == 0
                    && object.index.is_none()
                    && object.root == rx
                {
                    found.insert(phi.id, (rx, mid));
                    break;
                }
            }
        }
        found
    }
    fn dispatch(
        &self,
        m: &Model<'_>,
        s: &Step,
        facts: &Facts,
        interfaces: &HashMap<Id, (Id, usize)>,
    ) -> Option<usize> {
        let target = self.root(op_id(s, 0)?);
        let load = self.loads.get(&target)?;
        if load.index.is_some() {
            return None;
        }
        if load.offset == 0
            && let Some(&(rx, mid)) = interfaces.get(&load.root)
            && self.root(s.read(0)?) == rx
            && self.has_companion(m, s, *load, mid)
        {
            return Some(mid);
        }
        if load.offset == 0
            && !facts.specs.contains_key(&load.root)
            && let Some(&method) = facts.methods.get(&load.root)
        {
            // MethodInfo.methodPointer at offset zero. The hidden argument
            // must be the same MethodInfo, not just some code pointer.
            if s.read(Self::hidden(m, method)?)
                .is_some_and(|v| self.root(v) == load.root)
            {
                return Some(method);
            }
        }
        let l = layout(m.md.version)?;
        let base = self.loads.get(&load.root)?;
        if base.offset != 0 || base.index.is_some() || base.root != self.root(s.read(0)?) {
            return None;
        }
        let ty = self.ty(base.root)?;
        if !reference(m, m.info(ty as u32)?) {
            return None;
        }
        let off = load.offset.checked_sub(l.vtable)?;
        if off < 0 || off % 16 != 0 {
            return None;
        }
        let slot = u32::try_from(off / 16).ok()?;
        let method = Self::virtual_method(m, ty, slot)?;
        // Require the companion MethodInfo* from the very same slot.
        if !self.has_companion(m, s, *load, method) {
            return None;
        }
        Some(method)
    }
    fn hidden(m: &Model<'_>, mid: usize) -> Option<u8> {
        let n = (m.param_mask(m.md.methods.get(mid)?) & 255).count_ones() as u8;
        (n < 8).then_some(n)
    }
    fn has_companion(&self, m: &Model<'_>, s: &Step, a: Origin, mid: usize) -> bool {
        Self::hidden(m, mid).is_some_and(|r| {
            s.read(r)
                .and_then(|v| self.loads.get(&self.root(v)))
                .is_some_and(|b| {
                    a.root == b.root
                        && a.index == b.index
                        && a.offset.checked_add(8) == Some(b.offset)
                })
        })
    }
    pub fn new(g: &Graph, m: &Model<'_>, method: usize, facts: &Facts) -> Self {
        let mut a = Self {
            tags: vec![Tag::Unknown; g.uses.len()],
            ..Default::default()
        };
        a.track(g);
        a.solve(g, m, method, facts);
        let interfaces = a.interfaces(g, m);
        for s in &g.steps {
            if s.ins.flow == Flow::CallIndirect
                && let Some(id) = a.dispatch(m, s, facts, &interfaces)
            {
                a.calls.insert(s.ins.pc, id);
            }
        }
        a.generic_calls(g, m, facts);
        if !a.calls.is_empty() {
            a.solve(g, m, method, facts)
        }
        a
    }
}
