//! Capture the source fields at the original load, before any stores.
//! A register is just a carrier when its only use is a
//! same-width store. No floating conversion or bit reinterpretation.
use super::*;

fn ordinary(s: &Step) -> bool {
    matches!(
        s.ins.mnemonic.as_str(),
        "ldr" | "ldur" | "ldp" | "str" | "stur" | "stp"
    ) && s
        .ins
        .memory
        .as_ref()
        .is_some_and(|mem| !mem.writeback && !mem.post_index && mem.index.is_none())
}

// Equal widths do not make an enum interchangeable with an integer
// or an unrelated enum. Match both the registered identity and storage.
#[derive(Debug, PartialEq, Eq)]
pub(super) enum Piece {
    Primitive(u8),
    Enumeration(u32, u8),
}

pub(super) fn copy_kind(m: &Model<'_>, f: &Field) -> Option<Piece> {
    let t = m.info(f.ty as u32)?;
    if t.by_ref {
        return None;
    }
    match t.kind {
        3..=13 => Some(Piece::Primitive(t.kind)),
        0x11 => Some(Piece::Enumeration(t.definition?, storage(m, f, t.kind)?)),
        _ => None,
    }
}

impl Writer<'_> {
    pub(super) fn copy_members(
        &self,
        span: &Span,
        store: bool,
    ) -> Option<(Vec<String>, Vec<Piece>)> {
        if span.delta != 0 || !(2..=4).contains(&span.fields.len()) {
            return None;
        }
        let root = self.values.get(span.root as usize)?;
        if root.is_empty() || !root.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_') {
            return None;
        }
        let ty = self.model.info(self.analysis.ty(span.root)? as u32)?;
        let def = ty.definition?;
        let owner = self.model.md.types.get(def as usize)?;
        if !matches!(ty.kind, 0x11 | 0x12)
            || owner.generic_container >= 0
            || (store && owner.bitfield & 1 != 0 && root != "this")
        {
            return None;
        }
        let members = self.pieces(span)?;
        let mut kinds = Vec::new();
        for field in &span.fields {
            let info = self.model.info(field.ty as u32)?;
            if store && info.attributes & 0x20 != 0
                || info.attributes & 7 != 6 && self.model.md.methods[self.id].declaring_type != def
            {
                return None;
            }
            kinds.push(copy_kind(self.model, field)?);
        }
        Some((members.into_iter().map(|v| v.0).collect(), kinds))
    }

    pub(super) fn copy_load(
        &mut self,
        s: &Step,
        n: usize,
        bytes: i64,
        c: &mut Code,
        src: &Span,
    ) -> Option<()> {
        if !matches!(bytes, 4 | 8 | 16)
            || !ordinary(s)
            || (s.ins.mnemonic == "ldp" && s.ins.operands[0] == s.ins.operands[1])
        {
            return None;
        }
        let operand = s.ins.operands.get(n)?;
        if !operand.starts_with(['d', 'q', 'x', 'w', 's']) {
            return None;
        }
        let r = reg(operand)?;
        let id = s.written(r)?;
        if self.g.uses[id as usize] != 1 {
            return None;
        }
        let (from, kinds) = self.copy_members(src, false)?;
        // Only a direct use in the same basic block. In particular the
        // carrier cannot be reinterpreted, spilled, merged or passed on.
        for store in self.g.steps[self.at + 1..].iter().take(16) {
            if self.g.index.contains_key(&store.ins.pc) || store.ins.flow != Flow::Next {
                return None;
            }
            if store.read(r) != Some(id) {
                continue;
            }
            if !ordinary(store)
                || store.ins.op != Op::Store
                || self.stack.get(&store.ins.pc).is_some()
                || reg(&store.ins.memory.as_ref()?.base) == Some(r)
            {
                return None;
            }
            let (width, count) = crate::stack::layout(&store.ins)?;
            if width != bytes {
                return None;
            }
            let mut hits = (0..count).filter(|i| store.ins.operands[*i] == *operand);
            let lane = hits.next()?;
            if hits.next().is_some() || self.managed_access(store, lane, bytes).is_some() {
                return None;
            }
            let dst = self.analysis.span(self.model, store, lane, bytes)?;
            let (to, other) = self.copy_members(&dst, true)?;
            if kinds != other {
                return None;
            }
            let types = src
                .fields
                .iter()
                .map(|f| self.model.ty(f.ty))
                .collect::<Vec<_>>();
            let name = ident_of(r, id);
            let _ = writeln!(self.decls, "    ({}) {name};", types.join(", "));
            self.values[id as usize] = name.clone();
            c.body.push(format!("{name} = ({});", from.join(", ")));
            self.field_copies.insert(
                (store.ins.pc, lane),
                FieldCopy {
                    text: format!("({}) = {name};", to.join(", ")),
                    record: None,
                },
            );
            return Some(());
        }
        None
    }
}

/// A nested type's declaring class owns the leading type arguments. Keep
/// the declaring class in the stack reader's type, including its actual
/// arguments, even if the nested type introduces no parameters of its own.
fn record_name(m: &Model<'_>, ty: i32) -> Option<String> {
    let info = m.info(ty as u32)?;
    let d = m.md.types.get(info.definition? as usize)?;
    let args = if info.kind == 0x15 {
        crate::layout::expression(m, info)?
    } else {
        Vec::new()
    };
    let (outer, count) = if d.declaring_type < 0 {
        (d, 0)
    } else {
        let outer_id = m.info(d.declaring_type as u32)?.definition?;
        let parent = m.md.types.get(outer_id as usize)?;
        if parent.declaring_type >= 0 || d.flags & 7 != 2 {
            return None;
        }
        let n = if parent.generic_container < 0 {
            0
        } else {
            let c =
                m.md.generic_containers
                    .get(parent.generic_container as usize)?;
            if c.owner != outer_id || c.is_method {
                return None;
            }
            c.parameter_count as usize
        };
        (parent, n)
    };
    let component = |base: &str, args: &[i32]| {
        let arity = base
            .split_once('`')
            .map_or(Some(0), |(_, arity)| arity.parse::<usize>().ok())?;
        if arity != args.len() || base.is_empty() {
            return None;
        }
        let name = crate::model::bare(base);
        if args.is_empty() {
            return Some(name);
        }
        let names = args.iter().map(|&t| m.ty(t)).collect::<Vec<_>>();
        Some(format!("{name}<{}>", names.join(", ")))
    };
    let mut text = String::from("global::");
    if !outer.namespace.is_empty() {
        text.push_str(&crate::model::namespace(&outer.namespace));
        text.push('.');
    }
    if d.declaring_type >= 0 {
        text.push_str(&component(&outer.name, args.get(..count)?)?);
        text.push('.');
    }
    text.push_str(&component(&d.name, args.get(count..)?)?);
    Some(text)
}

impl Writer<'_> {
    // Register contents may be overwritten after the load. Materialize
    // each complete record at the load PC, write only at the store PC.
    fn field_record_copy(&mut self, load: &Step, store: &Step, id: Id, c: &mut Code) -> Option<()> {
        let m = self.model;
        let src = self.analysis.span(m, load, 0, 16)?;
        let dst = self.analysis.span(m, store, 0, 16)?;
        crate::semantic::aggregate::record_copy(m, &src, &dst)?;
        let mut writes = Vec::new();
        let mut reads = Vec::new();
        for (i, (a, b)) in src.fields.iter().zip(&dst.fields).enumerate() {
            let (from, ty) = self.record_member(a, false)?;
            let (to, _) = self.record_member(b, true)?;
            let name = m.closed_type(ty)?;
            let local = format!("__record{id}_{i}");
            reads.push((name, local.clone(), from));
            writes.push(format!("this.{to} = {local};"));
        }
        if self.field_copies.contains_key(&(store.ins.pc, 0)) {
            return None;
        }
        for (name, local, from) in reads {
            let _ = writeln!(self.decls, "    {name} {local};");
            c.body.push(format!("{local} = this.{from};"));
        }
        self.field_copies.insert(
            (store.ins.pc, 0),
            FieldCopy {
                text: writes.join(" "),
                record: None,
            },
        );
        Some(())
    }

    // A single Q store can also initialize a complete unboxed array
    // element. Require registered identity, exact stride and field order.
    // No reference is inferred from the vector register itself.
    fn array_record(&self, s: &Step) -> Option<(String, i32)> {
        let (base, offset) = self.analysis.fixed_location(s)?;
        let bytes = offset.checked_sub(32)?;
        if bytes < 0 || bytes % 16 != 0 {
            return None;
        }
        let index = i32::try_from(bytes / 16).ok()?;
        let m = self.model;
        let address = self.analysis.array_element_address(m, base)?;
        let ty = *m
            .type_ids
            .get_or_init(|| m.native.type_indices())
            .get(&address)?;
        let info = m.info(ty as u32)?;
        let d = m.md.types.get(info.definition? as usize)?;
        if d.flags & 7 != 1
            || d.declaring_type >= 0
            || !matches!(info.kind, 0x11 | 0x15)
            || info.by_ref
            || info.kind == 0x15
                && crate::layout::expression(m, info)?.iter().any(|&arg| {
                    !m.info(arg as u32)
                        .is_some_and(|t| matches!(t.kind, 2..=14 | 0x1c))
                })
        {
            return None;
        }
        crate::layout::reference_offset(m, ty, 16)?;
        let value = self
            .values
            .get(base as usize)
            .filter(|v| !v.is_empty() && !v.contains("Native."))?;
        let name = record_name(m, ty)?;
        Some((
            format!("(({name}[])(object){})[{index}]", guarded(value)),
            ty,
        ))
    }
    // A whole Q register may carry an aggregate without ever observing
    // its lanes. Keep the load at its original program point, even if a
    // subsequent instruction clears the field before the stack store.
    pub(in crate::emit) fn record_load(&mut self, load: &Step, c: &mut Code) -> Option<()> {
        use crate::stack::Action;
        let ins = &load.ins;
        let operand = ins.operands.first()?;
        if !operand.starts_with('q')
            || !ordinary(load)
            || self.stack.action(ins.pc, 0) != Action::Keep
        {
            return None;
        }
        let r = reg(operand)?;
        let id = load.written(r)?;
        if self.g.uses[id as usize] != 1
            || self.consumed.contains(&id)
            || self.stack.silent(id)
            || self.constants.vector_bits(id).is_some()
            || self.facts.derefs.contains_key(&id)
            || self.facts.slots.contains_key(&id)
        {
            return None;
        }
        for store in self.g.steps[self.at + 1..].iter().take(16) {
            if self.g.index.contains_key(&store.ins.pc) || store.ins.flow != Flow::Next {
                return None;
            }
            if store.read(r) != Some(id) {
                continue;
            }
            if !matches!(store.ins.mnemonic.as_str(), "str" | "stur")
                || store.ins.operands.first()? != operand
                || !ordinary(store)
                || self.stack.action(store.ins.pc, 0) != Action::Keep
            {
                return None;
            }
            let from = self.stack.get(&ins.pc);
            let to = self.stack.get(&store.ins.pc);
            let value = match (from, to) {
                (None, None) => return self.field_record_copy(load, store, id, c),
                (None, Some(_)) => {
                    let (field, _) = self.whole_record(load, 16, false)?;
                    format!("this.{field}")
                }
                (Some(offset), None) => {
                    let (destination, ty) = self
                        .whole_record(store, 16, true)
                        .map(|(field, ty)| (format!("this.{field}"), ty))
                        .or_else(|| self.array_record(store))?;
                    let name = record_name(self.model, ty)?;
                    self.field_copies.insert(
                        (store.ins.pc, 0),
                        FieldCopy {
                            text: format!("{destination} = {};", ident_of(r, id)),
                            record: Some(ty),
                        },
                    );
                    format!("Native.StackRead16<{name}>({offset})")
                }
                _ => return None,
            };
            self.assign(load, r, value, true, c);
            return Some(());
        }
        None
    }
}

impl Writer<'_> {
    // Infer the type of a frame range from the last complete typed store.
    // A GC dirty notification may intervene, never a general call. Only
    // carry type information: even here the LDP must read the stack again.
    fn frame_record(&self, load: &Step, off: i64) -> Option<i32> {
        use crate::graph::SP;
        let addr = load.ins.memory.as_ref()?;
        if addr.base != "sp" || addr.offset < 0 || off > -16 {
            return None;
        }
        let base = load.read(SP)?;
        let mut memory = load.read(MEM)?;
        let mut dirty = None;
        for i in (self.at.saturating_sub(12)..self.at).rev() {
            if self.g.index.contains_key(&self.g.steps[i + 1].ins.pc) {
                return None;
            }
            let op = &self.g.steps[i];
            if op.written(SP).is_some() {
                return None;
            }
            if let Flow::Call(target) = op.ins.flow {
                let h = self.model.helpers.get(&target)?;
                if dirty.is_some()
                    || h.name != "il2cpp_codegen_write_barrier_dirty"
                    || h.args != 1
                    || h.returns
                    || op.written(MEM)? != memory
                {
                    return None;
                }
                memory = op.read(MEM)?;
                dirty = Some(op.read(0)?);
                continue;
            }
            if op.ins.flow != Flow::Next {
                return None;
            }
            if op.written(MEM).is_none() {
                continue;
            }
            let loc = op.ins.memory.as_ref()?;
            if op.ins.mnemonic != "stp"
                || !self.plain_pair(op)
                || op.written(MEM)? != memory
                || loc.base != "sp"
                || loc.offset != addr.offset
                || op.read(SP)? != base
                || *self.stack.get(&op.ins.pc)? != off
            {
                return None;
            }
            if let Some(arg) = dirty {
                let address = self.g.steps[i + 1..self.at]
                    .iter()
                    .find(|s| s.written(0) == Some(arg))?;
                if address.ins.word & 0xffc0_03ff != 0x9100_03e0
                    || address.read(SP)? != base
                    || i64::from((address.ins.word >> 10) & 4095) != addr.offset
                {
                    return None;
                }
            }
            let &(group, 0) = self.parts.get(&op_id_for_store(op, 0)?)? else {
                return None;
            };
            if self.parts.get(&op_id_for_store(op, 1)?) != Some(&(group, 1)) {
                return None;
            }
            return Some(self.aggregates.get(&group)?.0);
        }
        None
    }

    fn plain_pair(&self, op: &Step) -> bool {
        ordinary(op)
            && crate::stack::layout(&op.ins) == Some((8, 2))
            && (0..2).all(|n| {
                op.ins.operands[n].starts_with('x')
                    && self.stack.action(op.ins.pc, n) == crate::stack::Action::Keep
            })
    }

    // Preserve the two memory operations at their original positions.
    // Each X register must be used once, in the same lane of a single STP.
    pub(in crate::emit) fn paired_transfer(
        &mut self,
        load: &Step,
        rest: &[Step],
        c: &mut Code,
    ) -> Option<()> {
        if !self.plain_pair(load) {
            return None;
        }
        let lane = |n: usize| {
            let r = reg(load.ins.operands.get(n)?)?;
            let id = load.written(r)?;
            (self.g.uses[id as usize] == 1
                && !self.stack.silent(id)
                && !self.consumed.contains(&id)
                && !self.facts.derefs.contains_key(&id)
                && !self.facts.slots.contains_key(&id))
            .then_some((r, id))
        };
        let (first, lo) = lane(0)?;
        let (second, hi) = lane(1)?;
        if first == second {
            return None;
        }
        let store = rest.iter().take(12).find(|s| {
            s.ins.flow != Flow::Next || s.read(first) == Some(lo) || s.read(second) == Some(hi)
        })?;
        if store.ins.mnemonic != "stp"
            || !self.plain_pair(store)
            || op_id_for_store(store, 0)? != lo
            || op_id_for_store(store, 1)? != hi
            || reg(&store.ins.memory.as_ref()?.base).is_some_and(|r| r == first || r == second)
        {
            return None;
        }
        let source = self.stack.get(&load.ins.pc);
        let target = self.stack.get(&store.ins.pc);
        let (ty, text) = match (source, target) {
            (None, Some(_)) => {
                let (field, ty) = self.whole_record(load, 16, false)?;
                (ty, format!("this.{field}"))
            }
            (Some(&off), _) => {
                let ty = if target.is_some() {
                    self.frame_record(load, off)?
                } else {
                    let (_, ty) = self.whole_record(store, 16, true)?;
                    if self.managed_access(store, 0, 16)?.1 != ty {
                        return None;
                    }
                    ty
                };
                (
                    ty,
                    format!(
                        "Native.StackRead16<{}>({off})",
                        record_name(self.model, ty)?
                    ),
                )
            }
            _ => return None,
        };
        if self.model.pair_size(ty) != Some(16) {
            return None;
        }
        self.assign(load, first, text, true, c);
        let name = self.values[lo as usize].clone();
        self.aggregates.insert(lo, (ty, name));
        self.parts.insert(lo, (lo, 0));
        self.parts.insert(hi, (lo, 1));
        Some(())
    }
}

fn op_id_for_store(op: &Step, n: usize) -> Option<Id> {
    op.read(reg(op.ins.operands.get(n)?)?)
}
