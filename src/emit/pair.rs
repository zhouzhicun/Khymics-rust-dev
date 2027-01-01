//! Two-GPR aggregates. Track identity separately from word expressions so
//! a forwarded value doesn't need projections, and a split use never
//! treats a complete managed object as the contents of its first word.
mod constructor;
mod flags;
mod flags_word;
mod interval;
mod loads;
mod merge;
pub(super) mod nullable;
mod record;
use super::*;

use crate::infer::Field;

// A private field can still have an observable managed name. Check
// both instructions, the exact unboxed offset and the declared result.
// Inspect a bounded leaf only; never recursively decompile a callee.
fn trivial_getter(model: &Model<'_>, owner: u32, f: &Field) -> Option<String> {
    let d = model.md.types.get(owner as usize)?;
    let t = model.info(f.ty as u32)?;
    if d.generic_container != -1
        || t.by_ref
        || !(16..32).contains(&f.offset)
        || d.method_count > 256
    {
        return None;
    }
    let load = match f.width {
        8 if crate::infer::reference(model, t) || matches!(t.kind, 10 | 11) => 0xf9400000u32,
        4 if matches!(t.kind, 8 | 9) || crate::infer::enum_storage(model, f.ty).is_some() => {
            0xb9400000u32
        }
        _ => return None,
    };
    if (f.offset - 16) % f.width != 0 {
        return None;
    }
    let opcode = load | ((((f.offset - 16) / f.width) as u32) << 10);
    exact_getter(model, owner, f, opcode)
}

fn exact_getter(model: &Model<'_>, owner: u32, f: &Field, opcode: u32) -> Option<String> {
    let d = model.md.types.get(owner as usize)?;
    let t = model.info(f.ty as u32)?;
    let mut result = None;
    for i in d.method_start..d.method_start.checked_add(d.method_count)? {
        let mid = i as usize;
        let method = model.md.methods.get(mid)?;
        if method.declaring_type != owner
            || method.flags & 0x457 != 6
            || method.generic_container != -1
            || !method.parameters.is_empty()
            || !method.name.starts_with("get_")
            || ident(&method.name) != method.name
        {
            continue;
        }
        let Some(ret) = model.info(method.return_type as u32) else {
            continue;
        };
        if ret.kind != t.kind
            || ret.data != t.data
            || ret.by_ref
            || !matches!(model.addresses.get(mid), Some(Some(_)))
        {
            continue;
        }
        let Ok((addr, code)) = model.body(mid, 2) else {
            continue;
        };
        if model.unique(addr) == Some(mid)
            && code.len() == 8
            && code[..4] == opcode.to_le_bytes()
            && code[4..] == 0xd65f03c0u32.to_le_bytes()
        {
            if result.is_some() {
                return None;
            }
            result = Some(format!("{}()", method.name));
        }
    }
    result
}

// SP reloads can expose private fields in another assembly. Never
// emit a private access from unrelated code. For a byte-sized bool
// read only, accept one public nonvirtual LDRB W0,[X0,#off] + RET getter.
pub(super) fn spill_member(
    m: &Model<'_>,
    method: usize,
    ty: i32,
    f: &Field,
    load: bool,
) -> Option<String> {
    let receiver = m.info(ty as u32)?;
    let mut owner = receiver.definition?;
    let mut depth = 0;
    let d = loop {
        let d = m.md.types.get(owner as usize)?;
        if (d.field_start as usize..d.field_start.checked_add(d.field_count)? as usize)
            .contains(&f.number)
        {
            break d;
        }
        depth += 1;
        if depth > 16 {
            return None;
        }
        owner = m.info(d.parent_type as u32)?.definition?;
    };
    let def = m.md.fields.get(f.number)?;
    let attrs = m.info(def.type_index as u32)?.attributes;
    let caller = m.md.methods.get(method)?.declaring_type;
    let same = m.image_of_type.get(owner as usize)? == m.image_of_type.get(caller as usize)?;
    let mut enclosing = Some(caller);
    for _ in 0..16 {
        let Some(id) = enclosing else { break };
        if id == owner {
            return Some(ident(&def.name));
        }
        enclosing = m
            .info(m.md.types.get(id as usize)?.declaring_type as u32)
            .and_then(|t| t.definition);
    }
    if !same && d.flags & 7 != 1 {
        return None;
    }
    if attrs & 7 == 6 || same && matches!(attrs & 7, 3 | 5) {
        return Some(ident(&def.name));
    }
    let t = m.info(f.ty as u32)?;
    if !load
        || depth != 0
        || d.bitfield & 1 != 0
        || d.generic_container != -1
        || d.method_count > 256
        || receiver.by_ref
        || t.by_ref
        || t.kind != 2
        || f.width != 1
        || !(16..4096).contains(&f.offset)
    {
        return None;
    }
    exact_getter(m, owner, f, 0x39400000 | ((f.offset as u32) << 10))
}

fn member(model: &Model<'_>, id: usize, ty: i32, value: &str, f: &Field) -> Option<String> {
    let owner = model.info(ty as u32)?.definition?;
    let d = model.md.types.get(owner as usize)?;
    let caller = model.md.methods.get(id)?.declaring_type;
    let def = model.md.fields.get(f.number)?;
    let attrs = model.info(def.type_index as u32)?.attributes;
    let name = if attrs & 7 == 6
        || owner == caller
        || (matches!(attrs & 7, 3 | 5)
            && model.image_of_type.get(owner as usize)?
                == model.image_of_type.get(caller as usize)?)
    {
        let name = ident(&def.name);
        if name != def.name || name.is_empty() {
            return None;
        }
        name
    } else if d.namespace == "System.Collections.Generic"
        && d.name == "KeyValuePair`2"
        && matches!(
            model
                .md
                .images
                .get(*model.image_of_type.get(owner as usize)?)?
                .name
                .as_str(),
            "mscorlib.dll" | "System.Private.CoreLib.dll"
        )
        && d.field_count == 2
    {
        // The BCL exposes the pair's two readonly fields via Key and Value.
        match (
            f.number.checked_sub(d.field_start as usize)?,
            def.name.as_ref(),
        ) {
            (0, "key") => "Key".into(),
            (1, "value") => "Value".into(),
            _ => return None,
        }
    } else {
        trivial_getter(model, owner, f)?
    };
    Some(format!("{value}.{name}"))
}

pub(super) fn slice(
    model: &Model<'_>,
    id: usize,
    ty: i32,
    value: &str,
    offset: i64,
    bytes: i64,
) -> Option<String> {
    let mut next = offset;
    let end = offset + bytes;
    let mut pieces = Vec::new();
    for f in crate::layout::fields(model, ty)? {
        if f.is_static || f.offset < offset || f.offset >= end {
            continue;
        }
        if f.offset != next || f.offset + f.width > end || f.width == 0 {
            return None;
        }
        let name = member(model, id, ty, value, f)?;
        let t = model.info(f.ty as u32)?;
        if f.width == 8 && crate::infer::reference(model, t) {
            return Some(name);
        }
        let kind = if t.kind == 0x11 {
            model
                .info(crate::infer::enum_storage(model, f.ty)? as u32)?
                .kind
        } else {
            t.kind
        };
        let bits = packed::integer_bits(kind, &name, f.width)?;
        let shift = (f.offset - offset) * 8;
        pieces.push(if shift == 0 {
            if bytes > f.width {
                format!("(ulong){bits}")
            } else {
                bits
            }
        } else {
            format!("((ulong){bits} << {shift})")
        });
        next += f.width;
    }
    // Gaps and padding carry no proven field value.
    if next != end {
        return None;
    }
    if pieces.len() == 1 {
        pieces.pop()
    } else {
        Some(format!("({})", pieces.join(" | ")))
    }
}

pub(super) fn word(model: &Model<'_>, id: usize, ty: i32, value: &str, lane: u8) -> String {
    slice(model, id, ty, value, 16 + 8 * i64::from(lane), 8)
        .unwrap_or_else(|| format!("Native.StructWord({value}, {lane})"))
}

impl Writer<'_> {
    // A mixed non-HFA record can have scalar FP members inside an
    // integer argument word. Only project the exact member, never the
    // reinterpreted bits of a neighbouring integer or padding byte.
    pub(super) fn moved_float(&self, s: &Step, at: usize) -> Option<String> {
        let (kind, bytes) = match s.ins.word & 0xffff_fc00 {
            0x1e27_0000 => (12, 4), // FMOV Sd, Wn
            0x9e67_0000 => (13, 8), // FMOV Dd, Xn
            _ => return None,
        };
        let src = reg(s.ins.operands.get(1)?)?;
        let mut word = s.read(src)?;
        let mut within = 0;
        if bytes == 4 && !self.parts.contains_key(&word) {
            // Constant loads may be scheduled between the shift and
            // FMOV. Follow the SSA edge, stopping at calls and writes.
            let shift = self.g.steps[at.saturating_sub(12)..at]
                .iter()
                .rev()
                .take_while(|p| {
                    p.ins.flow == Flow::Next
                        && p.written(MEM).is_none()
                        && !matches!(p.ins.op, Op::Opaque | Op::Atomic)
                })
                .find(|p| p.written(src) == Some(word))?;
            if shift.ins.word & 0xffff_fc00 != 0xd360_fc00 || self.g.uses[word as usize] != 1 {
                return None;
            }
            word = shift.read(reg(shift.ins.operands.get(1)?)?)?;
            within = 4;
        }
        let &(group, lane) = self.parts.get(&word)?;
        let (ty, name) = self.aggregates.get(&group)?;
        self.model.pair_size(*ty)?;
        let pos = 16 + i64::from(lane) * 8 + within;
        let field = crate::infer::container(crate::layout::fields(self.model, *ty)?, pos, bytes)?;
        let scalar = self.model.info(field.ty as u32)?;
        if scalar.kind != kind || scalar.by_ref || field.offset != pos || field.width != bytes {
            return None;
        }
        // The transfer fixes the written bits, not the width of later
        // reads. Only project a scalar when all readers agree on a view.
        let dst = s.written(reg(s.ins.operands.first()?)?)?;
        let width = self
            .scalar_views
            .get_or_init(|| scalar::scalar_views(self.g, self.model, self.id))
            .get(&dst)?;
        let value = member(self.model, self.id, *ty, name, &field)?;
        match (bytes, *width) {
            (4, 32) | (8, 64) => Some(value),
            // FMOV S clears the high half of D. Reading S after an FMOV D
            // instead discards the top bits, including the sign.
            (4, 64) => Some(format!(
                "System.BitConverter.Int64BitsToDouble(unchecked((uint)System.BitConverter.SingleToInt32Bits({value})))"
            )),
            (8, 32) => Some(format!(
                "System.BitConverter.Int32BitsToSingle(unchecked((int)System.BitConverter.DoubleToInt64Bits({value})))"
            )),
            _ => None,
        }
    }

    // Keep the complete input available. Only an exact scalar consumer
    // may select a field. Full X moves preserve the same SSA root, but
    // W moves, calls, spills and phi merges cannot pass this check.
    pub(super) fn input_member(&self, id: Id, high: bool) -> Option<(i32, u8, String)> {
        let (first, width) = self.projection?;
        let index = input_index(first, width, self.analysis.root(id), high)?;
        let entry = usize::from(first);
        let ty = self.argument_types[entry]?;
        let f = crate::layout::fields(self.model, ty)?.get(index)?;
        let name = member(self.model, self.id, ty, &self.values[entry], f)?;
        Some((f.ty, width, name))
    }
    fn collection_member(
        &self,
        s: &Step,
        src: crate::native::TypeInfo,
        ty: i32,
        name: String,
    ) -> Option<String> {
        crate::layout::array_collection(self.model, src, self.model.info(ty as u32)?)?;
        // A return has a fixed target type. For a receiver or argument,
        // preserve interface dispatch and overload resolution explicitly.
        Some(if s.ins.flow == Flow::Return {
            name
        } else {
            format!("(({})({name}))", self.model.ty(ty))
        })
    }
    pub(super) fn typed_input(&self, s: &Step, r: Reg, ty: i32) -> Option<String> {
        let (src, _, name) = self.input_member(s.read(r)?, false)?;
        let mut a = self.model.info(src as u32)?;
        let b = self.model.info(ty as u32)?;
        if b.by_ref {
            return None;
        }
        if a.kind == 0x1d && b.kind == 0x15 {
            return self.collection_member(s, a, ty, name);
        }
        for _ in 0..16 {
            if a.kind == b.kind && a.data == b.data {
                return Some(name);
            }
            if a.kind != 0x12 || b.kind != 0x12 {
                return None;
            }
            let parent = self.model.md.types.get(a.definition? as usize)?.parent_type;
            a = self.model.info(parent as u32)?;
            if a.by_ref {
                return None;
            }
        }
        None
    }
    pub(super) fn integer_input(&self, s: &Step, r: Reg, high: bool) -> Option<String> {
        let (src, 4, name) = self.input_member(s.read(r)?, high)? else {
            return None;
        };
        Some(if self.model.info(src as u32)?.kind == 9 {
            format!("unchecked((int)({name}))")
        } else {
            name
        })
    }

    pub(super) fn direct_field(&self, s: &Step, first: Reg, ty: i32) -> Option<String> {
        let &(group, n) = self.parts.get(&s.read(first)?)?;
        let (source, value) = self.aggregates.get(&group)?;
        self.model.pair_size(*source)?;
        let dst = self.model.info(ty as u32)?;
        let offset = 16 + 8 * i64::from(n);
        let field = crate::layout::fields(self.model, *source)?
            .iter()
            .find(|f| !f.is_static && f.offset == offset)?;
        let src = self.model.info(field.ty as u32)?;
        if src.kind == 0x1d && dst.kind == 0x15 {
            return self.collection_member(
                s,
                src,
                ty,
                member(self.model, self.id, *source, value, field)?,
            );
        }
        if src.by_ref
            || dst.by_ref
            || src.kind != dst.kind
            || src.data != dst.data
            || !(matches!(src.kind, 2..=11)
                || crate::infer::reference(self.model, src)
                || crate::infer::enum_storage(self.model, ty).is_some())
        {
            return None;
        }
        member(self.model, self.id, *source, value, field)
    }

    pub(super) fn extract_field(&self, s: &Step) -> Option<String> {
        let ops = &s.ins.operands;
        let src = ops.get(1)?;
        let &(group, n) = self.parts.get(&s.read(reg(src)?)?)?;
        let (source, value) = self.aggregates.get(&group)?;
        let size = self.model.pair_size(*source)?;
        let width = if src.starts_with('x') {
            8
        } else if src.starts_with('w') {
            4
        } else {
            return None;
        };
        let mut keep = None;
        let (offset, bytes) = match s.ins.mnemonic.as_str() {
            "mov" if width == 4 && ops.len() == 2 => (0, 4),
            "lsr" if ops.len() == 3 => {
                let bits = imm(&ops[2])?;
                if bits % 8 != 0 || bits <= 0 || bits >= width * 8 {
                    return None;
                }
                (bits / 8, width - bits / 8)
            }
            "and" if ops.len() == 3 => {
                let mask = imm(&ops[2])? as u64;
                if mask == 0 {
                    return None;
                }
                let bytes = (64 - mask.leading_zeros()).div_ceil(8);
                if bytes > 4 && mask != (u64::MAX >> (64 - 8 * bytes)) {
                    return None;
                }
                if mask != (u64::MAX >> (64 - 8 * bytes)) {
                    keep = Some(mask);
                }
                (0, i64::from(bytes))
            }
            _ => return None,
        };
        let start = i64::from(n) * 8 + offset;
        if start + bytes > i64::from(size) || bytes > width {
            return None;
        }
        let bits = slice(self.model, self.id, *source, value, 16 + start, bytes)?;
        Some(if let Some(mask) = keep {
            format!("({bits} & 0x{mask:x}U)")
        } else {
            bits
        })
    }

    pub(super) fn whole(&self, s: &Step, first: Reg, count: u8, ty: i32) -> Option<&str> {
        let &(group, 0) = self.parts.get(&s.read(first)?)? else {
            return None;
        };
        let (from, value) = self.aggregates.get(&group)?;
        let a = self.model.info(*from as u32)?;
        let b = self.model.info(ty as u32)?;
        (a.kind == b.kind
            && a.data == b.data
            && a.by_ref == b.by_ref
            && (1..count)
                .all(|n| s.read(first + n).and_then(|id| self.parts.get(&id)) == Some(&(group, n))))
        .then_some(value)
    }

    pub(super) fn pack_pair(&self, s: &Step, first: Reg, ty: i32) -> String {
        if let Some(value) = self.whole(s, first, 2, ty) {
            return value.to_owned();
        }
        let lo = self.get(s, first);
        let hi = self.get(s, first + 1);
        let name = self.model.ty(ty);
        if lo == "0" && hi == "0" {
            return format!("default({name})");
        }
        self.integer_record(s, first, ty)
            .or_else(|| self.flag_record(s, first, ty))
            .unwrap_or_else(|| format!("Native.FromWords<{name}>({lo}, {hi})"))
    }

    pub(super) fn pair_result(&mut self, s: &Step, ty: i32, text: String, c: &mut Code) {
        let Some(group) = s.written(0).filter(|_| {
            (0..2).any(|r| s.written(r).is_some_and(|id| self.g.uses[id as usize] != 0))
        }) else {
            c.body.push(format!("_ = {text};"));
            return;
        };
        let result = format!("__result_{:X}", s.ins.pc);
        let declared = if self.analysis.static_owners.contains_key(&s.ins.pc) {
            self.model.ty(ty)
        } else {
            "dynamic".to_owned()
        };
        let _ = writeln!(self.decls, "    {declared} {result};");
        c.body.push(format!("{result} = {text};"));
        for n in 0..2 {
            if let Some(id) = s.written(n) {
                self.parts.insert(id, (group, n));
                self.values[id as usize] = word(self.model, self.id, ty, &result, n);
                self.wide_results.insert(id);
            }
        }
        self.aggregates.insert(group, (ty, result));
    }

    // A W move or an AND mask may zero the unused top of the final
    // register, but may never remove bytes that belong to the value.
    pub(super) fn copy_word(&mut self, s: &Step, r: Reg) -> Option<()> {
        if self.parts.is_empty() {
            return None;
        }
        let ops = &s.ins.operands;
        let to = ops.first()?;
        let from = ops.get(1)?;
        let src = s.read(reg(from)?)?;
        let &(group, n) = self.parts.get(&src)?;
        let &(ty, _) = self.aggregates.get(&group)?;
        let size = self.model.pair_size(ty)?;
        let mask = if to.starts_with('w') && from.starts_with('w') {
            u32::MAX as u64
        } else if to.starts_with('x') && from.starts_with('x') {
            u64::MAX
        } else {
            return None;
        };
        let kept = match s.ins.mnemonic.as_str() {
            "mov" if ops.len() == 2 => mask,
            "and" if ops.len() == 3 => mask & (imm(&ops[2])? as u64),
            _ => return None,
        };
        if kept.trailing_ones() < u32::from((size - n * 8).min(8)) * 8 {
            return None;
        }
        let dst = s.written(r)?;
        let source = &self.values[src as usize];
        // Repeated masks must not recover discarded padding or build
        // unbounded expressions. Fall back to ordinary SSA materialization.
        if source.is_empty() || (kept != u64::MAX && source.len() > 128) {
            return None;
        }
        self.parts.insert(dst, (group, n));
        self.values[dst as usize] = match kept {
            u64::MAX => source.clone(),
            0xffff_ffff => format!("unchecked((uint)({source}))"),
            _ => format!("({source} & 0x{kept:x}UL)"),
        };
        self.wide_results.insert(dst);
        Some(())
    }

    // Only combine ordinary, adjacent physical stores. A stack local
    // selected by the alias analysis must keep its own read/write plan.
    pub(super) fn store_pair(&mut self, s: &Step, c: &mut Code) -> Option<()> {
        let ins = &s.ins;
        if self.parts.is_empty()
            || ins.mnemonic != "stp"
            || ins.memory.as_ref()?.writeback
            || (0..2).any(|n| match self.stack.action(ins.pc, n) {
                crate::stack::Action::Keep => false,
                // An argument candidate with no constant will retain
                // the physical write, including its original width.
                crate::stack::Action::Argument { .. } => self.constants.stored_bits(s, n).is_some(),
                _ => true,
            })
        {
            return None;
        }
        let part = |n: usize| {
            let op = ins.operands.get(n)?.as_str();
            op.strip_prefix('x')?;
            self.parts.get(&s.read(reg(op)?)?)
        };
        let &(group, 0) = part(0)? else {
            return None;
        };
        if *part(1)? != (group, 1) {
            return None;
        }
        let &(ty, ref value) = self.aggregates.get(&group)?;
        if self.model.pair_size(ty) != Some(16) {
            return None;
        }
        if let Some(offset) = self.stack.get(&ins.pc) {
            c.body
                .push(format!("Native.StackWrite16({offset}, {value});"));
        } else if let Some((member, dst)) = self.managed_access(s, 0, 16) {
            let a = self.model.info(ty as u32)?;
            let b = self.model.info(dst as u32)?;
            if a.kind != b.kind || a.data != b.data || b.by_ref {
                return None;
            }
            c.body.push(format!("{member} = {value};"));
        } else {
            // Preserve a single STP with its byte displacement when the base
            // is unknown. Never hide a field or packed access on either side.
            let mem = ins.memory.as_ref()?;
            if mem.index.is_some()
                || mem.post_index
                || (0..2).any(|n| {
                    self.analysis.access(self.model, s, n, 8).is_some()
                        || self.analysis.span(self.model, s, n, 8).is_some()
                })
            {
                return None;
            }
            let base = self.get(s, reg(&mem.base)?);
            c.body.push(format!(
                "Native.StorePair64({base}, {}, {value});",
                mem.offset
            ));
            self.opaque += 1;
        }
        Some(())
    }
    /// A single LDP feeding a single whole-value consumer can stay one
    /// typed load. Both SSA values must die at the consumer. Do not move
    /// the read across intervening instructions or bypass a stack plan.
    pub(super) fn load_pair(&mut self, load: &Step, rest: &[Step], c: &mut Code) -> Option<()> {
        let ins = &load.ins;
        if matches!(ins.mnemonic.as_str(), "ldr" | "ldur")
            && rest.first().is_some_and(|s| s.ins.op == Op::Load)
        {
            return self.split_load(load, rest, c);
        }
        if ins.mnemonic != "ldp"
            || ins.memory.as_ref()?.writeback
            || crate::stack::layout(ins) != Some((8, 2))
        {
            return None;
        }
        if self.paired_transfer(load, rest, c).is_some() {
            return Some(());
        }
        let first = reg(ins.operands.first()?)?;
        if first >= 7 {
            return None;
        }
        // The value stays materialized at the LDP, even when the call
        // has other arguments being prepared between the two instructions.
        let next = rest.iter().take(12).find(|s| s.ins.flow != Flow::Next)?;
        let mut ids = [0; 2];
        for (n, id) in ids.iter_mut().enumerate() {
            let r = first + n as u8;
            *id = load.written(r)?;
            if reg(ins.operands.get(n)?) != Some(r)
                || next.read(r) != Some(*id)
                || self.stack.action(ins.pc, n) != crate::stack::Action::Keep
                || self.stack.silent(*id)
                || self.consumed.contains(id)
                || self.g.uses[*id as usize] != 1
            {
                return None;
            }
        }
        let ty = match next.ins.flow {
            Flow::Return if first == 0 => self.model.md.methods[self.id].return_type,
            Flow::Call(_) | Flow::CallIndirect => {
                let mid = if let Flow::Call(addr) = next.ins.flow {
                    self.model.unique(addr)?
                } else {
                    *self.analysis.calls.get(&next.ins.pc)?
                };
                let sig = self
                    .analysis
                    .specialized
                    .get(&next.ins.pc)
                    .map_or(&self.model.md.methods[mid], |s| &s.0);
                self.model
                    .params(sig)
                    .into_iter()
                    .find(|(r, label, _)| *r == first && label != "this")?
                    .2
            }
            _ => return None,
        };
        if self.model.pair_size(ty) != Some(16) {
            return None;
        }
        let text = if let Some(slot) = self.stack.get(&ins.pc) {
            format!("Native.StackRead16<{}>({slot})", self.model.ty(ty))
        } else {
            let (member, field_ty) = self.managed_access(load, 0, 16)?;
            let src = self.model.info(field_ty as u32)?;
            let dst = self.model.info(ty as u32)?;
            if src.by_ref || src.kind != dst.kind || src.data != dst.data {
                return None;
            }
            member
        };
        self.assign(load, first, text, true, c);
        let whole = self.values[ids[0] as usize].clone();
        if whole.is_empty() {
            return None;
        }
        self.aggregates.insert(ids[0], (ty, whole.clone()));
        for (n, &id) in ids.iter().enumerate() {
            self.parts.insert(id, (ids[0], n as u8));
            self.values[id as usize] = word(self.model, self.id, ty, &whole, n as u8);
        }
        Some(())
    }

    pub(super) fn boolean_member(&self, s: &Step) -> Option<String> {
        let &(group, n) = self.parts.get(&s.read(reg(s.ins.operands.first()?)?)?)?;
        let (ty, value) = self.aggregates.get(&group)?;
        // A two-register result can also be proven for an individual
        // closed interface dispatch using its native constructor.
        if self.model.pair_size(*ty).is_none()
            && crate::layout::auto_return(self.model, self.model.info(*ty as u32)?) != Some(16)
        {
            return None;
        }
        let field = crate::layout::fields(self.model, *ty)?
            .iter()
            .find(|f| !f.is_static && f.offset == 16 + 8 * i64::from(n))?;
        if field.width != 1 || self.model.info(field.ty as u32)?.kind != 2 {
            return None;
        }
        member(self.model, self.id, *ty, value, field)
    }
}

#[cfg(test)]
#[test]
fn reference_spill_getter_requires_exact_public_leaf_and_accessible_owner() {
    let mut elf = crate::native::tests::example();
    elf[0x480..0x48b].copy_from_slice(b"Example.dll");
    for (at, word) in [
        (0x100, 0xd65f03c039406000u64), // ldrb w0,[x0,#24]; ret
        (0x640, 0xffff_ffff_0000_0000),
        (0x688, 0x020001), // private bool
        (0x690, 0),
        (0x698, 0x120000), // declaring class
    ] {
        elf[at..at + 8].copy_from_slice(&word.to_le_bytes());
    }
    let data = crate::input::Inputs {
        elf,
        metadata: crate::metadata::tests::fixture(31, 4),
    };
    let mut m = Model::load(&data).unwrap();
    m.md.types[0].byval_type = 1;
    m.md.types[0].flags = 1;
    m.md.types[0].bitfield = 0;
    m.md.fields[0].type_index = 0;
    m.md.fields[0].name = "flag".into();
    m.md.methods[0].flags = 6;
    m.md.methods[0].name = "get_Flag".into();
    m.md.methods[0].return_type = 0;
    m.md.methods[0].parameters.clear();
    let mut outer = m.md.types[0].clone();
    outer.field_start = 1;
    outer.method_start = 1;
    m.md.types.push(outer);
    m.image_of_type.push(1);
    let mut caller = m.md.methods[0].clone();
    caller.declaring_type = 1;
    m.md.methods.push(caller);
    let f = Field {
        number: 0,
        ty: 0,
        offset: 24,
        width: 1,
        is_static: false,
    };
    assert_eq!(spill_member(&m, 0, 1, &f, true).as_deref(), Some("flag"));
    assert_eq!(
        spill_member(&m, 1, 1, &f, true).as_deref(),
        Some("get_Flag()")
    );
    assert_eq!(spill_member(&m, 1, 1, &f, false), None);
    assert_eq!(
        spill_member(&m, 1, 1, &Field { offset: 25, ..f }, true),
        None
    );
    m.md.types[0].flags = 0;
    assert_eq!(spill_member(&m, 1, 1, &f, true), None);
    m.md.types[0].flags = 1;
    m.md.methods[0].flags = 0x46;
    assert_eq!(spill_member(&m, 1, 1, &f, true), None);
    m.md.methods[0].flags = 1;
    assert_eq!(spill_member(&m, 1, 1, &f, true), None);
}

#[cfg(test)]
#[test]
fn scalar_transfer_uses_the_observed_view_without_numeric_conversion() {
    let mut elf = crate::native::tests::example();
    elf[0x480..0x48b].copy_from_slice(b"Example.dll");
    for (at, word) in [
        (0x640, 0xffff_ffff_0000_0000u64),
        (0x688, 0x8011_0000), // record
        (0x698, 0x000c_0006), // float
        (0x6a8, 0x000d_0006), // double
        (0x6b8, 0x000e_0006), // string
        (0x6e0, 32),
        (0x6f0, 16 | (20 << 32)),
        (0x6f8, 24),
    ] {
        elf[at..at + 8].copy_from_slice(&word.to_le_bytes());
    }
    let data = crate::input::Inputs {
        elf,
        metadata: crate::metadata::tests::fixture(31, 4),
    };
    let render = |result, ops: &[u32]| {
        let mut m = Model::load(&data).unwrap();
        let d = &mut m.md.types[0];
        d.generic_container = -1;
        d.bitfield = 1;
        d.flags = 8;
        d.byval_type = 0;
        d.field_count = 3;
        m.md.fields = [("a", 1), ("b", 1), ("c", 3)]
            .into_iter()
            .map(|(name, type_index)| crate::metadata::FieldDef {
                name: name.into(),
                type_index,
                token: 0,
            })
            .collect();
        let f = &mut m.md.methods[0];
        f.flags = 16;
        f.generic_container = -1;
        f.return_type = result;
        f.parameters[0].type_index = 0;
        f.parameters[0].name = "item".into();
        let code = ops
            .iter()
            .flat_map(|op| op.to_le_bytes())
            .collect::<Vec<_>>();
        recover_body(&m, 0, 64, false, (0x4100, &code))
            .unwrap()
            .source
    };
    let item = [0x1e270000, 0xd65f03c0]; // FMOV S0, W0
    let same = render(1, &item);
    assert!(same.contains("return item.a;"), "{same}");
    let wider = render(2, &item);
    assert!(
        wider.contains(
            "Int64BitsToDouble(unchecked((uint)System.BitConverter.SingleToInt32Bits(item.a)))"
        ),
        "{wider}"
    );
    let infinity = [0xd2effe08, 0x9e670100, 0xd65f03c0]; // FMOV D0, X8
    let same = render(2, &infinity);
    assert!(same.contains("return double.PositiveInfinity;"), "{same}");
    let narrower = render(1, &infinity);
    assert!(narrower.contains("return 0.0f;"), "{narrower}");
    let nan = render(1, &[0xd2aff808, 0x9e670100, 0xd65f03c0]);
    assert!(
        nan.contains("Int32BitsToSingle(unchecked((int)0x7fc00000U))"),
        "{nan}"
    );
    let mixed = render(
        1,
        &[
            0xd2effe08, 0x9e670100, 0x1e602008, 0x54000040, 0xd65f03c0, 0xd65f03c0,
        ],
    );
    assert!(
        mixed.contains("double.PositiveInfinity") && mixed.contains("0.0f"),
        "{mixed}"
    );
}

// Full-width copies refer to the original incoming register. Packed
// integers use the high half of that same register. A second reference
// must come from the next register and never from a bit extraction.
fn input_index(first: Reg, width: u8, root: Id, high: bool) -> Option<usize> {
    let delta = root.checked_sub(Id::from(first))?;
    match (width, delta, high) {
        (4, 0, _) => Some(usize::from(high)),
        (8, 0..=1, false) => Some(delta as usize),
        _ => None,
    }
}

#[test]
fn projected_input_observes_the_exact_register_slice() {
    assert_eq!(input_index(1, 4, 1, false), Some(0));
    assert_eq!(input_index(1, 4, 1, true), Some(1));
    assert_eq!(input_index(1, 8, 1, false), Some(0));
    assert_eq!(input_index(1, 8, 2, false), Some(1));
    assert_eq!(input_index(1, 4, 2, false), None);
    assert_eq!(input_index(1, 8, 1, true), None);
    for id in [0, 3, 66, 256] {
        assert_eq!(input_index(1, 8, id, false), None);
    }
}
