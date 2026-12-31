//! Two-GPR aggregates. Track identity separately from word expressions so
//! a forwarded value doesn't need projections, and a split use never
//! treats a complete managed object as the contents of its first word.
mod constructor;
mod flags;
mod flags_word;
mod interval;
mod loads;
mod merge;
mod nullable;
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
            def.name.as_str(),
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
            c.body.push(format!("{text};"));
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
