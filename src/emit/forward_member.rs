//! A load from a private field of a different class can be an inlined
//! public accessor. Require matching registration, layout and a complete
//! leaf implementation. In particular, the spelling of the field is not
//! evidence for a method or property.
use super::*;
use crate::{
    infer::{Access, Field},
    metadata::TypeDef,
};

fn receiver<'a>(m: &'a Model<'_>, ty: i32, caller: usize, field: Field) -> Option<&'a TypeDef> {
    let t = m.info(ty as u32)?;
    let owner = t.definition?;
    let d = m.md.types.get(owner as usize)?;
    if t.by_ref
        || t.kind != 0x12
        || d.bitfield & 1 != 0
        || d.flags & 0x30 != 0
        || m.md.methods.get(caller)?.declaring_type == owner
        || d.generic_container != -1
        || d.method_count > 1024
        || d.field_count > 1024
        || field.is_static
        || m.info(field.ty as u32)?.attributes & 0x57 != 1
        || !(d.field_start as usize..d.field_start.checked_add(d.field_count)? as usize)
            .contains(&field.number)
        || m.md.fields.get(field.number)?.type_index != field.ty
        || crate::infer::container(crate::layout::fields(m, ty)?, field.offset, field.width)?.number
            != field.number
    {
        return None;
    }
    Some(d)
}

fn implementation<'a>(
    m: &'a Model<'_>,
    d: &TypeDef,
    index: u32,
    max: usize,
    flags: u16,
) -> Option<(&'a crate::metadata::MethodDef<'a>, &'a [u8])> {
    if index >= d.method_count {
        return None;
    }
    let id = d.method_start.checked_add(index)? as usize;
    let f = m.md.methods.get(id)?;
    // No virtual dispatch, static receiver, implicit synchronization,
    // generics or user-supplied argument values.
    if f.flags & 0xc57 != flags
        || f.impl_flags & 0x20 != 0
        || !f.parameters.is_empty()
        || f.generic_container != -1
        || f.declaring_type != m.info(d.byval_type as u32)?.definition?
    {
        return None;
    }
    m.addresses.get(id)?;
    let (address, bytes) = m.body(id, max).ok()?;
    (m.unique(address) == Some(id)).then_some((f, bytes))
}

fn getter(m: &Model<'_>, d: &TypeDef, field: Field, base: bool) -> Option<String> {
    if d.property_count > 512 {
        return None;
    }
    let ty = m.info(field.ty as u32)?;
    if ty.by_ref || !crate::layout::closed_element(m, ty) {
        return None;
    }
    let op = match (ty.kind, field.width) {
        (2 | 5, 1) => 0x39400000u32,
        (4, 1) => 0x39c00000,
        (3 | 7, 2) => 0x79400000,
        (6, 2) => 0x79c00000,
        (8 | 9, 4) => 0xb9400000,
        (10 | 11, 8) => 0xf9400000,
        (12, 4) => 0xbd400000,
        (13, 8) => 0xfd400000,
        (_, 8) if crate::infer::reference(m, ty) => 0xf9400000,
        _ => return None,
    };
    if field.offset < 16 || field.offset % field.width != 0 || field.offset / field.width >= 4096 {
        return None;
    }
    let load = op | (((field.offset / field.width) as u32) << 10);
    // Some APIs expose a zero-argument method rather than a CLR
    // property. Accept only a complete, unique, nonvirtual load/return.
    // Exclude every property method even if flags are inconsistent.
    let props = if d.property_count == 0 {
        &[][..]
    } else {
        m.md.properties.get(
            d.property_start as usize..d.property_start.checked_add(d.property_count)? as usize,
        )?
    };
    let mut result = None;
    for p in props {
        let Some((f, bytes)) =
            implementation(m, d, p.get as u32, 2, if base { 0x804 } else { 0x806 })
        else {
            continue;
        };
        if f.name.strip_prefix("get_") != Some(p.name.as_str())
            || p.name.is_empty()
            || ident(&p.name) != p.name
            || bytes.len() != 8
            || bytes[..4] != load.to_le_bytes()
            || bytes[4..] != 0xd65f03c0u32.to_le_bytes()
        {
            continue;
        }
        let ret = m.info(f.return_type as u32)?;
        if ret.by_ref || ret.kind != ty.kind || ret.data != ty.data {
            continue;
        }
        if result.is_some() {
            return None;
        }
        result = Some(ident(&p.name));
    }
    if !base && result.is_none() && d.method_count <= 128 {
        for i in 0..d.method_count {
            let method = m.md.methods.get(d.method_start.checked_add(i)? as usize)?;
            if !method.parameters.is_empty()
                || !m
                    .info(method.return_type as u32)
                    .is_some_and(|ret| !ret.by_ref && ret.kind == ty.kind && ret.data == ty.data)
            {
                continue;
            }
            let Some((f, bytes)) = implementation(m, d, i, 2, 6) else {
                continue;
            };
            if bytes.len() != 8
                || bytes[..4] != load.to_le_bytes()
                || bytes[4..] != RET.to_le_bytes()
                || f.name.is_empty()
                || ident(&f.name) != f.name
                || props.iter().any(|p| p.get as u32 == i || p.set as u32 == i)
            {
                continue;
            }
            if result.is_some() {
                return None;
            }
            result = Some(format!("{}()", f.name));
        }
    }
    result
}

impl Writer<'_> {
    fn private_receiver(
        &self,
        root: Id,
        field: Field,
        inherited: bool,
    ) -> Option<(&TypeDef, String)> {
        let m = self.model;
        let mut ty = self.analysis.ty(root)?;
        // A field inherited from a base class has its declaring type's
        // offset. Cast to that exact owner, never to a hidden derived
        // member with the same spelling. Only getters allow this walk.
        if inherited && m.info(field.ty as u32)?.attributes & 0x57 == 1 {
            for _ in 0..16 {
                let t = m.info(ty as u32)?;
                let cls = m.md.types.get(t.definition? as usize)?;
                if t.by_ref
                    || t.kind != 0x12
                    || cls.generic_container != -1
                    || cls.flags & 0x30 != 0
                    || cls.bitfield & 1 != 0
                {
                    return None;
                }
                if (cls.field_start as usize
                    ..cls.field_start.checked_add(cls.field_count)? as usize)
                    .contains(&field.number)
                {
                    break;
                }
                ty = cls.parent_type;
            }
        }
        let d = receiver(m, ty, self.id, field)?;
        let receiver = self.values.get(root as usize)?;
        if receiver.is_empty()
            || self.analysis.spilled_values.contains(&root)
            || !receiver
                .bytes()
                .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'_' | b'@'))
            || receiver.as_bytes()[0].is_ascii_digit()
        {
            return None;
        }
        let name = exact::public_type(d)?;
        Some((d, format!("(({name})(object){receiver})")))
    }
    pub(super) fn private_getter(&self, root: Id, field: Field) -> Option<String> {
        let (d, value) = self.private_receiver(root, field, true)?;
        if let Some(name) = getter(self.model, d, field, false) {
            return Some(format!("{value}.{name}"));
        }
        // A protected getter cannot be invoked through a cast to its
        // declaring type. Require this and the exact immediate base, so
        // lookup cannot bind to a hidden or overridden derived member.
        let m = self.model;
        let caller = &m.md.methods[self.id];
        let owner = m.typedef(caller.declaring_type);
        if caller.flags & 16 != 0
            || self.analysis.root(root) != 0
            || owner.generic_container != -1
            || owner.parent_type != d.byval_type
        {
            return None;
        }
        let name = getter(m, d, field, true)?;
        Some(format!("base.{name}"))
    }
}

// Read a scalar field, materialize a word constant, initialize several
// disjoint primitive fields and copy the original scalar to one of them.
// The same leaf may be scheduled differently at a call site. Compare
// entire, single-block transfers, including their exact constant bits.
// There is no call, barrier, second load, writeback or escaping address.
#[derive(Debug, PartialEq, Eq)]
enum Value {
    Loaded,
    Word(u32),
}

#[derive(Debug, PartialEq, Eq)]
struct Transfer {
    source: i64,
    writes: Vec<(i64, i64, Value)>,
}

const LIMIT: usize = 12;
const RET: u32 = 0xd65f03c0;

fn base(word: u32) -> u32 {
    (word >> 5) & 31
}

fn transfer(words: &[u32], owner: u32) -> Option<Transfer> {
    let [load, literal, stores @ ..] = words else {
        return None;
    };
    if owner == 31
        || words.len() > LIMIT
        || stores.len() < 2
        || load & 0xffc00000 != 0xbd400000
        || base(*load) != owner
        || literal & 0xffc00000 != 0x52800000
        || literal & 31 == 31
        || literal & 31 == owner
    {
        return None;
    }
    let source = i64::from((load >> 10) & 4095) * 4;
    let constant = ((literal >> 5) & 0xffff) << ((literal >> 21 & 1) * 16);
    let scalar = |r| {
        if r == 31 {
            Some(Value::Word(0))
        } else if r == literal & 31 {
            Some(Value::Word(constant))
        } else {
            None
        }
    };
    let mut writes = Vec::with_capacity(stores.len());
    let mut copies = 0;
    let mut defined = false;
    for &w in stores {
        if base(w) != owner {
            return None;
        }
        let reg = w & 31;
        let scaled = i64::from((w >> 10) & 4095);
        defined |= reg == literal & 31 && w & 0xffc00000 != 0xbd000000;
        match w & 0xffc00000 {
            0x39000000 => writes.push((scaled, 1, scalar(reg)?)),
            0x79000000 => writes.push((scaled * 2, 2, scalar(reg)?)),
            0xb9000000 => writes.push((scaled * 4, 4, scalar(reg)?)),
            0xbd000000 if reg == load & 31 => {
                copies += 1;
                writes.push((scaled * 4, 4, Value::Loaded));
            }
            0x29000000 if w & (1 << 21) == 0 => {
                let pos = i64::from((w >> 15) & 63) * 4;
                let second = (w >> 10) & 31;
                defined |= second == literal & 31;
                writes.push((pos, 4, scalar(reg)?));
                writes.push((pos + 4, 4, scalar(second)?));
            }
            _ => return None,
        }
    }
    if copies != 1 || !defined {
        return None;
    }
    writes.sort_unstable_by_key(|s| s.0);
    if writes.windows(2).any(|p| p[0].0 + p[0].1 > p[1].0)
        || writes
            .iter()
            .any(|(start, size, _)| *start < source + 4 && *start + *size > source)
    {
        return None;
    }
    Some(Transfer { source, writes })
}

fn writer(m: &Model<'_>, d: &TypeDef, expected: &Transfer) -> Option<String> {
    let fields = crate::layout::fields(m, d.byval_type)?;
    for &(offset, bytes, ref v) in &expected.writes {
        let f = crate::infer::container(fields, offset, bytes)?;
        let t = m.info(f.ty as u32)?;
        if t.by_ref
            || t.attributes & 0x70 != 0
            || f.offset != offset
            || f.width != bytes
            || !matches!(
                (t.kind, bytes),
                (2 | 4 | 5, 1) | (3 | 6 | 7, 2) | (8 | 9 | 12, 4)
            )
            || *v == Value::Loaded && t.kind != 12
        {
            return None;
        }
    }
    let mut name = None;
    for index in 0..d.method_count {
        let Some((f, body)) = implementation(m, d, index, LIMIT + 1, 6) else {
            continue;
        };
        let ret = m.info(f.return_type as u32)?;
        if ret.kind != 1
            || ret.by_ref
            || f.name.is_empty()
            || ident(&f.name) != f.name
            || !(20..=4 * (LIMIT + 1)).contains(&body.len())
            || !body.ends_with(&RET.to_le_bytes())
        {
            continue;
        }
        let words: Vec<_> = body[..body.len() - 4]
            .as_chunks::<4>()
            .0
            .iter()
            .map(|&x| u32::from_le_bytes(x))
            .collect();
        if transfer(&words, 0).as_ref() != Some(expected) {
            continue;
        }
        if name.is_some() {
            return None;
        }
        name = Some(f.name.to_string());
    }
    name
}

impl Writer<'_> {
    pub(super) fn inline_writer(&self, ops: &[Step]) -> Option<(usize, String)> {
        let [load, literal, rest @ ..] = ops else {
            return None;
        };
        if load.ins.word & 0xffc00000 != 0xbd400000 || literal.ins.word & 0xffc00000 != 0x52800000 {
            return None;
        }
        let base_reg = base(load.ins.word);
        let Access::Member(root, f) = self.analysis.access(self.model, load, 0, 4)? else {
            return None;
        };
        let saved = load.written(V0 + (load.ins.word & 31) as Reg)?;
        if load.read(base_reg as Reg) != Some(root)
            || self.g.uses[saved as usize] != 1
            || self.consumed.contains(&saved)
            || self.model.info(f.ty as u32)?.kind != 12
        {
            return None;
        }
        let (d, receiver) = self.private_receiver(root, f, false)?;
        let n = 2 + rest
            .iter()
            .take(LIMIT - 1)
            .take_while(|s| s.ins.op == Op::Store && base(s.ins.word) == base_reg)
            .count();
        let words: Vec<_> = ops[..n].iter().map(|s| s.ins.word).collect();
        let effect = transfer(&words, base_reg)?;
        if effect.source != f.offset {
            return None;
        }
        let name = writer(self.model, d, &effect)?;
        Some((n, format!("{receiver}.{name}();")))
    }
}

// A void method that first calls a method on this, then forwards a
// freshly read field to a private method on the same object. Compare the
// actual direct targets and load offset, allowing only register allocation
// and removal of the balanced save/restore around the last tail call.
fn wrapper(body: &[u8], start: u64, first: u64, last: u64, field: u32) -> bool {
    if body.len() != 28 {
        return false;
    }
    let word = |i: usize| u32::from_le_bytes(body[i * 4..i * 4 + 4].try_into().unwrap());
    let saved = word(1) & 31;
    (19..=28).contains(&saved)
        && word(0) == 0xa9bf03fe | saved << 10
        && word(1) == 0xaa0003e0 | saved
        && crate::arm64::decode(word(2), start.wrapping_add(8)).flow == Flow::Call(first)
        && word(3) == field | saved << 5
        && word(4) == 0xaa0003e0 | saved << 16
        && word(5) == 0xa8c103fe | saved << 10
        && crate::arm64::decode(word(6), start.wrapping_add(24)).flow == Flow::Jump(last)
}

impl Writer<'_> {
    pub(super) fn inline_wrapper(&self, ops: &[Step]) -> Option<String> {
        let [arg, first, load, again, last, ..] = ops else {
            return None;
        };
        let reg = (arg.ins.word >> 16) & 31;
        let field = load.ins.word & !0x3e0;
        if !(19..=28).contains(&reg)
            || arg.ins.word != 0xaa0003e0 | reg << 16
            || again.ins.word != arg.ins.word
            || field & 0xffc0001f != 0xb9400001
            || base(load.ins.word) != reg
        {
            return None;
        }
        let (Flow::Call(one), Flow::Call(two)) = (first.ins.flow, last.ins.flow) else {
            return None;
        };
        let m = self.model;
        let a = m.md.methods.get(m.unique(one)?)?;
        let b = m.md.methods.get(m.unique(two)?)?;
        let [p] = b.parameters.as_slice() else {
            return None;
        };
        if a.flags & 0xc57 != 6
            || b.flags & 0xc57 != 1
            || a.declaring_type != b.declaring_type
            || a.declaring_type == m.md.methods[self.id].declaring_type
            || a.generic_container != -1
            || b.generic_container != -1
            || !a.parameters.is_empty()
            || m.info(a.return_type as u32)?.kind != 1
            || m.info(b.return_type as u32)?.kind != 1
        {
            return None;
        }
        let root = arg.read(reg as Reg)?;
        let ty = m.info(self.analysis.ty(root)? as u32)?;
        if ty.by_ref || ty.kind != 0x12 || ty.definition != Some(a.declaring_type) {
            return None;
        }
        let d = m.md.types.get(a.declaring_type as usize)?;
        if d.method_count > 1024 || d.flags & 0x30 != 0 || d.bitfield & 1 != 0 {
            return None;
        }
        let owner = exact::public_type(d)?;
        let Access::Member(id, member) = self.analysis.access(m, load, 0, 4)? else {
            return None;
        };
        let source = m.info(member.ty as u32)?;
        let target = m.info(p.type_index as u32)?;
        if id != root
            || !matches!(source.kind, 8 | 9)
            || target.kind != source.kind
            || target.by_ref
            || source.by_ref
            || first.read(0)? != arg.written(0)?
            || again.read(reg as Reg)? != root
            || last.read(0)? != again.written(0)?
            || last.read(1)? != load.written(1)?
            || [arg.written(0)?, again.written(0)?, load.written(1)?]
                .iter()
                .any(|&id| self.g.uses[id as usize] != 1)
            || [first, last]
                .iter()
                .flat_map(|s| &s.outputs)
                .any(|&(r, id)| r != MEM && self.g.uses[id as usize] != 0)
        {
            return None;
        }
        let mut matched = None;
        for i in 0..d.method_count {
            let Some((f, body)) = implementation(m, d, i, 7, 6) else {
                continue;
            };
            if m.info(f.return_type as u32)?.kind != 1
                || f.name.is_empty()
                || ident(&f.name) != f.name
            {
                continue;
            }
            let start = m.addresses[d.method_start.checked_add(i)? as usize]?;
            if start == one || start == two || !wrapper(body, start, one, two, field) {
                continue;
            }
            if matched.is_some() {
                return None;
            }
            matched = Some(&f.name);
        }
        let name = matched?;
        let value = self.values.get(root as usize)?;
        if !value.starts_with("__")
            || !value
                .bytes()
                .all(|b| b.is_ascii_alphanumeric() || b == b'_')
        {
            return None;
        }
        Some(format!("(({owner})(object){value}).{name}();"))
    }
}

#[cfg(test)]
mod tests;
