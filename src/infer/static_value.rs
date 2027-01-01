//! Inlined public getters of private static scalars and readonly floating-point aggregates.
//! A compatible signature alone does not authorize a private field read.
mod outlined;
mod scalar;
mod snapshot;
use super::*;
use crate::guard::class::pointer;
use std::sync::OnceLock;

#[derive(Clone, Copy)]
struct Getter {
    property: usize,
    slot: u64,
    offset: i64,
}

// Build the property index only on demand. Never run inference or the
// emitter on another method while looking up one of its accessors.
#[derive(Default)]
pub(crate) struct StaticGetters(OnceLock<HashMap<u32, OnceLock<Vec<Getter>>>>);

impl StaticGetters {
    fn entries(&self, m: &Model<'_>, owner: u32) -> Option<&[Getter]> {
        let index = self.0.get_or_init(|| {
            m.md.types
                .iter()
                .enumerate()
                .filter(|(_, d)| {
                    d.property_count != 0
                        && ((d.bitfield & 3 == 1 && d.flags & 0x10003f == 0x100009)
                            || scalar::owner(d))
                        && d.generic_container == -1
                })
                .map(|(i, _)| (i as u32, OnceLock::new()))
                .collect()
        });
        let entries = index.get(&owner)?.get_or_init(|| {
            let d = m.typedef(owner);
            if d.property_count > 256
                || (!scalar::owner(d) && m.hfa_members(d.byval_type).is_none())
            {
                return Vec::new();
            }
            let start = d.property_start as usize;
            (start..start + d.property_count as usize)
                .filter_map(|p| getter(m, owner, p))
                .collect()
        });
        Some(entries)
    }
    fn lookup(&self, m: &Model<'_>, owner: u32, slot: u64, offset: i64) -> Option<usize> {
        let mut matches = self
            .entries(m, owner)?
            .iter()
            .filter(|e| e.slot == slot && e.offset == offset);
        let property = matches.next()?.property;
        matches.next().is_none().then_some(property)
    }
}

fn getter(m: &Model<'_>, owner: u32, property: usize) -> Option<Getter> {
    let d = m.typedef(owner);
    let p = m.md.properties.get(property)?;
    if p.get < 0
        || p.get as u32 >= d.method_count
        || p.set >= 0 && !scalar::owner(d)
        || p.name.is_empty()
        || crate::model::ident(&p.name) != p.name
    {
        return None;
    }
    let id = d.method_start.checked_add(p.get as u32)? as usize;
    let f = m.md.methods.get(id)?;
    if f.declaring_type != owner
        || f.flags & 0xc57 != 0x816
        || f.impl_flags & 0x20 != 0
        || f.generic_container != -1
        || !f.parameters.is_empty()
        || f.name.strip_prefix("get_") != Some(&p.name)
    {
        return None;
    }
    let result = m.info(f.return_type as u32)?;
    if result.by_ref
        || (!scalar::owner(d) && (result.kind != 0x11 || result.definition != Some(owner)))
    {
        return None;
    }
    let data = m.body_with_frame(id, 24).ok()?;
    let frame = data.frame.ok()?;
    let (start, bytes) = (data.start, data.bytes);
    if m.unique(start) != Some(id)
        || frame.start != start
        || frame.end != start + bytes.len() as u64
        || frame.has_lsda()
    {
        return None;
    }
    let (shape, returns) = if scalar::owner(d) {
        let (_, reg) = scalar::shape(result.kind)?;
        (GetterShape::Scalar(result.kind), 1u128 << reg)
    } else {
        let (bits, lanes) = m.hfa(f.return_type)?;
        if !(2..=4).contains(&lanes) || !matches!(bits, 32 | 64) {
            return None;
        }
        (
            GetterShape::Aggregate(bits, lanes),
            ((1 << lanes) - 1) << 32,
        )
    };
    let g = Graph::build(start, bytes, |_| 1, returns).ok()?;
    if g.steps.len() * 4 != bytes.len()
        || g.steps
            .iter()
            .enumerate()
            .any(|(i, s)| s.ins.pc != start + 4 * i as u64)
    {
        return None;
    }
    let facts = crate::usage::analyze(&g, m);
    if crate::guard::detect(&g, m, &facts, &crate::stack::Plan::default())?.count != 1 {
        return None;
    }
    let (klass, offset) = body(&g, statics_offset(m.md.version)?, shape, |addr| {
        m.native.bss_flag(addr)
    })?;
    if facts.classes.get(&klass) != Some(&d.byval_type) {
        return None;
    }
    let slot = *facts.class_slots.get(&klass)?;
    Some(Getter {
        property,
        slot,
        offset,
    })
}

enum GetterShape {
    Scalar(u8),
    Aggregate(u8, u8),
}

// Account for every instruction, including callee-saved registers and
// both paths of the single metadata publication. The call must initialize
// the very slot that is later dereferenced, not another slot of the same type.
fn body(
    g: &Graph,
    storage: i64,
    shape: GetterShape,
    bss: impl Fn(u64) -> bool,
) -> Option<(Id, i64)> {
    let [entry, init, join] = g.blocks.as_slice() else {
        return None;
    };
    let [push, save, page, base, test, slot, _] = &g.steps[entry.ops.clone()] else {
        return None;
    };
    let [again, arg, call, one, store] = &g.steps[init.ops.clone()] else {
        return None;
    };
    let [class, restore, area, values, more @ .., pop, ret] = &g.steps[join.ops.clone()] else {
        return None;
    };
    let a = (save.ins.word & 31) as u8;
    let b = ((save.ins.word >> 10) & 31) as u8;
    if push.ins.word != 0xf81e0ffe
        || pop.ins.word != 0xf84207fe
        || ret.ins.word != 0xd65f03c0
        || save.ins.word & !0x7c1f != 0xa90103e0
        || restore.ins.word != save.ins.word | 0x400000
        || !(19..=28).contains(&a)
        || !(19..=28).contains(&b)
        || a == b
    {
        return None;
    }
    let page_addr = |s: &Step| {
        if s.ins.mnemonic != "adrp" {
            return None;
        }
        u64::from_str_radix(s.ins.operands.get(1)?.strip_prefix("#0x")?, 16).ok()
    };
    let flag = page_addr(page)?.checked_add_signed(test.ins.memory.as_ref()?.offset)?;
    let (cached, from, disp) = pointer(slot)?;
    let (actual, source, delta) = pointer(arg)?;
    let (klass, using, zero) = pointer(class)?;
    let (ptr, receiver, off) = pointer(area)?;
    let scratch = |s: &Step| (s.ins.word & 31) < 18;
    if !bss(flag)
        || !matches!(call.ins.flow, Flow::Call(_))
        || !scratch(one)
        || store.ins.mnemonic != "strb"
        || test.read(b) != page.written(b)
        || !scratch(test)
        || !scratch(class)
        || !scratch(area)
        || page.written(b).is_none()
        || base.written(a) != Some(from)
        || page_addr(base)? != page_addr(again)?
        || again.written(0) != Some(source)
        || arg.written(0) != Some(actual)
        || slot.written(a) != Some(cached)
        || disp != delta
        || using != cached
        || zero != 0
        || receiver != klass
        || off != storage
    {
        return None;
    }
    let off = match shape {
        GetterShape::Scalar(kind) if more.is_empty() && scalar::returns(values, kind) => {
            scalar::offset(values, ptr, scalar::shape(kind)?.0)?
        }
        GetterShape::Scalar(_) => return None,
        GetterShape::Aggregate(bits, lanes) => result(values, more, ptr, bits, lanes)?,
    };
    Some((klass, off))
}

fn result(values: &Step, more: &[Step], ptr: Id, bits: u8, lanes: u8) -> Option<i64> {
    let mem = values.ins.memory.as_ref()?;
    let r = if bits == 32 { "s" } else { "d" };
    if values.ins.mnemonic != "ldp"
        || mem.writeback
        || mem.post_index
        || mem.index.is_some()
        || mem.offset < 0
        || values.read(reg(&mem.base)?) != Some(ptr)
        || values.ins.operands[0] != format!("{r}0")
        || values.ins.operands[1] != format!("{r}1")
    {
        return None;
    }
    match (lanes, more) {
        (2, []) => {}
        (3 | 4, [tail]) if tail_read(tail, ptr, mem.offset, i64::from(bits / 8), lanes, true) => {}
        _ => return None,
    }
    Some(mem.offset)
}

// A second instruction must complete the same aggregate with no gap,
// duplicate, intervening instruction, control-flow entry or base update.
fn remaining_lanes(offset: i64, bytes: i64, lanes: u8, lane: u8) -> Option<(i64, u8)> {
    match (lanes, lane) {
        (3 | 4, 0) => Some((offset.checked_add(2 * bytes)?, 2)),
        (3, 1) | (4, 2) => Some((offset.checked_sub(i64::from(lane) * bytes)?, 0)),
        _ => None,
    }
}
fn tail_read(s: &Step, base: Id, offset: i64, bytes: i64, lanes: u8, abi: bool) -> bool {
    remaining_lanes(offset, bytes, lanes, 0)
        .is_some_and(|(next, _)| continuation(s, base, next, bytes, lanes, abi))
}
fn continuation(s: &Step, base: Id, offset: i64, bytes: i64, lanes: u8, abi: bool) -> bool {
    let Some(mem) = &s.ins.memory else {
        return false;
    };
    let Some(r) = reg(&mem.base) else {
        return false;
    };
    if mem.index.is_some()
        || mem.writeback
        || mem.post_index
        || s.read(r) != Some(base)
        || offset != mem.offset
    {
        return false;
    }
    let n = match (lanes, s.ins.mnemonic.as_str()) {
        (3, "ldr" | "ldur") => 1,
        (4, "ldp") => 2,
        _ => return false,
    };
    let Some(dst) = s.ins.operands.get(..n) else {
        return false;
    };
    let letter = if bytes == 4 { 's' } else { 'd' };
    (n == 1 || dst[0] != dst[1])
        && dst.iter().enumerate().all(|(i, v)| {
            v.starts_with(letter) && reg(v).is_some_and(|r| !abi || r == 34 + i as u8)
        })
}

#[derive(Clone, Copy)]
pub(crate) struct Read {
    pub owner: u32,
    pub property: usize,
    pub pc: u64,
    pub group: Id,
    pub lane: u8,
    pub first: Field,
    pub second: Option<Field>,
    pub transfer: Option<snapshot::Transfer>,
}
// LDP S/D, signed offset, no writeback.
pub(super) fn float_pair(word: u32) -> bool {
    word & 0xbfc0_0000 == 0x2d40_0000
}

type Projection = (u32, usize, [Field; 4], u8);

impl Analysis {
    pub(crate) fn track_static_values(
        &mut self,
        g: &Graph,
        m: &Model<'_>,
        method: usize,
        facts: &Facts,
        compatible: impl Fn(Id, u8) -> bool,
    ) {
        if facts.class_slots.is_empty() {
            return;
        }
        if self.has_float_pair {
            self.track_pairs(g, m, method, facts, &compatible);
        }
        self.track_fragments(g, m, method, facts, compatible);
    }

    fn track_pairs(
        &mut self,
        g: &Graph,
        m: &Model<'_>,
        method: usize,
        facts: &Facts,
        compatible: impl Fn(Id, u8) -> bool,
    ) {
        for b in &g.blocks {
            for i in b.ops.clone() {
                let s = &g.steps[i];
                if !float_pair(s.ins.word) || self.static_reads.contains_key(&s.ins.pc) {
                    continue;
                }
                let Some((bytes, 2)) = crate::stack::layout(&s.ins) else {
                    continue;
                };
                let Some(((owner, property, parts, lanes), lane)) =
                    self.static_pair(m, s, bytes, m.md.methods[method].declaring_type, facts)
                else {
                    continue;
                };
                // Scalar loads clear the high bits of their vector register.
                // Projections preserve a value, not other views of those bits.
                let valid = |step: &Step, count: usize| {
                    step.ins.operands[..count].iter().all(|v| {
                        reg(v)
                            .and_then(|r| step.written(r))
                            .is_some_and(|id| compatible(id, (bytes * 8) as u8))
                    })
                };
                if !valid(s, 2) {
                    continue;
                }
                let pc = s.ins.pc;
                let Some(group) = reg(&s.ins.operands[0]).and_then(|r| s.written(r)) else {
                    continue;
                };
                let first = Read {
                    group,
                    owner,
                    property,
                    pc,
                    lane,
                    first: parts[lane as usize],
                    second: Some(parts[lane as usize + 1]),
                    transfer: None,
                };
                if lanes != 2 {
                    if i + 1 >= b.ops.end {
                        continue;
                    }
                    let Some(mem) = &s.ins.memory else { continue };
                    let Some(base) = reg(&mem.base).and_then(|r| s.read(r)) else {
                        continue;
                    };
                    let tail = &g.steps[i + 1];
                    // The pair may hold the high lanes. In that case the
                    // final load must supply exactly the adjacent low lanes.
                    let Some((offset, rest)) = remaining_lanes(mem.offset, bytes, lanes, lane)
                    else {
                        continue;
                    };
                    if !continuation(tail, base, offset, bytes, lanes, false)
                        || !valid(tail, usize::from(lanes - 2))
                        || s.read(crate::graph::MEM) != tail.read(crate::graph::MEM)
                    {
                        continue;
                    }
                    self.static_reads.insert(
                        tail.ins.pc,
                        Read {
                            lane: rest,
                            first: parts[rest as usize],
                            second: (lanes == 4).then_some(parts[rest as usize + 1]),
                            ..first
                        },
                    );
                }
                self.static_reads.insert(pc, first);
            }
        }
    }

    fn static_pair(
        &self,
        m: &Model<'_>,
        s: &Step,
        bytes: i64,
        caller: u32,
        facts: &Facts,
    ) -> Option<(Projection, u8)> {
        if s.ins.mnemonic != "ldp" || !matches!(bytes, 4 | 8) {
            return None;
        }
        let r = if bytes == 4 { 's' } else { 'd' };
        let args = s.ins.operands.get(..2)?;
        if args[0] == args[1] || !args.iter().all(|v| v.starts_with(r) && reg(v).is_some()) {
            return None;
        }
        let a = self.memory(s, 0, bytes)?;
        let Tag::Statics(ty) = self.tags[a.root as usize] else {
            return None;
        };
        let source = self.loads.get(&a.root)?;
        let slot = *facts.class_slots.get(&source.root)?;
        if source.offset != statics_offset(m.md.version)?
            || source.index.is_some()
            || facts.classes.get(&source.root) != Some(&ty)
            || a.index.is_some()
            || a.offset < 0
            || s.ins.memory.as_ref()?.writeback
        {
            return None;
        }
        let f = super::nested::enclosing(fields(m, ty)?, a.offset, bytes * 2, true)?;
        let projection = Self::static_projection(m, ty, slot, f.offset, bytes, caller)?;
        let lane = if a.offset == f.offset {
            0
        } else {
            let high = projection.3 - 2;
            if f.offset.checked_add(bytes * i64::from(high))? != a.offset {
                return None;
            }
            high
        };
        Some((projection, lane))
    }

    fn static_projection(
        m: &Model<'_>,
        ty: i32,
        slot: u64,
        offset: i64,
        bytes: i64,
        caller: u32,
    ) -> Option<Projection> {
        let owner = m.info(ty as u32)?.definition?;
        let d = m.md.types.get(owner as usize)?;
        if owner == caller
            || d.declaring_type >= 0
            || d.generic_container != -1
            || d.byval_type != ty
            || d.flags & 0x10003f != 0x100009
            || d.bitfield & 3 != 1
        {
            return None;
        }
        let fs = fields(m, ty)?;
        let f = super::nested::enclosing(fs, offset, bytes * 2, true)?;
        let (bits, lanes) = m.hfa(f.ty)?;
        if !(2..=4).contains(&lanes)
            || bits != (bytes * 8) as u8
            || f.offset != offset
            || f.width != i64::from(lanes) * bytes
            || super::nested::enclosing(fs, offset, f.width, true)?.number != f.number
        {
            return None;
        }
        let t = m.info(f.ty as u32)?;
        if t.attributes & 0x77 != 0x31 || t.kind != 0x11 || t.by_ref || t.definition != Some(owner)
        {
            return None;
        }
        let leaf = |at| {
            let field = super::container(fs, at, bytes)?;
            let t = m.info(field.ty as u32)?;
            (field.offset == at
                && field.width == bytes
                && t.attributes & 7 == 6
                && !t.by_ref
                && matches!((t.kind, bytes), (12, 4) | (13, 8)))
            .then_some(field)
        };
        let mut parts = [leaf(16)?; 4];
        for (i, p) in parts
            .iter_mut()
            .take(usize::from(lanes))
            .enumerate()
            .skip(1)
        {
            *p = leaf(16 + bytes * i as i64)?;
        }
        let prop = m.static_getters.lookup(m, owner, slot, offset)?;
        Some((owner, prop, parts, lanes))
    }
}

#[cfg(test)]
mod tests;
