//! Restore a whole value only from a complete, contiguous transfer.
//! A D-register holding two binary32 fields is never a double conversion.
#[cfg(test)]
mod tests;
mod typing;
use super::*;
use crate::graph::{Block, Phi, SP};
use std::collections::HashMap;
use typing::allocation_length;

#[derive(Clone, Copy)]
enum Index {
    Fixed(i64),
    Signed(Id),
    Counter(Id),
}

struct Element {
    base: Id,
    index: Index,
    ty: i32,
}

enum Action {
    Capture(Element, String),
    Write(Element, String),
    Result(Element, [Id; 3]),
    Skip,
}

#[derive(Default)]
pub(super) struct Plan {
    actions: HashMap<usize, Action>,
    elements: HashMap<i32, String>,
    pub retired: Vec<Id>,
    pub types: HashMap<Id, String>,
}

fn find(g: &Graph, start: usize, before: usize, id: Id) -> Option<usize> {
    (start..before)
        .rev()
        .take(32)
        .find(|&i| g.steps[i].outputs.iter().any(|&(_, out)| out == id))
}

fn shape(m: &Model<'_>, a: &crate::infer::Analysis, base: Id, size: i64) -> Option<i32> {
    let t = m.info(a.ty(base)? as u32)?;
    if t.kind != 0x1d || t.by_ref {
        return None;
    }
    let value = m.native.type_at(t.data)?;
    if value.kind != 0x11 || value.by_ref || !crate::layout::complete_value(m, value, size) {
        return None;
    }
    let d = m.md.types.get(value.definition? as usize)?;
    let (bits, lanes) = m.hfa(d.byval_type)?;
    if bits != 32 || i64::from(lanes) * 4 != size {
        return None;
    }
    m.hfa_members(d.byval_type)?;
    exact::public_type(d)?;
    Some(d.byval_type)
}

// The two transfers have one base, no writeback, matching widths and
// disjoint contiguous spans. Do not accept a store into another element.
fn span(pair: &[Step], load: bool) -> Option<(Id, i64, i64, [Id; 2])> {
    let [p, q] = pair else { return None };
    let chunk = |s: &Step| {
        let entry = s.ins.memory.as_ref()?;
        if entry.writeback
            || entry.post_index
            || entry.index.is_some()
            || !matches!(
                (load, s.ins.mnemonic.as_str()),
                (true, "ldr" | "ldur") | (false, "str" | "stur")
            )
        {
            return None;
        }
        let (width, 1) = crate::stack::layout(&s.ins)? else {
            return None;
        };
        let r = reg(s.ins.operands.first()?)?;
        let id = if load { s.written(r)? } else { s.read(r)? };
        Some((s.read(reg(&entry.base)?)?, entry.offset, width, id))
    };
    let (a, off, w, x) = chunk(p)?;
    let (b, tail, v, y) = chunk(q)?;
    (a == b
        && w == 8
        && matches!(v, 4 | 8)
        && tail == off + 8
        && x != y
        && p.ins.pc + 4 == q.ins.pc)
        .then_some((a, off, w + v, [x, y]))
}

impl Writer<'_> {
    // Restrict the scaled form to ADD Xb,Xarray,#header followed by
    // signed 32-bit index * stride. Both pointer uses must be accounted for.
    fn element(
        &self,
        b: &Block,
        i: usize,
        base: Id,
        off: i64,
        size: i64,
        skip: &mut Vec<usize>,
    ) -> Option<Element> {
        let a = &self.analysis;
        let g = self.g;
        if off >= 32 && (off - 32) % size == 0 {
            let base = a.root(base);
            let ty = shape(self.model, a, base, size)?;
            return Some(Element {
                base,
                index: Index::Fixed((off - 32) / size),
                ty,
            });
        }
        if off != 0 || g.uses[base as usize] != 2 {
            return None;
        }
        let j = find(g, b.ops.start, i, base)?;
        let product = &g.steps[j];
        let wide = match product.ins.word & 0xffe0_8000 {
            0x9b00_0000 => true,  // MADD
            0x9b20_0000 => false, // SMADDL
            _ => return None,
        };
        let arg = |n: usize| product.read(reg(product.ins.operands.get(n)?)?);
        let addr = arg(3)?;
        let k = find(g, b.ops.start, j, addr)?;
        let add = &g.steps[k];
        if add.ins.word & 0xffff_fc00 != 0x9100_8000 {
            return None;
        }
        let base = a.root(add.read(((add.ins.word >> 5) & 31) as Reg)?);
        let ty = shape(self.model, a, base, size)?;
        let stride = |id| {
            find(g, b.ops.start, j, id)
                .map(|k| g.steps[k].ins.word)
                .is_some_and(|w| w & 0x7fff_ffe0 == 0x5280_0000 | (size as u32) << 5)
        };
        let (x, y) = (arg(1)?, arg(2)?);
        let mut idx = if stride(y) {
            x
        } else if stride(x) {
            y
        } else {
            return None;
        };
        if wide {
            let ext = &g.steps[find(g, b.ops.start, j, idx)?];
            if ext.ins.word & 0xffff_fc00 != 0x9340_7c00 {
                return None;
            }
            idx = ext.read(((ext.ins.word >> 5) & 31) as Reg)?;
        }
        // A numeric conversion of an arbitrary alias (notably a
        // floating-point bit pattern in a GPR) could change the index.
        // Require an integer input or a word offset from an array length.
        let arg = self
            .argument_types
            .get(idx as usize)
            .copied()
            .flatten()
            .and_then(|ty| self.model.info(ty as u32));
        if !arg.is_some_and(|t| !t.by_ref && matches!(t.kind, 8 | 9)) {
            let at = find(g, b.ops.start, j, idx)?;
            let sub = &g.steps[at];
            if sub.ins.word & 0xbfc0_0000 != 0x1100_0000 {
                return None;
            }
            let len = sub.read(((sub.ins.word >> 5) & 31) as Reg)?;
            let load = &g.steps[find(g, 0, at, len)?];
            let (width, 1) = crate::stack::layout(&load.ins)? else {
                return None;
            };
            if !matches!(width, 4 | 8)
                || !matches!(
                    a.access(self.model, load, 0, width),
                    Some(crate::infer::Access::Length(_))
                )
            {
                return None;
            }
        }
        skip.push(j);
        Some(Element {
            base,
            index: Index::Signed(idx),
            ty,
        })
    }

    fn transfer(&self, b: &Block, i: usize, plan: &mut Plan) -> Option<()> {
        let g = self.g;
        let (from, off, size, values) = span(g.steps.get(i..i + 2)?, true)?;
        if values.iter().any(|&id| g.uses[id as usize] != 1) {
            return None;
        }
        let mut skip = Vec::new();
        let src = self.element(b, i, from, off, size, &mut skip)?;
        let mut j = i + 2;
        // Address arithmetic and integer compares may be interleaved. No
        // other memory action, call, trap or control-flow boundary may be.
        while j + 2 <= b.ops.end
            && j <= i + 6
            && matches!(
                g.steps[j].ins.mnemonic.as_str(),
                "cmp" | "sub" | "add" | "smaddl" | "madd" | "sxtw"
            )
        {
            j += 1
        }
        if j + 2 > b.ops.end || j > i + 6 {
            return None;
        }
        let (to, off, bytes, out) = span(&g.steps[j..j + 2], false)?;
        if size != bytes || out != values || g.steps[i].read(MEM)? != g.steps[j].read(MEM)? {
            return None;
        }
        let dst = self.element(b, j, to, off, size, &mut skip)?;
        if dst.ty != src.ty {
            return None;
        }
        skip.extend([i + 1, j + 1]);
        if skip
            .iter()
            .chain([&i, &j])
            .any(|at| plan.actions.contains_key(at))
        {
            return None;
        }
        for at in skip {
            plan.actions.insert(at, Action::Skip);
        }
        let temp = ident_of(reg(g.steps[i].ins.operands.first()?)?, values[0]);
        plan.actions.insert(i, Action::Capture(src, temp.clone()));
        plan.actions.insert(j, Action::Write(dst, temp));
        Some(())
    }

    fn cursor_store(&self, head: usize, p: &Phi, plan: &mut Plan) -> Option<()> {
        let g = self.g;
        let a = &self.analysis;
        let m = self.model;
        let [x, y] = *g.blocks[head].preds.as_slice() else {
            return None;
        };
        let (entry, latch) = (x.min(y), x.max(y));
        if entry >= head
            || latch <= head
            || latch - head > 12
            || p.reg >= SP
            || p.args.len() != 2
            || g.uses[p.id as usize] != 2
        {
            return None;
        }
        let input = |q: &Phi, k| q.args.iter().find(|(b, _)| *b == Some(k)).map(|x| x.1);
        let incoming = input(p, entry)?;
        let outgoing = input(p, latch)?;
        if g.uses[incoming as usize] != 1 || g.uses[outgoing as usize] != 1 {
            return None;
        }
        let pre = &g.blocks[entry];
        let start = find(g, pre.ops.start, pre.ops.end, incoming)?;
        let init = &g.steps[start];
        if init.ins.word & 0xffc0_0000 != 0x9100_0000 {
            return None;
        }
        let base = a.root(init.read(((init.ins.word >> 5) & 31) as Reg)?);
        let off = i64::from((init.ins.word >> 10) & 4095) - 32;
        let b = &g.blocks[latch];
        if b.preds != [latch - 1] || g.blocks[latch - 1].edges.get(1) != Some(&b.start) {
            return None;
        }
        let index = cursors::checked_index(g, m, a, &g.blocks[latch - 1], base, true)?;
        let q = g.blocks[head]
            .phis
            .iter()
            .find(|q| q.id == index && q.args.len() == 2)?;
        let zero = find(g, pre.ops.start, pre.ops.end, input(q, entry)?)?;
        if !matches!(
            g.steps[zero].ins.word & !31,
            0xaa1f_03e0 | 0x2a1f_03e0 | 0x5280_0000 | 0xd280_0000
        ) {
            return None;
        }
        let next = cursors::advance(q, latch, &g.steps[b.ops.clone()], 1)?;
        let last = find(g, b.ops.start, b.ops.end, outgoing)?;
        if last <= b.ops.start {
            return None;
        }
        let (size, lanes) = writeback(&g.steps[last - 1..=last], p, off)?;
        let ty = shape(m, a, base, size)?;
        // Accept a single, directly bound HFA return with all original
        // lanes still available at the write. Calls remain in place.
        let site = find(g, g.blocks[head].ops.start, last - 1, lanes[0])?;
        let call = &g.steps[site];
        let Flow::Call(target) = call.ins.flow else {
            return None;
        };
        let sig = m.md.methods.get(m.unique(target)?)?;
        let ret = m.info(sig.return_type as u32)?;
        if ret.by_ref
            || ret.kind != 0x11
            || ret.definition != m.info(ty as u32)?.definition
            || m.helpers.contains_key(&target)
            || sig.generic_container >= 0
            || self.analysis.specialized.contains_key(&call.ins.pc)
            || self.stack.returned_copies.contains_key(&call.ins.pc)
            || self
                .analysis
                .forwarded_interfaces
                .contains_key(&call.ins.pc)
            || lanes
                .iter()
                .enumerate()
                .any(|(j, &v)| call.written(V0 + j as u8) != Some(v))
        {
            return None;
        }
        if lanes.iter().any(|&id| g.uses[id as usize] != 1) {
            return None;
        }
        let name = exact::public_type(m.typedef(ret.definition?))?;
        if [start, last - 1, last]
            .iter()
            .any(|i| plan.actions.contains_key(i))
        {
            return None;
        }
        plan.retired.push(p.id);
        plan.types.insert(lanes[0], name);
        if bounded_counter(g, head, latch, q, next) {
            plan.types.insert(index, "int".into());
        }
        plan.actions.insert(start, Action::Skip);
        plan.actions.insert(
            last - 1,
            Action::Result(
                Element {
                    base,
                    index: Index::Counter(index),
                    ty,
                },
                lanes,
            ),
        );
        plan.actions.insert(last, Action::Skip);
        Some(())
    }

    pub(super) fn value_arrays(&self) -> Plan {
        let mut plan = Plan::default();
        for (head, b) in self.g.blocks.iter().enumerate() {
            for i in b.ops.start..b.ops.end.saturating_sub(3) {
                let s = &self.g.steps[i];
                if s.ins.op == Op::Load
                    && s.ins
                        .operands
                        .first()
                        .is_some_and(|d| d.starts_with(['x', 'd']))
                {
                    self.transfer(b, i, &mut plan);
                }
            }
            for p in &b.phis {
                if !self.cursors.contains_key(&p.id) {
                    self.cursor_store(head, p, &mut plan);
                }
            }
        }
        if !plan.actions.is_empty() {
            plan.type_locals(self);
        }
        plan
    }
}

// A pair followed immediately by a post-indexed scalar store covers three
// adjacent fields. Offsets are relative to the old, not the updated pointer.
fn writeback(pair: &[Step], p: &Phi, off: i64) -> Option<(i64, [Id; 3])> {
    let [xy, z] = pair else { return None };
    let m = xy.ins.memory.as_ref()?;
    let n = z.ins.memory.as_ref()?;
    if xy.ins.mnemonic != "stp"
        || z.ins.mnemonic != "str"
        || xy.ins.pc + 4 != z.ins.pc
        || m.writeback
        || m.post_index
        || m.index.is_some()
        || !n.writeback
        || !n.post_index
        || n.index.is_some()
        || n.offset != 12
        || off != 8
        || m.offset != -off
        || xy.read(reg(&m.base)?)? != p.id
        || z.read(reg(&n.base)?)? != p.id
        || xy.written(MEM)? != z.read(MEM)?
        || !xy.ins.operands[0].starts_with('s')
        || !xy.ins.operands[1].starts_with('s')
        || !z.ins.operands[0].starts_with('s')
    {
        return None;
    }
    let a = xy.read(reg(&xy.ins.operands[0])?)?;
    let b = xy.read(reg(&xy.ins.operands[1])?)?;
    let c = z.read(reg(&z.ins.operands[0])?)?;
    Some((n.offset, [a, b, c]))
}

impl Plan {
    pub(super) fn emit(&self, w: &mut Writer<'_>, i: usize, c: &mut Code) -> bool {
        let Some(action) = self.actions.get(&i) else {
            return false;
        };
        let e = match action {
            Action::Skip => return true,
            Action::Capture(e, _) | Action::Write(e, _) | Action::Result(e, _) => e,
        };
        let ty = &self.elements[&e.ty];
        let array = &w.values[e.base as usize];
        let subscript = match e.index {
            Index::Fixed(k) => k.to_string(),
            Index::Signed(id) => format!("unchecked((int)({}))", w.values[id as usize]),
            Index::Counter(id) if w.array_types.contains_key(&id) => w.values[id as usize].clone(),
            Index::Counter(id) => format!("(long){}", w.values[id as usize]),
        };
        let place = if w.array_types.contains_key(&e.base) || e.base < 31 {
            format!("{}[{subscript}]", guarded(array))
        } else {
            format!("(({ty}[])(object)({array}))[{subscript}]")
        };
        match action {
            Action::Capture(_, name) => {
                let _ = writeln!(w.decls, "    {ty} {name};");
                c.body.push(format!("{name} = {place};"));
            }
            Action::Write(_, name) => c.body.push(format!("{place} = {name};")),
            Action::Result(_, lanes) => {
                let record = w
                    .aggregates
                    .get(&lanes[0])
                    .map(|(_, v)| v.clone())
                    .unwrap_or_else(|| {
                        // Another emitter can provide individual scalar expressions.
                        let fields = w.model.hfa_members(e.ty).expect("verified HFA");
                        let values = fields
                            .iter()
                            .zip(lanes)
                            .map(|(field, &id)| {
                                format!("{field} = (float)({})", w.values[id as usize])
                            })
                            .collect::<Vec<_>>()
                            .join(", ");
                        format!("new {ty} {{ {values} }}")
                    });
                c.body.push(format!("{place} = {record};"));
            }
            Action::Skip => unreachable!(),
        }
        true
    }
}

// For an array length the runtime explicitly consumes the low 32 bits.
// Keep the original low flags and perform the shift at that exact width.
fn inserted_length(field: crate::arm64::Bitfield, old: u128, source: &str) -> Option<String> {
    let (from, to, width) = field.range();
    if field.kind != crate::arm64::FieldKind::Insert
        || field.bits != 32
        || from != 0
        || to == 0
        || to + width != 32
    {
        return None;
    }
    let low = field.eval(0, old as u64);
    Some(format!("unchecked(((uint)({source}) << {to}) | {low}U)"))
}
impl Writer<'_> {
    pub(super) fn inserted_array_length(&self, s: &Step, r: Reg, source: &str) -> Option<String> {
        if r != 1 || !allocation_length(self.model, self.g, self.at) {
            return None;
        }
        inserted_length(s.ins.bitfield?, self.constants.bits(s.read(r)?)?, source)
    }
}

// A zero-based counter guarded by a test against the array length
// before each increment cannot outgrow the Length property. The proof
// does not cover another pointer calculation, escaping value or phi use.
fn bounded_counter(g: &Graph, head: usize, latch: usize, p: &Phi, next: Id) -> bool {
    let start = g.blocks[head].ops.start;
    let stop = g.blocks[latch].ops.end;
    if stop - start > 128 {
        return false;
    }
    let guard = g.blocks[latch - 1].ops.end - 2;
    let mut seen = 0;
    let mut updates = 1; // next feeds the proven back edge
    for (i, s) in g.steps.iter().enumerate().take(stop).skip(start) {
        if s.read(p.reg) == Some(p.id) {
            if i != guard
                && s.written(p.reg) != Some(next)
                && !(s.ins.mnemonic == "scvtf" && s.ins.operands[1].starts_with('w'))
            {
                return false;
            }
            seen += 1;
        }
        if s.read(p.reg) == Some(next) {
            if s.ins.word & 0xffe0_fc1f != 0xeb00_001f
                || i + 1 >= stop
                || g.steps[i + 1].ins.word & 0xff00_001e != 0x5400_0000
            {
                return false;
            }
            updates += 1;
        }
    }
    seen == g.uses[p.id as usize] && updates == g.uses[next as usize]
}
