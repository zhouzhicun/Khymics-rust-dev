//! Prove a loop-carried array pointer as an element index. Only address
//! arithmetic disappears. Every load, field write, call and explicit guard
//! remains at its own instruction with the original field order.
mod typing;
use super::*;
use crate::graph::{Block, Phi, SP};
use crate::semantic::memory::Address;
use std::collections::HashMap;
use std::ops::Range;

#[derive(Default)]
pub(super) struct Plan {
    actions: HashMap<usize, Action>,
    pub(super) retired: Vec<Id>,
}

enum Action {
    Skip,
    Lanes {
        base: Id,
        counter: Id,
        name: String,
        fields: Vec<String>,
        bits: u8,
    },
    HighWord {
        len: Id,
        result: Reg,
    },
}

fn input(phi: &Phi, b: usize) -> Option<Id> {
    phi.args
        .iter()
        .find(|(pred, _)| *pred == Some(b))
        .map(|&(_, v)| v)
}

fn at(g: &Graph, range: Range<usize>, value: Id) -> Option<usize> {
    range
        .rev()
        .take(128)
        .find(|&i| g.steps[i].outputs.iter().any(|&(_, dst)| dst == value))
}
fn read(s: &Step, bit: u32) -> Option<Id> {
    s.read(((s.ins.word >> bit) & 31) as Reg)
}
fn seed(word: u32) -> Option<i64> {
    match word & !31 {
        0xaa1f03e0 | 0x2a1f03e0 => Some(0),
        _ if word & 0x7fe00000 == 0x52800000 => Some(i64::from(word >> 5 & 65535)),
        _ => None,
    }
}
fn delta(s: &Step, id: Id) -> Option<i64> {
    if s.ins.word & 0xffc00000 != 0x91000000 || read(s, 5) != Some(id) {
        return None;
    }
    Some(i64::from((s.ins.word >> 10) & 4095))
}

struct Loop<'a> {
    g: &'a Graph,
    header: &'a Block,
    entry: usize,
    latch: usize,
    range: Range<usize>,
}
impl<'a> Loop<'a> {
    fn new(g: &'a Graph, head: usize) -> Option<Self> {
        let header = &g.blocks[head];
        let [x, y] = *header.preds.as_slice() else {
            return None;
        };
        let (entry, latch) = (x.min(y), x.max(y));
        if entry >= head || latch <= head || latch - head > 16 || header.phis.len() > 48 {
            return None;
        }
        let range = header.ops.start..g.blocks[latch].ops.end;
        if range.len() > 192 || !g.blocks[latch].edges.contains(&header.start)
            // Exclude irreducible loops or an unobserved entry to their body.
            || g.blocks[head+1..=latch].iter().any(|b|b.preds.iter().any(|&pred|!(head..=latch).contains(&pred)))
        {
            return None;
        }
        Some(Self {
            g,
            header,
            entry,
            latch,
            range,
        })
    }
    fn defs(&self, p: &Phi) -> Option<(usize, usize)> {
        if p.reg >= SP || p.args.len() != 2 {
            return None;
        }
        Some((
            at(
                self.g,
                self.g.blocks[self.entry].ops.clone(),
                input(p, self.entry)?,
            )?,
            at(self.g, self.range.clone(), input(p, self.latch)?)?,
        ))
    }
    // A counter can be unrolled into a private offset only if both have the
    // same incoming edge, same number of updates and a 64-bit step of one.
    fn counter(&self, initial: i64) -> Option<Id> {
        self.header.phis.iter().find_map(|p| {
            let (before, after) = self.defs(p)?;
            if seed(self.g.steps[before].ins.word)? != initial
                || delta(&self.g.steps[after], p.id)? != 1
            {
                return None;
            }
            self.range
                .clone()
                .any(|i| {
                    let s = &self.g.steps[i];
                    matches!(
                        s.ins.word & 0xffe0_fc1f,
                        0xeb00_001f | 0xeb20_401f | 0x6b00_001f | 0xeb20_c01f
                    ) && read(s, 5) == Some(p.id)
                })
                .then_some(p.id)
        })
    }
}

struct Record {
    ty: i32,
    name: String,
    stride: i64,
    bits: u8,
}
impl Record {
    fn of(w: &Writer<'_>, base: Id) -> Option<Self> {
        let m = w.model;
        let elem = m
            .native
            .type_at(w.analysis.array_element_address(m, base)?)?;
        let def = m.md.types.get(elem.definition? as usize)?;
        if elem.by_ref || elem.kind != 0x11 || def.flags & 0x18 != 8 || def.bitfield & 3 != 1 {
            return None;
        }
        let ty = def.byval_type;
        let (bits, lanes) = m.hfa(ty)?;
        let stride = i64::from(bits / 8) * i64::from(lanes);
        if lanes < 2
            || crate::layout::width(m, elem) != Some(stride)
            || !crate::layout::complete_value(m, elem, stride)
        {
            return None;
        }
        Some(Self {
            ty,
            name: exact::public_type(def)?,
            stride,
            bits,
        })
    }
}

// The stride is explicit: homogeneous records can contain three lanes,
// so the byte scale is not always representable by a register shift.
struct ElementCursor {
    base: Id,
    counter: Id,
    offset: i64,
    stride: i64,
}
impl ElementCursor {
    fn lane(&self, w: &Writer<'_>, i: usize, writeback: bool) -> Option<Action> {
        let s = &w.g.steps[i];
        let mem = s.ins.memory.as_ref()?;
        let m = w.model;
        let record = Record::of(w, self.base)?;
        if record.stride != self.stride
            || mem.index.is_some()
            || mem.writeback != writeback
            || mem.post_index != writeback
            || !matches!(
                s.ins.mnemonic.as_str(),
                "ldr" | "ldur" | "ldp" | "str" | "stur" | "stp"
            )
            || w.stack.get(&s.ins.pc).is_some()
        {
            return None;
        }
        let (bytes, count) = crate::stack::layout(&s.ins)?;
        let first = Address::plain(self.base)
            .plus(self.offset)?
            .plus(if writeback { 0 } else { mem.offset })?;
        if bytes * 8 != i64::from(record.bits)
            || first.offset < 0
            || first.offset % bytes != 0
            || !(1..=2).contains(&count)
            || first.lane(bytes, count - 1)?.end > record.stride
        {
            return None;
        }
        let write = s.ins.op == Op::Store;
        let names = if write {
            m.writable_hfa_members(record.ty, true)?
        } else {
            m.hfa_members(record.ty)?
        };
        let start = usize::try_from(first.offset / bytes).ok()?;
        let fields = names.get(start..start.checked_add(count)?)?.to_vec();
        let operands = s.ins.operands.get(..count)?;
        if !write && count == 2 && operands[0] == operands[1] {
            return None;
        }
        for operand in operands {
            let r = reg(operand)?;
            if !operand.starts_with(if bytes == 4 { 's' } else { 'd' }) {
                return None;
            }
            if write {
                if !store_source(w, i, r, &record)? {
                    return None;
                }
            } else {
                let id = s.written(r)?;
                if w.consumed.contains(&id) || w.stack.silent(id) {
                    return None;
                }
            }
        }
        Some(Action::Lanes {
            base: self.base,
            counter: self.counter,
            name: record.name,
            fields,
            bits: record.bits,
        })
    }
}

// Prove the register view before allowing a typed field write. A store
// opcode alone cannot distinguish a Single from the low bits of a Double.
fn store_source(w: &Writer<'_>, before: usize, r: Reg, record: &Record) -> Option<bool> {
    let mut value = w.g.steps[before].read(r)?;
    let mut end = before;
    for _ in 0..8 {
        if let Some(&(group, _)) = w.parts.get(&value) {
            return Some(w.model.hfa(w.aggregates.get(&group)?.0)?.0 == record.bits);
        }
        let i = at(w.g, 0..end, value)?;
        let s = &w.g.steps[i];
        if let Some((dst, src)) = crate::semantic::vector_copy(s)
            && dst == value
        {
            value = src;
            end = i;
            continue;
        }
        if let Flow::Call(pc) = s.ins.flow {
            let m = w.model;
            let id = m.unique(pc)?;
            let f = m.md.methods.get(id)?;
            let ty = m.info(f.return_type as u32)?;
            return Some(
                !ty.by_ref
                    && ty.kind == 0x11
                    && ty.definition == m.info(record.ty as u32)?.definition
                    && !m.helpers.contains_key(&pc)
                    && f.generic_container < 0
                    && !w.analysis.specialized.contains_key(&s.ins.pc)
                    && s.outputs
                        .iter()
                        .any(|&(reg, v)| v == value && m.return_mask(id) & bit(reg) != 0),
            );
        }
        return Some(
            matches!(
                s.ins.mnemonic.as_str(),
                "fsub" | "fadd" | "fmul" | "fdiv" | "fneg" | "fcvt"
            ) && s
                .ins
                .operands
                .first()?
                .starts_with(if record.bits == 32 { 's' } else { 'd' }),
        );
    }
    None
}

impl Plan {
    fn cursor(&mut self, w: &Writer<'_>, l: &Loop<'_>, p: &Phi) -> Option<()> {
        let g = w.g;
        if !(1..=8).contains(&g.uses[p.id as usize]) || w.values[p.id as usize].is_empty() {
            return None;
        }
        let (start, advance) = l.defs(p)?;
        let (init, next) = (&g.steps[start], &g.steps[advance]);
        let incoming = input(p, l.entry)?;
        let outgoing = input(p, l.latch)?;
        if g.uses[incoming as usize] != 1 || g.uses[outgoing as usize] != 1 {
            return None;
        }
        let add = delta(next, p.id);
        let stride = if let Some(stride) = add {
            stride
        } else {
            let mem = next.ins.memory.as_ref()?;
            if !mem.post_index || !mem.writeback || next.read(reg(&mem.base)?) != Some(p.id) {
                return None;
            }
            mem.offset
        };
        if !(8..=32).contains(&stride) {
            return None;
        }
        let immediate = init.ins.word & 0xffc0_0000 == 0x9100_0000;
        let (base, offset) = if immediate {
            let b = w.analysis.root(read(init, 5)?);
            let off = i64::from((init.ins.word >> 10) & 4095) - 32;
            if off < 0 {
                return None;
            }
            (Some(b), off)
        } else {
            (None, seed(init.ins.word)?)
        };
        let counter = l.counter(offset / stride)?;
        let mut plan = vec![(start, Action::Skip)];
        let mut seen = 0;
        for i in l.range.clone() {
            let s = &g.steps[i];
            if s.read(p.reg) != Some(p.id) {
                continue;
            }
            seen += 1;
            if i == advance && add.is_some() {
                plan.push((i, Action::Skip));
                continue;
            }
            if let Some(base) = base {
                if reg(&s.ins.memory.as_ref()?.base)? != p.reg {
                    return None;
                }
                let addr = ElementCursor {
                    base,
                    counter,
                    offset: offset % stride,
                    stride,
                };
                plan.push((i, addr.lane(w, i, i == advance)?));
            } else {
                // Offset induction. Its private sum may refer to a different
                // array each time, e.g. a field reloaded after an intervening call.
                if s.ins.word & 0xffe0_fc00 != 0x8b00_0000 || read(s, 16) != Some(p.id) {
                    return None;
                }
                let base = w.analysis.root(read(s, 5)?);
                let addr = ElementCursor {
                    base,
                    counter,
                    offset: offset % stride - 32,
                    stride,
                };
                private_sum(w, i, addr, &mut plan)?;
            }
        }
        if seen != g.uses[p.id as usize] as usize
            || !plan.iter().any(|(_, a)| matches!(a, Action::Lanes { .. }))
            || plan.iter().any(|(i, _)| self.actions.contains_key(i))
        {
            return None;
        }
        self.actions.extend(plan);
        self.retired.push(p.id);
        Some(())
    }
    // A signed high word often carries a counter already promoted for
    // a full-width MADD. Preserve the ASR, not just the original W value.
    fn scaled(&mut self, w: &Writer<'_>, i: usize) -> Option<()> {
        let g = w.g;
        let s = &g.steps[i];
        let base = w.analysis.root(read(s, 10)?);
        let stride = Record::of(w, base)?.stride;
        let scale = read(s, 16)?;
        let def = &g.steps[at(g, 0..i, scale)?];
        if seed(def.ins.word) != Some(stride) {
            return None;
        }
        let counter = read(s, 5)?;
        let shift = &g.steps[at(g, 0..i, counter)?];
        if shift.ins.word & 0xffff_fc00 != 0x9360_fc00 {
            return None;
        }
        let addr = ElementCursor {
            base,
            counter,
            offset: -32,
            stride,
        };
        let mut plan = Vec::new();
        private_sum(w, i, addr, &mut plan)?;
        if plan.iter().any(|(i, _)| self.actions.contains_key(i)) {
            return None;
        }
        self.actions.extend(plan);
        Some(())
    }
    // The register shifted by ADD Xd,Xn,Xm,LSL #32 is 64-bit, even
    // when the source was loaded from the 32-bit array length field. A
    // C# int << 32 would silently shift by zero. Preserve the signed
    // high-word comparison and the wraparound of the machine add.
    fn high_word(&mut self, w: &Writer<'_>, i: usize) -> Option<()> {
        let g = w.g;
        let sum = &g.steps[i];
        let reg = (sum.ins.word & 31) as Reg;
        let val = sum.written(reg)?;
        let cmp = g.steps.get(i + 1)?;
        let br = g.steps.get(i + 2)?;
        if g.uses[val as usize] != 1
            || cmp.read(reg) != Some(val)
            || cmp.ins.word & 0xffc003ff != 0xf100001f | (u32::from(reg) << 5)
            || br.ins.word & 0xff00001e != 0x5400000a && br.ins.word & 0xff00001e != 0x5400000c
            || br.read(FLAGS) != cmp.written(FLAGS)
            || g.uses[cmp.written(FLAGS)? as usize] != 1
        {
            return None;
        }
        let bias = read(sum, 5)?;
        let len = read(sum, 16)?;
        if g.steps[at(g, 0..i, bias)?].ins.word & !31 != 0xb2607fe0 {
            return None;
        }
        let l = &g.steps[at(g, 0..i, len)?];
        let (bytes, 1) = crate::stack::layout(&l.ins)? else {
            return None;
        };
        if l.ins.op != Op::Load
            || !matches!(
                w.analysis.access(w.model, l, 0, bytes)?,
                crate::infer::Access::Length(_)
            )
        {
            return None;
        }
        self.actions
            .insert(i, Action::HighWord { len, result: reg });
        Some(())
    }
    pub(super) fn build(w: &mut Writer<'_>) -> Self {
        let mut plan = Self::default();
        for head in 0..w.g.blocks.len() {
            let Some(l) = Loop::new(w.g, head) else {
                continue;
            };
            for p in &l.header.phis {
                if p.reg < SP {
                    plan.cursor(w, &l, p);
                }
            }
        }
        for (i, s) in w.g.steps.iter().enumerate() {
            if s.ins.word & 0xffe08000 == 0x9b000000 {
                plan.scaled(w, i);
            } else if s.ins.word & 0xffe0fc00 == 0x8b008000 {
                plan.high_word(w, i);
            }
        }
        if !plan.retired.is_empty() && w.g.steps.len() <= 256 {
            plan.declarations(w);
        }
        plan
    }
    pub(super) fn emit(&self, w: &mut Writer<'_>, i: usize, c: &mut Code) -> bool {
        let Some(action) = self.actions.get(&i) else {
            return false;
        };
        let s = &w.g.steps[i];
        match action {
            Action::Skip => {}
            Action::HighWord { len, result } => {
                let text = format!(
                    "unchecked((((long)({})) - 1L) << 32)",
                    w.values[*len as usize]
                );
                w.assign(s, *result, text, false, c);
            }
            Action::Lanes {
                base,
                counter,
                name,
                fields,
                bits,
            } => {
                let array = &w.values[*base as usize];
                let idx = &w.values[*counter as usize];
                let place = format!("(({name}[])(object)({array}))[unchecked((long)({idx}))]");
                let ty = if *bits == 32 { "float" } else { "double" };
                for (n, field) in fields.iter().enumerate() {
                    let r = reg(&s.ins.operands[n]).expect("validated scalar register");
                    let expr = format!("{place}.{field}");
                    if s.ins.op == Op::Load {
                        w.assign_value(s, r, expr, Some(ty), c);
                    } else {
                        c.body.push(format!("{expr} = ({ty})({});", w.arg(s, n)));
                    }
                }
            }
        }
        true
    }
}

fn private_sum(
    w: &Writer<'_>,
    at: usize,
    addr: ElementCursor,
    plan: &mut Vec<(usize, Action)>,
) -> Option<()> {
    let g = w.g;
    let s = &g.steps[at];
    let r = (s.ins.word & 31) as Reg;
    let id = s.written(r)?;
    let mut remaining = g.uses[id as usize];
    if !(1..=8).contains(&remaining) {
        return None;
    }
    for i in at + 1..g.steps.len().min(at + 33) {
        let s = &g.steps[i];
        if g.index.contains_key(&s.ins.pc) {
            return None;
        }
        if s.read(r) != Some(id) {
            continue;
        }
        if reg(&s.ins.memory.as_ref()?.base)? != r {
            return None;
        }
        plan.push((i, addr.lane(w, i, false)?));
        remaining -= 1;
        if remaining == 0 {
            plan.push((at, Action::Skip));
            return Some(());
        }
    }
    None
}

#[cfg(test)]
mod tests;
