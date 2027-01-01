//! Promote a closed chain of private whole-record copies. Every SIMD lane
//! refers to exactly one byte range of a captured call result. No floating
//! operation is substituted for a byte copy.
use super::*;
use crate::graph::SP;
use std::collections::HashSet;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct Lane {
    local: usize,
    byte: i64,
}

#[derive(Default)]
pub(super) struct Composition {
    pub(super) locals: HashMap<(u64, Reg), usize>,
    pub(super) declarations: Vec<String>,
    pub(super) erased: HashSet<u64>,
    pub(super) publish: HashMap<u64, String>,
}

#[derive(Default)]
struct Copies {
    memory: HashMap<i64, Lane>,
    registers: HashMap<Id, Lane>,
    records: HashMap<usize, Record>,
}

impl Copies {
    fn result(&mut self, rec: Record, local: usize) -> Option<()> {
        if !rec.bytes.is_multiple_of(16) || rec.offset % 16 != 0 {
            return None;
        }
        for byte in (0..i64::from(rec.bytes)).step_by(16) {
            self.memory.insert(rec.offset + byte, Lane { local, byte });
        }
        self.records.insert(local, rec);
        Some(())
    }
    fn operand(&self, rec: Record) -> Option<usize> {
        let local = self.memory.get(&rec.offset)?.local;
        let source = self.records.get(&local)?;
        if rec.ty != source.ty || rec.bytes != source.bytes {
            return None;
        }
        for byte in (0..i64::from(rec.bytes)).step_by(16) {
            if self.memory.get(&(rec.offset + byte)) != Some(&Lane { local, byte }) {
                return None;
            }
        }
        Some(local)
    }
    // The ABI allows a by-value callee to mutate the caller-created
    // copy. Only fresh writes can make these stack lanes available again.
    fn consume(&mut self, rec: Record) -> Option<usize> {
        let local = self.operand(rec)?;
        for byte in (0..i64::from(rec.bytes)).step_by(16) {
            self.memory.remove(&(rec.offset + byte));
        }
        Some(local)
    }
}

struct Store {
    base: i64,
    local: usize,
    written: u16,
}

impl Store {
    fn accept(&mut self, lane: Lane, offset: i64, bytes: u8) -> Option<bool> {
        if self.base + lane.byte != offset
            || lane.local != self.local
            || lane.byte % 16 != 0
            || !(0..i64::from(bytes)).contains(&lane.byte)
        {
            return None;
        }
        let bit = 1 << (lane.byte / 16);
        if self.written & bit != 0 {
            return None;
        }
        self.written |= bit;
        Some(self.written == (1 << (bytes / 16)) - 1)
    }
}

fn field(w: &Writer<'_>, rec: Record, offset: i64) -> Option<String> {
    let m = w.model;
    let method = &m.md.methods[w.id];
    let d = m.typedef(method.declaring_type);
    if method.flags & 16 != 0
        || d.flags & 0x18 == 0x10
        || d.bitfield & 1 != 0
        || d.generic_container >= 0
    {
        return None;
    }
    let mut hits = layout::fields(m, d.byval_type)?
        .iter()
        .filter(|f| !f.is_static && f.offset == offset && f.width == i64::from(rec.bytes));
    let f = hits.next()?;
    let t = m.info(f.ty as u32)?;
    if hits.next().is_some()
        || t.kind != 0x11
        || t.by_ref
        || t.attributes & 0x70 != 0
        || m.typedef(t.definition?).byval_type != rec.ty
    {
        return None;
    }
    let member = &m.md.fields[f.number];
    if member.name.is_empty() || ident(&member.name) != member.name || d.field_count > 1024 {
        return None;
    }
    let start = d.field_start as usize;
    if m.md
        .fields
        .get(start..start + d.field_count as usize)?
        .iter()
        .filter(|n| ident(&n.name) == member.name)
        .count()
        != 1
    {
        return None;
    }
    Some(member.name.to_string())
}

// Only single-entry continuation blocks are traversed. A second exit may
// be a terminal throw which cannot inspect the frame we are promoting.
fn chain(g: &Graph, m: &Model<'_>) -> Option<usize> {
    let mut end = None;
    for (bi, b) in g.blocks.iter().enumerate() {
        let steps = &g.steps[b.ops.clone()];
        if let [s] = steps
            && let Flow::Call(t) = s.ins.flow
            && b.edges.is_empty()
            && m.helpers
                .get(&t)
                .is_some_and(|h| h.noreturn() && h.args == 0)
        {
            end?;
            continue;
        }
        if end.is_some()
            || bi > 0 && b.preds.as_slice() != [bi - 1]
            || b.switch.is_some()
            || !b.phis.is_empty()
        {
            return None;
        }
        let last = steps.last()?;
        match last.ins.flow {
            Flow::Return => end = Some(b.ops.end),
            Flow::Conditional(t)
                if b.edges == [t, last.ins.pc + 4]
                    && g.index.get(&(last.ins.pc + 4)) == Some(&(bi + 1)) =>
            {
                let dest = &g.blocks[*g.index.get(&t)?];
                let [fault] = &g.steps[dest.ops.clone()] else {
                    return None;
                };
                let Flow::Call(f) = fault.ins.flow else {
                    return None;
                };
                if !dest.edges.is_empty()
                    || !m
                        .helpers
                        .get(&f)
                        .is_some_and(|h| h.noreturn() && h.args == 0)
                {
                    return None;
                }
            }
            _ => return None,
        }
    }
    end
}

pub(super) fn build(w: &Writer<'_>) -> Option<Composition> {
    let g = w.g;
    let m = w.model;
    if g.steps.len() > 512 || w.records.operands.len() < 3 || w.stack.record.is_some() {
        return None;
    }
    let end = chain(g, m)?;
    let mut c = Composition::default();
    let mut copies = Copies::default();
    let mut addresses = HashMap::new();
    let mut sink: Option<Store> = None;
    let mut homes = HashSet::new();
    let mut touched = HashSet::new();
    for s in &g.steps[..end] {
        let ins = &s.ins;
        let pc = ins.pc;
        let operands = &ins.operands;
        if sink.is_some() && ins.op != Op::Store {
            return None;
        }
        if let Flow::Call(target) = ins.flow {
            let method = m.unique(target)?;
            let f = &m.md.methods[method];
            let rec = *w.records.operands.get(&(pc, 8))?;
            if m.typedef(f.declaring_type).generic_container >= 0
                || m.addresses[method] != Some(target)
                || f.flags & 0x2400 != 0
                || s.outputs
                    .iter()
                    .any(|&(r, id)| r != MEM && g.uses[id as usize] != 0)
            {
                return None;
            }
            for (reg, receiver, ty) in m.abi_inputs(f) {
                let info = m.info(ty as u32)?;
                if let Some(arg) = w.records.operands.get(&(pc, reg)) {
                    if receiver || addresses.remove(&reg)? != s.read(reg)? {
                        return None;
                    }
                    c.locals.insert((pc, reg), copies.consume(*arg)?);
                } else if info.by_ref
                    || !matches!(info.kind, 2..=14 | 0x12)
                    || reg >= 8
                    || addresses.contains_key(&reg)
                {
                    return None;
                }
            }
            // X8 need not be listed in the ordinary call's operand mask.
            let pointer = addresses.remove(&8)?;
            if !addresses.is_empty() || s.read(8).is_some_and(|v| v != pointer) {
                return None;
            }
            let local = w.stack.locals() + c.declarations.len();
            copies.result(rec, local)?;
            touched.extend((rec.offset..rec.offset + i64::from(rec.bytes)).step_by(16));
            c.locals.insert((pc, 8), local);
            c.declarations
                .push(format!("    {} __stack{local};\n", rec.name(m)?));
            continue;
        }
        if s.inputs.iter().any(|(r, _)| addresses.contains_key(r))
            || s.outputs.iter().any(|(r, _)| addresses.contains_key(r))
        {
            return None;
        }
        if let Some(mem) = &ins.memory {
            if mem.index.is_some() || mem.writeback || mem.post_index {
                return None;
            }
            let (size, count) = crate::stack::layout(ins)?;
            if mem.base == "sp" {
                let slot = *w.stack.get(&pc)?;
                if size != 16 {
                    for j in 0..count {
                        if w.stack.action(pc, j) != crate::stack::Action::Drop {
                            return None;
                        }
                        let addr = slot + j as i64 * size;
                        homes.extend(addr..addr + size);
                    }
                    continue;
                }
                if slot % 16 != 0 || sink.is_some() {
                    return None;
                }
                for (i, part) in operands.get(..count)?.iter().enumerate() {
                    if !part.starts_with('q') {
                        return None;
                    }
                    let r = reg(part)?;
                    let pos = slot + 16 * i as i64;
                    touched.insert(pos);
                    if ins.op == Op::Load {
                        copies
                            .registers
                            .insert(s.written(r)?, *copies.memory.get(&pos)?);
                    } else if ins.op == Op::Store {
                        copies
                            .memory
                            .insert(pos, *copies.registers.get(&s.read(r)?)?);
                    } else {
                        return None;
                    }
                }
                c.erased.insert(pc);
                continue;
            }
            if w.analysis.root(s.read(reg(&mem.base)?)?) != 0 {
                return None;
            }
            if ins.op == Op::Load && size == 8 && count == 1 && operands[0].starts_with('x') {
                continue;
            }
            if ins.op != Op::Store || size != 16 {
                return None;
            }
            for (i, part) in operands.get(..count)?.iter().enumerate() {
                if !part.starts_with('q') {
                    return None;
                }
                let lane = *copies.registers.get(&s.read(reg(part)?)?)?;
                let rec = *copies.records.get(&lane.local)?;
                let offset = mem.offset + 16 * i as i64;
                let dst = sink.get_or_insert(Store {
                    base: offset - lane.byte,
                    local: lane.local,
                    written: 0,
                });
                if dst.accept(lane, offset, rec.bytes)? {
                    if i + 1 != count
                        || layout::reference_offset(m, rec.ty, rec.bytes.into())?.is_some()
                    {
                        return None;
                    }
                    let name = field(w, rec, dst.base)?;
                    c.publish
                        .insert(pc, format!("this.{name} = __stack{};", lane.local));
                    sink = None;
                }
            }
            c.erased.insert(pc);
            continue;
        }
        if s.inputs
            .iter()
            .any(|&(_, v)| copies.registers.contains_key(&v))
        {
            return None;
        }
        if s.read(SP).is_some() {
            if ins.word & 0xffc003ff == 0xd10003ff || ins.word & 0xffc003ff == 0x910003ff {
                c.erased.insert(pc);
            } else if ins.word & 0xffc003e0 == 0x910003e0 && ins.word & 31 <= 8 {
                let r = (ins.word & 31) as Reg;
                let id = s.written(r)?;
                if g.uses[id as usize] > 1 {
                    return None;
                }
                addresses.insert(r, id);
                c.erased.insert(pc);
            } else {
                return None;
            }
        } else if !matches!(
            ins.mnemonic.as_str(),
            "mov" | "movz" | "cbz" | "cbnz" | "ret"
        ) {
            return None;
        }
    }
    if !addresses.is_empty()
        || sink.is_some()
        || c.publish.is_empty()
        || c.locals.len() != w.records.operands.len()
        || touched
            .iter()
            .any(|&addr| (addr..addr + 16).any(|i| homes.contains(&i)))
    {
        return None;
    }
    Some(c)
}

#[cfg(test)]
mod tests {
    use super::{Copies, Lane, Record, Store};

    fn record(offset: i64) -> Record {
        Record {
            ty: 7,
            bytes: 48,
            offset,
        }
    }

    #[test]
    fn incomplete_or_unaligned_simd_result_preserves_prior_lanes() {
        let mut c = Copies::default();
        let src = record(-128);
        c.result(src, 2).unwrap();
        assert_eq!(c.result(record(-124), 3), None);
        assert_eq!(c.result(Record { bytes: 44, ..src }, 4), None);
        assert_eq!(c.operand(src), Some(2));
        assert_eq!(c.operand(Record { ty: 8, ..src }), None);
        assert_eq!(c.operand(Record { bytes: 32, ..src }), None);
    }

    #[test]
    fn adjacent_copies_survive_but_overlapping_results_kill_old_values() {
        let mut c = Copies::default();
        let (a, b, overlap) = (record(-160), record(-112), record(-128));
        c.result(a, 2).unwrap();
        c.result(b, 3).unwrap();
        assert_eq!(c.operand(a), Some(2));
        assert_eq!(c.operand(b), Some(3));
        c.result(overlap, 4).unwrap();
        assert_eq!(c.operand(a), None);
        assert_eq!(c.operand(b), None);
        assert_eq!(c.operand(overlap), Some(4));
        c.result(overlap, 5).unwrap();
        assert_eq!(c.operand(overlap), Some(5));
    }

    #[test]
    fn copied_operand_requires_every_lane_in_original_byte_order() {
        let mut c = Copies::default();
        let (src, dst) = (record(-160), record(-96));
        c.result(src, 2).unwrap();
        for byte in [32, 0] {
            c.memory
                .insert(dst.offset + byte, c.memory[&(src.offset + byte)]);
        }
        assert_eq!(c.operand(dst), None);
        c.memory.insert(dst.offset + 16, c.memory[&src.offset]);
        assert_eq!(c.operand(dst), None);
        c.memory
            .insert(dst.offset + 16, c.memory[&(src.offset + 16)]);
        assert_eq!(c.operand(dst), Some(2));
        assert_eq!(c.consume(src), Some(2));
        assert_eq!(c.operand(src), None);
        assert_eq!(c.operand(dst), Some(2));
        let first = c.memory[&dst.offset];
        c.memory.insert(dst.offset, c.memory[&(dst.offset + 32)]);
        c.memory.insert(dst.offset + 32, first);
        assert_eq!(c.operand(dst), None);
    }

    #[test]
    fn field_publication_waits_for_complete_unique_coverage() {
        let mut dst = Store {
            base: 44,
            local: 8,
            written: 0,
        };
        let lane = |byte| Lane { local: 8, byte };
        assert_eq!(dst.accept(lane(32), 76, 48), Some(false));
        assert_eq!(dst.accept(lane(32), 76, 48), None);
        assert_eq!(dst.accept(lane(0), 44, 48), Some(false));
        assert_eq!(dst.accept(lane(16), 60, 48), Some(true));
    }

    #[test]
    fn field_publication_rejects_wrong_origin_range_or_destination() {
        let mut dst = Store {
            base: 44,
            local: 8,
            written: 0,
        };
        for (local, byte, offset) in [
            (7, 0, 44),
            (8, -16, 28),
            (8, 48, 92),
            (8, 8, 52),
            (8, 16, 44),
        ] {
            assert_eq!(dst.accept(Lane { local, byte }, offset, 48), None);
        }
        assert_eq!(dst.written, 0);
    }
}
