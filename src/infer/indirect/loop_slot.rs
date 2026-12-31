//! Loop-carried virtual receivers restored from a private frame word.
//! The entry edge fixes both the object type and the stored word. On a
//! back edge the same type follows only if every call in the loop, including
//! those dispatched through this phi, has a proven register-only ABI.
use super::*;

#[derive(Clone, Copy)]
pub(in crate::infer) struct LoopSeed {
    pub ty: i32,
    pub source: Id,
    pub reload: Id,
}

// Reject address escapes even to known calls, except for explicit,
// disjoint fixed-size outputs of a recognised math helper.
fn isolated_pointer(g: &Graph, m: &Model<'_>, i: usize, word: i64, frame: i64) -> Option<()> {
    use crate::helpers::libm::Operation;
    let s = &g.steps[i];
    if s.ins.word & 0xffc0_03e0 != 0x9100_03e0 {
        return None;
    }
    let r = (s.ins.word & 31) as u8;
    let addr = s.written(r)?;
    if g.uses[addr as usize] != 1 {
        return None;
    }
    for consumer in g.steps[i + 1..].iter().take(24) {
        if consumer.read(r) == Some(addr) {
            if (consumer.ins.op == Op::Load || consumer.ins.mnemonic == "ld1")
                && consumer.read(crate::graph::MEM).is_some()
                && consumer.written(crate::graph::MEM).is_none()
                && consumer
                    .ins
                    .memory
                    .as_ref()
                    .is_some_and(|q| reg(&q.base) == Some(r) && !q.writeback)
            {
                return Some(());
            }
            let Flow::Call(t) = consumer.ins.flow else {
                return None;
            };
            let h = m.helpers.get(&t)?;
            let math = h.math?;
            if !matches!(math.op, Operation::SinCos | Operation::Split) || r >= h.args {
                return None;
            }
            let start = i64::from((s.ins.word >> 10) & 4095);
            let end = start + if math.single { 4 } else { 8 };
            return (end <= frame && (end <= word || start >= word + 8)).then_some(());
        }
        if consumer.ins.flow != Flow::Next {
            return None;
        }
    }
    None
}

// Removing the designated entry predecessor must disconnect the back
// edge. A separately reachable reload cannot establish a receiver type.
fn dominates(g: &Graph, parent: usize, source: usize) -> bool {
    let mut seen = vec![false; g.blocks.len()];
    let mut pending = vec![source];
    while let Some(b) = pending.pop() {
        if b == parent || seen[b] {
            continue;
        }
        if b == 0 {
            return false;
        }
        seen[b] = true;
        pending.extend_from_slice(&g.blocks[b].preds);
    }
    true
}

impl Analysis {
    pub(in crate::infer) fn loop_seed(
        &self,
        g: &Graph,
        m: &Model<'_>,
        rx: Id,
        count: usize,
    ) -> Option<LoopSeed> {
        if g.steps.len() > 2048 || self.ty(rx).is_some() {
            return None;
        }
        let first = g.steps.first()?;
        if first.ins.word & 0xffc0_03ff != 0xd100_03ff || !g.blocks[0].preds.is_empty() {
            return None;
        }
        let frame = i64::from((first.ins.word >> 10) & 4095);
        let sp = first.written(SP)?;
        let phi = g.blocks.iter().flat_map(|b| &b.phis).find(|p| p.id == rx)?;
        let [(Some(a), x), (Some(b), y)] = phi.args[..] else {
            return None;
        };
        let (entry, seed, back, reload, ty) = match (self.ty(x), self.ty(y)) {
            (Some(t), None) => (a, x, b, y, t),
            (None, Some(t)) => (b, y, a, x, t),
            _ => return None,
        };
        let t = m.info(ty as u32)?;
        if frame == 0
            || frame % 16 != 0
            || t.kind != 0x12
            || !reference(m, t)
            || entry == back
            || !dominates(g, entry, back)
            || g.uses[reload as usize] != 1
        {
            return None;
        }
        let index = g
            .steps
            .iter()
            .position(|s| s.written(phi.reg) == Some(reload))?;
        let producer = g.blocks.iter().position(|b| b.ops.contains(&index))?;
        if producer == entry || !dominates(g, entry, producer) {
            return None;
        }
        let load = &g.steps[index];
        let mem = load.ins.memory.as_ref()?;
        if !matches!(load.ins.mnemonic.as_str(), "ldr" | "ldp")
            || load.read(SP) != Some(sp)
            || mem.base != "sp"
            || mem.index.is_some()
            || mem.writeback
            || mem.post_index
        {
            return None;
        }
        let (8, n) = stack::layout(&load.ins)? else {
            return None;
        };
        let lane = load
            .ins
            .operands
            .get(..n)?
            .iter()
            .position(|s| s.starts_with('x') && reg(s) == Some(phi.reg))?;
        let word = mem.offset + 8 * lane as i64;
        if word < 0 || word % 8 != 0 || word + 8 > frame {
            return None;
        }
        let mut stored = false;
        let mut indirect = 0;
        for (i, s) in g.steps.iter().enumerate().skip(1) {
            let ins = &s.ins;
            match ins.flow {
                Flow::Call(t) if !m.helpers.contains_key(&t) && m.outgoing_stack(t) != Some(0) => {
                    let id = m.unique(t)?;
                    let method = self
                        .specialized
                        .get(&ins.pc)
                        .map_or(m.md.methods.get(id)?, |p| &p.0);
                    if !register_call(m, method) {
                        return None;
                    }
                }
                Flow::CallIndirect => indirect += 1,
                Flow::JumpIndirect => return None,
                _ => {}
            }
            if ins.mnemonic == ".word"
                || ins.op == Op::Atomic
                || ins.op == Op::Opaque
                    && (ins.memory.is_some()
                        || s.outputs.is_empty()
                        || s.outputs
                            .iter()
                            .chain(&s.inputs)
                            .any(|&(r, _)| !(32..64).contains(&r)))
            {
                return None;
            }
            if s.written(SP).is_some() {
                if ins.word & 0xffc0_03ff != 0x9100_03ff
                    || i64::from((ins.word >> 10) & 4095) != frame
                    || !matches!(g.steps.get(i + 1)?.ins.flow, Flow::Return)
                {
                    return None;
                }
                continue;
            }
            let Some(base) = s.read(SP) else { continue };
            if base != sp {
                return None;
            }
            let Some(q) = &ins.memory else {
                isolated_pointer(g, m, i, word, frame)?;
                continue;
            };
            if q.base != "sp" || q.index.is_some() || q.writeback || q.post_index {
                return None;
            }
            if ins.op == Op::Load {
                continue;
            }
            let (width, n) = stack::layout(ins)?;
            if ins.op != Op::Store {
                return None;
            }
            for (lane, operand) in ins.operands.get(..n)?.iter().enumerate() {
                let offset = q.offset + width * lane as i64;
                if offset >= word + 8 || offset + width <= word {
                    continue;
                }
                if stored
                    || !g.blocks[entry].ops.contains(&i)
                    || width != 8
                    || offset != word
                    || !operand.starts_with('x')
                    || op_id(s, lane) != Some(seed)
                {
                    return None;
                }
                stored = true;
            }
        }
        (stored && indirect == count).then_some(LoopSeed {
            ty,
            source: seed,
            reload,
        })
    }
}
