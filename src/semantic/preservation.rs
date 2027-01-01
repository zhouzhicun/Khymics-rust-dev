//! Prove that a guarded runtime operation leaves the live parts of its
//! register phis unchanged. The caller must separately verify the runtime
//! operation and every instruction not consumed by this proof.
use crate::{
    arm64::{Flow, Op, register_bits},
    graph::{Graph, Id, MEM, Step, V0, reg},
    stack::{Action, Plan},
};
use std::collections::{HashMap, HashSet};

// Calls preserve only the low 64 bits of v8..v15. Propagate the widths
// actually read through bit copies and phi edges, even around a loop.
// Implicit uses (e.g. calls and returns) require the entire register.
pub(crate) struct Demand {
    bits: Vec<u16>,
    sites: HashMap<usize, usize>,
}

// A frame local can be reused after the join when a complete store kills
// it before another read. Retain the arm if this would require looking
// through a successor or an unknown alias.
fn overwritten(g: &Graph, stack: &Plan, join: usize, local: usize) -> bool {
    for s in g.steps[g.blocks[join].ops.clone()].iter().take(64) {
        for n in 0..2 {
            match stack.action(s.ins.pc, n) {
                Action::Save(k) if k == local => return true,
                Action::Load(k) | Action::Borrow(k) if k == local => return false,
                _ => {}
            }
        }
    }
    false
}

impl Demand {
    pub(crate) fn new(g: &Graph, stack: &Plan) -> Self {
        let mut sites = HashMap::new();
        let mut bits = vec![0; g.uses.len()];
        let mut edges = HashMap::<Id, Vec<Id>>::new();
        let mut work = vec![];
        for b in &g.blocks {
            for phi in &b.phis {
                if (V0..V0 + 32).contains(&phi.reg) {
                    edges.insert(phi.id, phi.args.iter().map(|a| a.1).collect());
                }
            }
        }
        for s in &g.steps {
            if let Some((out, src)) = super::vector_copy(s) {
                edges.insert(out, vec![src]);
                continue;
            }
            if s.ins.memory.is_some() {
                for n in 0..2 {
                    if let Action::Save(k) | Action::Load(k) = stack.action(s.ins.pc, n) {
                        *sites.entry(k).or_default() += 1;
                    }
                }
            }
            for &(r, id) in &s.inputs {
                if !(V0..V0 + 32).contains(&r) {
                    continue;
                }
                let width = s
                    .ins
                    .operands
                    .iter()
                    .filter(|op| reg(op) == Some(r))
                    .map(|op| {
                        if op.starts_with(['s', 'd']) && s.ins.flow == Flow::Next {
                            register_bits(op).unwrap_or(128)
                        } else {
                            128
                        }
                    })
                    .max()
                    .unwrap_or(128);
                if bits[id as usize] < width {
                    bits[id as usize] = width;
                    work.push(id);
                }
            }
        }
        while let Some(id) = work.pop() {
            if let Some(inputs) = edges.get(&id) {
                for &src in inputs {
                    if bits[src as usize] < bits[id as usize] {
                        bits[src as usize] = bits[id as usize];
                        work.push(src);
                    }
                }
            }
        }
        Self { bits, sites }
    }

    pub(crate) fn transfers(
        &self,
        g: &Graph,
        stack: &Plan,
        index: usize,
        body: &[Step],
    ) -> Option<HashSet<u64>> {
        let join = g.blocks.get(index + 2)?;
        if join.preds.len() != 2 {
            return None;
        }
        let mut saves = HashMap::new();
        let mut spills = HashMap::new();
        let mut restored = HashMap::new();
        let mut skip = HashSet::new();
        let mut after = false;
        for s in body {
            let i = &s.ins;
            if matches!(i.flow, Flow::Call(_)) {
                after = true;
                continue;
            }
            if let Some((out, src)) = super::vector_copy(s) {
                if g.uses[out as usize] != 1 {
                    return None;
                }
                if after {
                    restored.insert(out, (saves.remove(&src)?, 64));
                } else {
                    if !(8..=15).contains(&(i.word & 31)) {
                        return None;
                    }
                    saves.insert(out, src);
                }
            } else if after
                && i.mnemonic == "fmov"
                && i.operands.get(1).is_some_and(|op| op.starts_with('#'))
            {
                // Exact immediate rematerialization on both paths. Match
                // instruction bits (including size), not rounded text.
                let name = i.operands.first()?;
                let r = reg(name)?;
                let out = s.written(r)?;
                let same = g.steps[g.blocks[index].ops.clone()]
                    .iter()
                    .rev()
                    .take(64)
                    .find(|src| src.ins.word == i.word)?;
                if g.uses[out as usize] != 1 || !name.starts_with(['s', 'd']) {
                    return None;
                }
                restored.insert(out, (same.written(r)?, register_bits(name)?));
            } else if i.memory.as_ref().is_some_and(|m| m.base == "sp") {
                // Only isolated private scalar locals. Typed (address-taken),
                // overlapping or published slots cannot disappear.
                let m = i.memory.as_ref()?;
                if m.writeback || m.index.is_some() || m.post_index {
                    return None;
                }
                let (size, count) = crate::stack::layout(i)?;
                let base = *stack.get(&i.pc)?;
                if !matches!(size, 4 | 8) || base > -(size * count as i64) {
                    return None;
                }
                for n in 0..count {
                    let name = i.operands.get(n)?;
                    let r = reg(name)?;
                    if !name.starts_with(['s', 'd']) {
                        return None;
                    }
                    let offset = base + size * n as i64;
                    match (after, i.op, stack.action(i.pc, n)) {
                        (false, Op::Store, Action::Save(k))
                            if !stack.typed.contains_key(&k)
                                && (self.sites.get(&k) == Some(&2)
                                    || overwritten(g, stack, index + 2, k)) =>
                        {
                            if spills.insert((k, offset, size), s.read(r)?).is_some() {
                                return None;
                            }
                        }
                        (true, Op::Load, Action::Load(k)) => {
                            let out = s.written(r)?;
                            if g.uses[out as usize] != 1 {
                                return None;
                            }
                            restored.insert(
                                out,
                                (spills.remove(&(k, offset, size))?, register_bits(name)?),
                            );
                        }
                        _ => return None,
                    }
                }
            } else {
                continue;
            }
            skip.insert(i.pc);
        }
        if !saves.is_empty() || !spills.is_empty() || restored.is_empty() {
            return None;
        }
        for phi in join.phis.iter().filter(|p| p.reg != MEM) {
            let slow = phi.args.iter().find(|a| a.0 == Some(index + 1))?.1;
            let (original, bits) = restored.remove(&slow)?;
            if phi.args.len() != 2
                || !phi.args.contains(&(Some(index), original))
                || self.bits[phi.id as usize] > bits
            {
                return None;
            }
        }
        restored.is_empty().then_some(skip)
    }
}
