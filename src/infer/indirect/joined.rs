//! A compiler can sink the dispatch pair below a merge while keeping
//! the object-header reads in separate predecessor blocks. Correlate
//! the class and receiver by incoming edge, never by phi operand order.
use super::*;
use crate::graph::{Block, MEM, bit};

pub(super) fn incoming(b: &Block, value: Id, pred: usize) -> Option<Id> {
    let Some(phi) = b.phis.iter().find(|p| p.id == value) else {
        return Some(value);
    };
    if phi.args.len() != b.preds.len() {
        return None;
    }
    let mut source = phi.args.iter().filter(|(p, _)| *p == Some(pred));
    let id = source.next()?.1;
    source.next().is_none().then_some(id)
}

impl Analysis {
    fn same_headers(&self, g: &Graph, b: &Block, class: Id, rx: Id) -> Option<()> {
        if !(2..=32).contains(&b.preds.len()) || !b.phis.iter().any(|p| p.id == class && p.reg < 31)
        {
            return None;
        }
        for (index, &pred) in b.preds.iter().enumerate() {
            if b.preds[..index].contains(&pred) {
                return None;
            }
            let header = incoming(b, class, pred)?;
            let object = self.root(incoming(b, rx, pred)?);
            let p = g.blocks.get(pred)?;
            let a = self.loads.get(&header)?;
            if a.root != object
                || a.offset != 0
                || a.index.is_some()
                || p.ops.end > b.ops.start
                || !g.steps[p.ops.clone()].iter().rev().take(32).any(|s| {
                    let w = s.ins.word;
                    w & 0xffff_fc00 == 0xf940_0000
                        && s.written((w & 31) as u8) == Some(header)
                        && s.read((w >> 5 & 31) as u8)
                            .is_some_and(|v| self.root(v) == object)
                })
            {
                return None;
            }
        }
        Some(())
    }

    pub(super) fn joined_class(
        &mut self,
        g: &Graph,
        m: &Model<'_>,
        b: &Block,
        i: usize,
    ) -> Option<usize> {
        let s = &g.steps[i];
        let ptr = op_id(s, 0)?;
        let load = *self.loads.get(&ptr)?;
        let rx = self.root(s.read(0)?);
        if load.index.is_some() {
            return None;
        }
        self.same_headers(g, b, load.root, rx)?;
        let ty = self.ty(rx)?;
        let info = m.info(ty as u32)?;
        let d = m.md.types.get(info.definition? as usize)?;
        if info.by_ref || !reference(m, info) || d.flags & 0x20 != 0 || d.generic_container != -1 {
            return None;
        }
        let mid = Self::virtual_at_offset(m, ty, load.offset)?;
        let f = &m.md.methods[mid];
        let mask = m.param_mask(f);
        let hidden = Self::hidden(m, mid)?;
        let (_, method) = self.checked_pair(s, load, hidden)?;
        let mem = s.read(MEM)?;
        let prior = &g.steps[b.ops.start.max(i.saturating_sub(24))..i];
        if !register_call(m, f)
            || mask & 255 != (1u128 << hidden) - 1
            || m.md.types.get(f.declaring_type as usize)?.generic_container != -1
            || mask & !s.inputs.iter().fold(0, |a, &(r, _)| a | bit(r)) != 0
            || s.ins.flow == Flow::CallIndirect
                && m.return_mask(mid) & 1 == 0
                && s.written(0).is_some_and(|v| g.uses[v as usize] != 0)
            || ![ptr, method].iter().all(|id| {
                prior.iter().any(|op| {
                    matches!(op.ins.mnemonic.as_str(), "ldr" | "ldp" | "ldur")
                        && op.read(MEM) == Some(mem)
                        && op
                            .ins
                            .memory
                            .as_ref()
                            .is_some_and(|q| !q.writeback && !q.post_index && q.index.is_none())
                        && op.outputs.iter().any(|&(_, v)| v == *id)
                })
            })
        {
            return None;
        }
        self.dispatch_reads.insert(s.ins.pc, (ptr, method));
        Some(mid)
    }

    pub(super) fn bind_joined_classes(&mut self, g: &Graph, m: &Model<'_>, caller: usize) -> bool {
        let mut changed = false;
        let unavailable = std::cell::OnceCell::new();
        for b in &g.blocks {
            if b.preds.len() < 2 {
                continue;
            }
            for i in b.ops.clone() {
                let s = &g.steps[i];
                if s.ins.flow != Flow::CallIndirect || self.calls.contains_key(&s.ins.pc) {
                    continue;
                }
                let Some(mid) = self.joined_class(g, m, b, i) else {
                    continue;
                };
                let missing = unavailable.get_or_init(|| self.unavailable(g, m, caller));
                let mask = m.param_mask(&m.md.methods[mid]);
                if s.inputs
                    .iter()
                    .any(|&(r, v)| mask & bit(r) != 0 && missing.contains(&self.root(v)))
                {
                    self.dispatch_reads.remove(&s.ins.pc);
                    continue;
                }
                self.calls.insert(s.ins.pc, mid);
                changed = true;
            }
        }
        changed
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn receiver_and_header_must_agree_on_each_edge() {
        for (load, valid) in [
            (0xf9400008, true),
            (0xf9400068, false),
            (0xf9400408, false),
            (0xb9400008, false),
        ] {
            let code = [
                0xb4000082u32,
                0xaa0303e0,
                0xf9400008,
                0x14000003,
                0xaa0403e0,
                load,
                0xca080000,
                0xd65f03c0,
            ]
            .into_iter()
            .flat_map(u32::to_le_bytes)
            .collect::<Vec<_>>();
            let g = Graph::build(0x1000, &code, |_| 0, 1).unwrap();
            let mut a = Analysis::default();
            a.track(&g);
            let mut b = g.blocks[3].clone();
            let rx = b.phis.iter().find(|p| p.reg == 0).unwrap().id;
            let phi = b.phis.iter_mut().find(|p| p.reg == 8).unwrap();
            phi.args.reverse();
            let class = phi.id;
            assert_eq!(
                a.same_headers(&g, &b, class, rx).is_some(),
                valid,
                "{load:x}"
            );
            let phi = b.phis.iter_mut().find(|p| p.reg == 8).unwrap();
            phi.args[0].0 = phi.args[1].0;
            assert!(a.same_headers(&g, &b, class, rx).is_none());
        }
    }
}
