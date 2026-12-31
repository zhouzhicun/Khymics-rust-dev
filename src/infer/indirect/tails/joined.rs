//! A shared return block can merge the three trampoline pointers of
//! several delegate instances. Resolve all three on the same incoming
//! edge. A common target slot by itself is insufficient.
use super::*;
use crate::graph::{Block, Reg};

fn incoming(b: &Block, pred: usize, reg: Reg, id: Id) -> Option<Id> {
    let Some(p) = b.phis.iter().find(|p| p.id == id) else {
        return Some(id);
    };
    if p.reg != reg || p.args.len() != b.preds.len() {
        return None;
    }
    // A missing edge or an ambiguous source must reject the entire join.
    // The same projection is required to succeed for every predecessor.
    let mut sources = p
        .args
        .iter()
        .filter_map(|&(edge, src)| (edge == Some(pred)).then_some(src));
    let source = sources.next()?;
    sources.next().is_none().then_some(source)
}

fn project(b: &Block, pred: usize, s: &Step) -> Option<Step> {
    if b.preds.iter().filter(|&&p| p == pred).count() != 1 {
        return None;
    }
    let inputs = s
        .inputs
        .iter()
        .map(|&(r, v)| Some((r, incoming(b, pred, r, v)?)))
        .collect::<Option<_>>()?;
    Some(Step {
        ins: s.ins.clone(),
        inputs,
        outputs: vec![],
    })
}

impl Analysis {
    pub(super) fn joined_delegate(
        &self,
        g: &Graph,
        m: &Model<'_>,
        caller: usize,
        b: &Block,
        unavailable: &HashSet<Id>,
        plan: &Plan,
    ) -> Option<(usize, MethodDef<'static>, DelegateJoin)> {
        let i = b.ops.end - 1;
        let s = &g.steps[i];
        let target = op_id(s, 0)?;
        let receiver = s.read(0)?;
        let private_phi = |id: Id| {
            g.uses[id as usize] == 1
                && b.phis
                    .iter()
                    .any(|p| p.id == id && p.args.len() == b.preds.len())
        };
        if !(2..=16).contains(&b.preds.len())
            || !private_phi(target)
            || !private_phi(receiver)
            || g.steps[b.ops.start..i].iter().any(|p| !restore(p, plan))
        {
            return None;
        }
        let mut result = None;
        let mut identity = None;
        let mut join = DelegateJoin {
            target,
            ..Default::default()
        };
        for &index in &b.preds {
            let pred = g.blocks.get(index)?;
            if g.index.get(&pred.start) != Some(&index)
                || pred.edges != [b.start]
                || pred.start >= b.start
                || pred.switch.is_some()
            {
                return None;
            }
            let edge = project(b, index, s)?;
            let prior = &g.steps[pred.ops.start.max(pred.ops.end.saturating_sub(32))..pred.ops.end];
            let (mid, sig, rx, ids) = self.delegate_at(m, prior, &edge)?;
            let ty = self.ty(rx)?;
            if *identity.get_or_insert((ty, mid)) != (ty, mid) {
                return None;
            }
            let mask = m.param_mask(&sig);
            let hidden = (mask & 255).count_ones() as u8;
            if !private_phi(s.read(hidden)?)
                || !generic::private_target(s, hidden)
                || !signature(m, caller, &sig, &edge, |v| {
                    !unavailable.contains(&self.root(v))
                })
            {
                return None;
            }
            for id in ids {
                let root = self.pointer_source(prior, id)?;
                if g.uses[id as usize] != 1 || g.uses[root as usize] != 1 {
                    return None;
                }
                join.private.extend([id, root]);
            }
            join.edges
                .push((pred.start, receiver, DelegateOperand::Value(rx)));
            for (r, is_receiver, t) in m.abi_inputs(&sig) {
                if is_receiver {
                    continue;
                }
                let formal = m.info(t as u32)?;
                let value = edge.read(r)?;
                let phi = s.read(r)?;
                if formal.by_ref {
                    return None;
                }
                // Only retype private boolean copies. Other inputs must
                // already have the exact declared reference identity.
                if formal.kind == 2 && value != phi && private_phi(phi) {
                    let op = self.edge_boolean(m, prior, value, r)?;
                    join.edges.push((pred.start, phi, op));
                } else if self.ty(value) != Some(t) || !(formal.kind == 2 || reference(m, formal)) {
                    return None;
                }
            }
            result = Some((mid, sig));
        }
        let (mid, sig) = result?;
        Some((mid, sig, join))
    }

    fn edge_boolean(
        &self,
        m: &Model<'_>,
        prior: &[Step],
        value: Id,
        r: Reg,
    ) -> Option<DelegateOperand> {
        let boolean = |id| {
            self.ty(id)
                .and_then(|ty| m.info(ty as u32))
                .is_some_and(|t| t.kind == 2 && !t.by_ref)
        };
        if boolean(value) {
            return Some(DelegateOperand::Value(value));
        }
        let op = prior.iter().rev().find(|p| p.written(r) == Some(value))?;
        match op.ins.word & 0x7fff_ffe0 {
            0x2a1f_03e0 | 0x5280_0000 => Some(DelegateOperand::Bool(false)),
            0x5280_0020 => Some(DelegateOperand::Bool(true)),
            word if word & 0xffff_fc00 == 0x1200_0000 || word & 0xffff_fc00 == 0x1240_0000 => {
                let src = op.read(((word >> 5) & 31) as Reg)?;
                boolean(src).then_some(DelegateOperand::Value(src))
            }
            _ => None,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    // The incoming paths load the three delegate fields from different
    // objects. They also have different memory versions and boolean arguments.
    fn diamond() -> Graph {
        let bytes = [
            0xb4000105u32, // cbz x5, right
            0xf90003ff,    // str xzr,[sp]
            0xf94020a0,    // ldr x0,[x5,#64]
            0x52800021,    // mov w1,#1
            0x120000c2,    // and w2,w6,#1
            0xf94014a3,    // ldr x3,[x5,#40]
            0xf9400ca4,    // ldr x4,[x5,#24]
            0x14000007,    // b join
            0xf90003ff,    // right: str xzr,[sp]
            0xf94020e0,    // ldr x0,[x7,#64]
            0x2a1f03e1,    // mov w1,wzr
            0x2a1f03e2,    // mov w2,wzr
            0xf94014e3,    // ldr x3,[x7,#40]
            0xf9400ce4,    // ldr x4,[x7,#24]
            0xd61f0080,    // join: br x4
        ]
        .into_iter()
        .flat_map(u32::to_le_bytes)
        .collect::<Vec<_>>();
        Graph::build(0x4000, &bytes, |_| 0, 0).unwrap()
    }

    #[test]
    fn projection_tracks_each_register_and_memory_on_the_same_edge() {
        let g = diamond();
        let mut b = g.blocks[3].clone();
        assert_eq!(b.preds, [1, 2]);
        let jump = &g.steps[b.ops.end - 1];
        assert_eq!(jump.ins.flow, Flow::JumpIndirect);
        // Do not depend on the storage order of a phi's input records.
        b.phis
            .iter_mut()
            .find(|p| p.reg == 3)
            .unwrap()
            .args
            .reverse();
        for (pred, start) in [(1, 1), (2, 8)] {
            let s = project(&b, pred, jump).unwrap();
            assert_eq!(s.ins.pc, jump.ins.pc);
            assert_eq!(s.read(MEM), Some(g.steps[start].written(MEM).unwrap()));
            for r in 0..=4 {
                assert_eq!(
                    s.read(r),
                    Some(g.steps[start + 1 + usize::from(r)].written(r).unwrap())
                );
            }
            for r in [5, 6, 7, 30, SP] {
                assert_eq!(s.read(r), Some(Id::from(r)));
            }
        }
    }

    #[test]
    fn projection_refuses_missing_duplicate_and_foreign_edges() {
        let g = diamond();
        let jump = &g.steps[14];
        let block = &g.blocks[3];
        assert!(project(block, 0, jump).is_none());
        for reg in [0, 1, 2, 3, 4, MEM] {
            for cause in 0..6 {
                let mut b = block.clone();
                let p = b.phis.iter_mut().find(|p| p.reg == reg).unwrap();
                match cause {
                    0 => {
                        p.args.pop();
                    }
                    1 => p.args[1].0 = Some(1), // duplicate
                    2 => p.args[1].0 = Some(0), // not a direct predecessor
                    3 => p.args[1].0 = None,    // synthetic entry
                    4 => p.reg = 7,             // wrong register
                    _ => b.preds[1] = 1,        // same predecessor listed twice
                }
                assert!(project(&b, 2, jump).is_none(), "{reg} {cause}");
                if cause == 1 || cause == 5 {
                    assert!(project(&b, 1, jump).is_none());
                }
            }
        }
    }
}
