//! Recover managed cleanup from matching normal and exceptional exits.
//! Enter the protected region only after acquisition has succeeded.
mod resource;
use super::{Code, Flow, Writer};
use crate::{
    graph::{
        Graph,
        exception::{Detached, Dispose, ExceptionGraph, Wrapper},
    },
    helpers::exception_wrapper,
    infer::enumeration::Enumeration,
    native::{CatchType, ExceptionAction},
    structure::{EdgeValues, cleanup::Cleanup},
};

// The normal MethodSpec was proven by fixed_call. When its address is
// reused in a handler the nonvolatile register must be unchanged along
// every path from the preheader through every exceptional predecessor.
fn preserved_slot(g: &Graph, e: &Enumeration, region: &Cleanup) -> Option<u32> {
    let prefix = &g.steps[g.blocks[e.dispose_block].ops.start..e.dispose];
    let load = prefix.iter().rev().find(|s| s.written(1).is_some())?;
    let reg = (load.ins.word >> 5) & 31;
    if !(19..=28).contains(&reg) || load.ins.word != 0xf9400001 | (reg << 5) {
        return None;
    }
    let changed = |s: &crate::graph::Step| s.written(reg as u8).is_some();
    if prefix.iter().any(changed)
        || g.blocks
            .iter()
            .enumerate()
            .any(|(i, b)| region.inside[i] && g.steps[b.ops.clone()].iter().any(changed))
    {
        return None;
    }
    Some(reg)
}

// All throwing calls inside the region must be covered, and no unrelated
// protected call may be assigned to this cleanup. The graph's edges are
// linked in instruction order, not address order.
fn covered(g: &Graph, region: &Cleanup, eh: &ExceptionGraph) -> bool {
    let mut calls = eh.edges().iter();
    for (i, b) in g.blocks.iter().enumerate() {
        if !region.inside[i] {
            continue;
        }
        for s in &g.steps[b.ops.clone()] {
            match s.ins.flow {
                Flow::Call(_) | Flow::CallIndirect => {
                    if calls.next().map(|e| e.call) != Some(s.ins.pc) {
                        return false;
                    }
                }
                Flow::Return | Flow::JumpIndirect | Flow::Trap => return false,
                _ => (),
            }
        }
    }
    calls.next().is_none()
}

impl Writer<'_> {
    pub(super) fn finally_body(
        &self,
        bytes: &[u8],
        eh: &ExceptionGraph,
        codes: &[Code],
        edge_values: &EdgeValues,
    ) -> Option<String> {
        let ExceptionGraph::Decoded { sites, edges, .. } = eh else {
            return None;
        };
        let d = eh.shared_dispatch()?;
        let [
            ExceptionAction::Catch {
                target: CatchType::Address(info),
                ..
            },
            ExceptionAction::Cleanup,
        ] = sites[edges.first()?.site].actions.as_slice()
        else {
            return None;
        };
        if !exception_wrapper(&self.model.native, *info) {
            return None;
        }
        let g = self.g;
        let Some(e) = self.analysis.enumeration.as_ref() else {
            return self
                .resource_body(bytes, eh, &d, codes, edge_values)
                .or_else(|| self.conditional_release(bytes, eh, &d, codes, edge_values));
        };
        let region = Cleanup::find(g, e.create_block, e.dispose_block)?;
        if !covered(g, &region, eh) {
            return None;
        }
        let s = &g.steps[e.dispose];
        let Flow::Call(target) = s.ins.flow else {
            return None;
        };
        let expected = Dispose {
            target,
            spec: e.spec,
            link: u32::try_from(e.link).ok()?,
            continuation: s.ins.pc.checked_add(4)?,
            forwarded: g
                .steps
                .get(e.dispose + 1)
                .and_then(|next| match next.ins.flow {
                    Flow::Jump(t) if next.ins.pc == s.ins.pc + 4 && g.index.contains_key(&t) => {
                        Some(t)
                    }
                    _ => None,
                }),
            slot_reg: preserved_slot(g, e, &region),
            exhausted: self
                .model
                .info(self.model.md.methods[self.id].return_type as u32)
                .filter(|t| !t.by_ref && t.kind == 2)
                .and_then(|_| exhausted(g, e.next, e.dispose, e.dispose_block)),
        };
        let code = Detached::new(g.steps.first()?.ins.pc, bytes, g);
        Wrapper {
            model: self.model,
            code: &code,
            sites,
        }
        .disposes(&d, &expected)?;
        let dispose = format!("__enumerator{}.Dispose();", e.current);
        region.fold(g, codes, &self.values, edge_values, &self.lookup, &dispose)
    }
}

// Match a boolean return across Dispose. Promotion has proved that
// MoveNext returns bool and its false edge branches to this exit. Trace
// the actual saved value through SSA so a merge or clobber fails closed.
fn exhausted(g: &Graph, next: usize, dispose: usize, block: usize) -> Option<(u32, bool)> {
    let tail = g.steps.get(dispose + 1..g.blocks[block].ops.end)?;
    let [mask, rest @ .., ret] = tail else {
        return None;
    };
    let w = mask.ins.word;
    let reg = (w >> 5) & 31;
    if !(19..=28).contains(&reg)
        || w != 0x12000000 | reg << 5
        || mask.ins.pc != g.steps[dispose].ins.pc + 4
        || ret.ins.word != 0xd65f03c0
    {
        return None;
    }
    // From the join to RET permit only frame teardown. In particular,
    // no additional live register may affect the observable result.
    for s in rest {
        let w = s.ins.word;
        let pair = matches!(w & 0xffc003e0, 0xa94003e0 | 0xa8c003e0)
            && (19..=30).contains(&(w & 31))
            && (19..=30).contains(&((w >> 10) & 31))
            && w & 31 != (w >> 10) & 31;
        if !pair && w & 0xffc003ff != 0x910003ff {
            return None;
        }
    }
    let result = g.steps[next].written(0)?;
    let mut value = mask.read(reg as u8)?;
    let mut inverted = false;
    for op in g.steps.get(next + 1..dispose)?.iter().rev() {
        if !op.outputs.iter().any(|&(_, id)| id == value) {
            continue;
        }
        let w = op.ins.word;
        let src = if w & 0xffe0ffe0 == 0x2a0003e0 {
            (w >> 16) & 31
        } else if !inverted && w & 0xfffffc00 == 0x52000000 {
            inverted = true;
            (w >> 5) & 31
        } else {
            return None;
        };
        value = op.read(src as u8)?;
        if value == result {
            return Some((reg, inverted));
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn exhausted_value_is_from_move_next_and_only_used_as_bool_return() {
        let check = |words: &[u32]| {
            let bytes: Vec<_> = words.iter().flat_map(|w| w.to_le_bytes()).collect();
            let g = Graph::build(0x1000, &bytes, |_| 1, 1).unwrap();
            exhausted(&g, 0, 3, 0)
        };
        // BL MoveNext; MOV W21,W0; EOR W19,W21,1; BL Dispose;
        // AND W0,W19,1; LDP X20,X19,[SP,#64]; ADD SP,SP,80; RET.
        let words = [
            0x94000080, 0x2a0003f5, 0x520002b3, 0x94000080, 0x12000260, 0xa9444ff4, 0x910143ff,
            0xd65f03c0,
        ];
        assert_eq!(check(&words), Some((19, true)));
        let mut copy = words;
        copy[2] = 0x2a1503f3;
        assert_eq!(check(&copy), Some((19, false)));
        for (i, w) in [
            (1, 0x2a0103f5),
            (1, 0x94000081),
            (2, 0x520006b3),
            (2, 0x520002b4),
            (4, 0x12000660),
            (5, 0xa9444ff0),
            (5, 0xa9444ff3),
            (5, 0xf90003f3),
            (6, 0x52800000),
        ] {
            let mut bad = words;
            bad[i] = w;
            assert_eq!(check(&bad), None, "perturbation {w:x}");
        }
    }
}
