//! Recover a managed enumeration cleanup from its normal and exceptional
//! call sites. The region begins after GetEnumerator has returned; failure
//! during creation must never run Dispose.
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
        let e = self.analysis.enumeration.as_ref()?;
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
