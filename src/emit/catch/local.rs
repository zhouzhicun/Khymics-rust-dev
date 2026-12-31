//! A null-guarded void instance call protected in isolation. The catch
//! discards a System.Exception and immediately joins the very same
//! continuation as the successful call. The receiver load and all the
//! work after that call stay outside the protected region.
use super::super::Writer;
use crate::{
    arm64::Flow,
    graph::{
        FLAGS, Graph, Id, MEM, bit,
        exception::{Detached, ExceptionGraph, Wrapper},
    },
    helpers::{destination, page},
    structure::Code,
};

// Require the entire LSDA interval to be a single block consisting of
// the hidden context clear and a direct call, with no incoming bypass.
fn guarded(g: &Graph, start: u64, end: u64, call: u64) -> Option<(usize, usize, Id, u64)> {
    let i = *g.index.get(&start)?;
    let b = &g.blocks[i];
    let [from] = b.preds.as_slice() else {
        return None;
    };
    let pred = &g.blocks[*from];
    let test = &g.steps[pred.ops.end - 1];
    let [zero, invoke] = &g.steps[b.ops.clone()] else {
        return None;
    };
    let Flow::Call(target) = invoke.ins.flow else {
        return None;
    };
    if start.checked_add(4)? != call
        || call.checked_add(4)? != end
        || zero.ins.pc != start
        || invoke.ins.pc != call
        || zero.ins.word != 0xaa1f03e1
        || b.edges != [end]
        || b.phis.iter().any(|p| p.reg != MEM)
        || pred.edges != [end, start]
        || test.ins.pc + 4 != start
        || test.ins.word != 0xb4000060
        || test.read(0)? != invoke.read(0)?
    {
        return None;
    }
    Some((i, *g.index.get(&end)?, invoke.read(0)?, target))
}

// The wrapper, its calls and the landing pad may destroy scratch
// registers and one nonvolatile register. Reject a path that observes
// any such register before a normal definition. Include loop backedges.
fn unobserved(g: &Graph, start: usize, saved: u32) -> Option<()> {
    let mut seen = vec![0u128; g.blocks.len()];
    let clobbered =
        ((1 << 19) - 1) | bit(30) | bit(FLAGS) | bit(saved as u8) | (((1u128 << 32) - 1) << 32);
    let mut todo = vec![(start, clobbered)];
    while let Some((i, mask)) = todo.pop() {
        let mut live = mask & !seen[i];
        if live == 0 {
            continue;
        }
        seen[i] |= live;
        let b = &g.blocks[i];
        for op in &g.steps[b.ops.clone()] {
            if op.inputs.iter().any(|&(r, _)| live & bit(r) != 0) {
                return None;
            }
            for &(r, _) in &op.outputs {
                live &= !bit(r);
            }
            if live == 0 {
                break;
            }
        }
        // A preserved register is observable to a caller even when
        // RET itself only reads the link register.
        if live & bit(saved as u8) != 0
            && (b.edges.is_empty() || b.edges.iter().any(|pc| !g.index.contains_key(pc)))
        {
            return None;
        }
        if live != 0 {
            for pc in &b.edges {
                if let Some(&t) = g.index.get(pc) {
                    todo.push((t, live));
                }
            }
        }
    }
    Some(())
}

// A protected call inside a loop may reuse a metadata slot loaded once
// before the header. Trace every incoming path to the very same GOT
// slot. A path to entry without a definition fails, as does any clobber.
fn held_slot(g: &Graph, at: usize, reg: u32) -> Option<u64> {
    let mut seen = vec![false; g.blocks.len()];
    let mut todo = vec![at];
    let mut answer = None;
    while let Some(i) = todo.pop() {
        if std::mem::replace(&mut seen[i], true) {
            continue;
        }
        let b = &g.blocks[i];
        let ops = &g.steps[b.ops.clone()];
        if let Some(n) = ops.iter().rposition(|s| s.written(reg as u8).is_some()) {
            let load = &ops[n];
            let w = load.ins.word;
            if w & 0xffc003ff != 0xf9400000 | (reg << 5) | reg {
                return None;
            }
            let base = load.read(reg as u8)?;
            let def = ops[..n]
                .iter()
                .rev()
                .find(|s| s.written(reg as u8) == Some(base))?;
            if def.ins.word & 0x9f00001f != 0x90000000 | reg {
                return None;
            }
            let slot =
                page(def.ins.pc, def.ins.word)?.checked_add(u64::from(w >> 10 & 4095) * 8)?;
            if answer.replace(slot).is_some_and(|old| old != slot) {
                return None;
            }
        } else {
            if i == 0 || b.preds.is_empty() {
                return None;
            }
            todo.extend(&b.preds);
        }
    }
    answer
}

impl Writer<'_> {
    pub(in crate::emit) fn local_catch(
        &self,
        bytes: &[u8],
        eh: &ExceptionGraph,
        codes: &mut [Code],
    ) -> Option<()> {
        let ExceptionGraph::Decoded { sites, edges, .. } = eh else {
            return None;
        };
        let [edge] = edges.as_slice() else {
            return None;
        };
        let site = &sites[edge.site];
        let g = self.g;
        let (i, join, receiver, target) = guarded(g, site.start, site.end, edge.call)?;
        let m = &self.model.md.methods[self.model.unique(target)?];
        let ret = self.model.info(m.return_type as u32)?;
        let recv = self.model.info(self.analysis.ty(receiver)? as u32)?;
        if recv.kind != 0x12
            || recv.by_ref
            || recv.definition != Some(m.declaring_type)
            || ret.kind != 1
            || ret.by_ref
            // Only a public, nonvirtual instance method can be invoked
            // directly by name without selecting another override.
            || m.flags & 0x57 != 6
            || m.generic_container != -1
            || !m.parameters.is_empty()
            || m.name.starts_with('.')
        {
            return None;
        }
        let c = &mut codes[i];
        let [statement] = c.body.as_slice() else {
            return None;
        };
        let object = &self.values[receiver as usize];
        if object.is_empty()
            || !object
                .bytes()
                .all(|ch| ch.is_ascii_alphanumeric() || ch == b'_')
            || *statement != format!("{object}.{}();", m.name)
            || c.exit.is_some()
            || c.condition.is_some()
            || c.switch.is_some()
            || c.class_guard
            || c.metadata_guard
        {
            return None;
        }
        let d = eh.shared_dispatch()?;
        let code = Detached::new(g.steps.first()?.ins.pc, bytes, g);
        let saved = (code.word(d.matched)? >> 16) & 31;
        if !(19..=28).contains(&saved) || d.writes & !(0x3ffff | (1 << saved)) != 0 {
            return None;
        }
        let handler = Wrapper {
            model: self.model,
            code: &code,
            sites,
        }
        .managed_catch(&d, &site.actions, |reg| held_slot(g, i, reg))?;
        if destination(handler, code.word(handler)?, false) != Some(site.end) {
            return None;
        }
        unobserved(g, join, saved)?;
        c.body = vec![
            "try".into(),
            "{".into(),
            format!("    {statement}"),
            "}".into(),
            "catch (global::System.Exception)".into(),
            "{".into(),
            "}".into(),
        ];
        Some(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    const CALL: u32 = 0x94000100;
    const RET: u32 = 0xd65f03c0;
    fn graph(words: &[u32]) -> Graph {
        let bytes = words
            .iter()
            .copied()
            .flat_map(u32::to_le_bytes)
            .collect::<Vec<_>>();
        Graph::build(0x1000, &bytes, |_| 1, 0).unwrap()
    }

    #[test]
    fn exact_receiver_test_and_protected_call() {
        let ops = [0xb4000060, 0xaa1f03e1, CALL, RET];
        let g = graph(&ops);
        assert!(guarded(&g, 0x1004, 0x100c, 0x1008).is_some());
        for (start, end, call) in [
            (0x1000, 0x100c, 0x1008),
            (0x1004, 0x1010, 0x1008),
            (0x1004, 0x100c, 0x1004),
        ] {
            assert!(guarded(&g, start, end, call).is_none());
        }
        for (at, other) in [
            (0, 0xb4000061),
            (0, 0x34000060),
            (0, 0xb5000060),
            (1, 0xaa1f03e0),
            (1, 0xaa0203e1),
            (2, 0xd63f0100),
        ] {
            let mut bad = ops;
            bad[at] = other;
            assert!(guarded(&graph(&bad), 0x1004, 0x100c, 0x1008).is_none());
        }
    }

    #[test]
    fn clobbered_inputs_dead_on_every_continuation() {
        let ops = [
            0xaa1303fe, 0xb4000053, 0xaa1303f4, 0xaa1403e0, 0xaa1303f5, RET,
        ];
        // X20 is overwritten on one branch but observed on the other.
        assert!(unobserved(&graph(&ops), 0, 20).is_none());
        assert!(unobserved(&graph(&ops), 0, 21).is_some());
        assert!(unobserved(&graph(&ops), 0, 22).is_none());
        assert!(unobserved(&graph(&[0xaa1303fe, 0xaa1303f4, 0xaa1403e0, RET]), 0, 20).is_some());
        assert!(unobserved(&graph(&[0xaa1303fe, 0xaa0803e0, RET]), 0, 20).is_none());
    }

    #[test]
    fn metadata_must_survive_every_loop_backedge() {
        let ops = [
            0x90000014, 0xf941de94, 0xb4000060, 0xaa1f03e1, CALL, 0xd503201f, 0xb5ffff80, RET,
        ];
        let slot = |ops: &[u32]| {
            let g = graph(ops);
            held_slot(&g, g.index[&0x100c], 20)
        };
        assert_eq!(slot(&ops), Some(0x13b8));
        for (at, other) in [
            (0, 0x90000013),
            (1, 0xf941de74),
            (5, 0xaa1303f4),
            (5, 0x2a1303f4),
        ] {
            let mut bad = ops;
            bad[at] = other;
            assert_eq!(slot(&bad), None);
        }
    }
}
