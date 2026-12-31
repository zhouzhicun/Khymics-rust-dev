//! Prove a shared exception exit before lowering branches. Neither the
//! rendered exception type alone nor a common landing pad is sufficient.
use super::*;
use crate::{graph::exception::ExceptionGraph, helpers::Helper};
use std::collections::{HashMap, HashSet};

pub(super) fn authorize(
    g: &Graph,
    eh: &ExceptionGraph,
    helpers: &HashMap<u64, Helper>,
    codes: &mut [Code],
) {
    if matches!(eh, ExceptionGraph::Malformed | ExceptionGraph::MissingFrame) {
        return;
    }
    let protected: HashSet<_> = eh.edges().iter().map(|e| e.call).collect();
    for (b, c) in g.blocks.iter().zip(codes) {
        let Some(exit) = c.exit.as_deref() else {
            continue;
        };
        if !exit.starts_with("throw new ")
            || !b.edges.is_empty()
            || !c.body.is_empty()
            || b.phis.iter().any(|p| p.reg != MEM)
            || c.class_guard
            || c.metadata_guard
            || c.switch.is_some()
            || c.condition.is_some()
        {
            continue;
        }
        let ops = &g.steps[b.ops.clone()];
        let Some(first) = ops.first() else { continue };
        let Flow::Call(target) = first.ins.flow else {
            continue;
        };
        let Some(h) = helpers.get(&target) else {
            continue;
        };
        if ops.iter().any(|s| protected.contains(&s.ins.pc)) {
            continue;
        }
        c.direct_throw = match ops {
            [_] if h.args == 0 => h
                .exception()
                .is_some_and(|name| exit == format!("throw new System.{name}();")),
            [_, _] | [_, _, _]
                if *h == array_check::MISMATCH && exit == crate::structure::ARRAY_THROW =>
            {
                array_check::immediate_raise(g, b.ops.start, |t| {
                    helpers.get(&t).is_some_and(|h| {
                        !h.returns
                            && matches!(
                                h.name,
                                "il2cpp_raise_exception"
                                    | "il2cpp_codegen_raise_exception"
                                    | "il2cpp_codegen_raise_exception_reset_trace"
                            )
                    })
                })
                .is_some()
            }
            _ => false,
        };
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::graph::exception::ExceptionEdge;
    fn protected(pc: u64) -> ExceptionGraph {
        ExceptionGraph::Decoded {
            edges: vec![ExceptionEdge {
                call: pc,
                landing_pad: 0x500,
                site: 0,
            }],
            dispatches: vec![],
            sites: vec![],
            handler: None,
        }
    }
    fn proof(ops: &[u32], text: &str, eh: ExceptionGraph) -> bool {
        let bytes: Vec<_> = ops.iter().flat_map(|v| v.to_le_bytes()).collect();
        let helpers = HashMap::from([
            (
                0x100,
                Helper::new("il2cpp_codegen_throw_null_reference_exception", 0, false),
            ),
            (0x200, array_check::MISMATCH),
            (
                0x300,
                Helper::new("il2cpp_codegen_raise_exception", 2, false),
            ),
        ]);
        let g = Graph::build_with_islands(
            0,
            &bytes,
            |pc| if pc == 0x300 { 3 } else { 0 },
            0,
            |pc| pc == 0x100 || pc == 0x300,
            |_| None,
        )
        .unwrap();
        let mut codes = vec![Code {
            exit: Some(text.into()),
            ..Default::default()
        }];
        authorize(&g, &eh, &helpers, &mut codes);
        codes[0].direct_throw
    }
    #[test]
    fn verify_helper_identity_and_call_site_protection() {
        const THROW: &str = "throw new System.NullReferenceException();";
        let b = [0x94000040];
        assert!(proof(&b, THROW, ExceptionGraph::NoTable));
        assert!(!proof(&b, THROW, protected(0)));
        assert!(!proof(&b, THROW, ExceptionGraph::Malformed));
        assert!(!proof(&b, THROW, ExceptionGraph::MissingFrame));
        assert!(!proof(
            &b,
            crate::structure::RANGE_THROW,
            ExceptionGraph::NoTable
        ));
    }
    #[test]
    fn both_factory_and_raise_must_be_private_and_unprotected() {
        let mut ops = [0x94000080, 0xaa1f03e1, 0x940000be];
        let ok = |ops: &[u32], eh| proof(ops, crate::structure::ARRAY_THROW, eh);
        assert!(ok(&ops, ExceptionGraph::NoTable));
        for pc in [0, 8] {
            assert!(!ok(&ops, protected(pc)));
        }
        for word in [0xaa0003e1, 0xf9000260, 0x9400003f] {
            ops[1] = word;
            assert!(!ok(&ops, ExceptionGraph::NoTable));
        }
    }
}
