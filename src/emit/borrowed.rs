//! A full-width zero in a returned reference is null. Keep this demand
//! off every integer use and off all other uses of the borrowed value.
use super::*;
use crate::structure::EdgeValues;
use std::collections::{HashMap, HashSet};

// Walk backwards from RET through private x0 joins. Stop on the
// first shared result so its other readers retain the raw value.
fn returned(g: &Graph) -> HashSet<Id> {
    let joins = g
        .blocks
        .iter()
        .flat_map(|b| &b.phis)
        .filter(|p| p.reg == 0)
        .map(|p| (p.id, p))
        .collect::<HashMap<_, _>>();
    let mut work = g
        .blocks
        .iter()
        .filter_map(|b| {
            let s = &g.steps[b.ops.end - 1];
            (s.ins.flow == Flow::Return).then(|| s.read(0)).flatten()
        })
        .collect::<Vec<_>>();
    let mut live = HashSet::new();
    while let Some(id) = work.pop() {
        if g.uses[id as usize] == 1
            && live.insert(id)
            && let Some(p) = joins.get(&id)
        {
            work.extend(p.args.iter().map(|&(_, id)| id));
        }
    }
    live
}
fn null_arm(s: &Step, only_returns: &HashSet<Id>, is_ref: impl Fn(Id) -> bool) -> Option<usize> {
    let [dst, a, b, _] = s.ins.operands.as_slice() else {
        return None;
    };
    if dst != "x0" || s.ins.mnemonic != "csel" || !only_returns.contains(&s.written(0)?) {
        return None;
    }
    let (which, other) = if a == "xzr" {
        (1, b)
    } else if b == "xzr" {
        (2, a)
    } else {
        return None;
    };
    (other.starts_with('x') && is_ref(s.read(reg(other)?)?)).then_some(which)
}

impl Writer<'_> {
    fn borrowed_outputs(&self) -> &HashSet<Id> {
        self.borrowed_returns.get_or_init(|| {
            if self
                .model
                .info(self.model.md.methods[self.id].return_type as u32)
                .is_some_and(|t| {
                    crate::infer::reference(self.model, t)
                        && crate::layout::closed_element(self.model, t)
                })
            {
                returned(self.g)
            } else {
                HashSet::new()
            }
        })
    }
    pub(super) fn borrowed_select(&self, s: &Step, left: &str, right: &str) -> Option<String> {
        if self.stack.reference_loads.is_empty() {
            return None;
        }
        let arm = null_arm(s, self.borrowed_outputs(), |id| {
            self.stack.reference_loads.contains(&self.analysis.root(id))
        })?;
        let (a, b) = if arm == 1 {
            ("null", right)
        } else {
            (left, "null")
        };
        Some(format!("({} ? {a} : {b})", self.branch(s)))
    }
    pub(super) fn borrowed_nulls(&self, edges: &mut EdgeValues) {
        if self.stack.reference_loads.is_empty() || self.borrowed_outputs().is_empty() {
            return;
        }
        for p in self.g.blocks.iter().flat_map(|b| &b.phis) {
            if p.reg == 0 && self.borrowed_outputs().contains(&p.id) {
                for &(pred, id) in &p.args {
                    if let Some(pred) = pred
                        && self.values[id as usize] == "0"
                    {
                        edges.insert((self.g.blocks[pred].start, p.id), "null".into());
                    }
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn select_only_nulls_a_private_reference_return() {
        let graph = |words: &[u32]| {
            Graph::build(
                0x1000,
                &words
                    .iter()
                    .flat_map(|w| w.to_le_bytes())
                    .collect::<Vec<_>>(),
                |_| 0,
                1,
            )
            .unwrap()
        };
        let g = graph(&[0x9a9f1100, 0xd65f03c0]);
        assert_eq!(null_arm(&g.steps[0], &returned(&g), |id| id == 8), Some(2));
        assert_eq!(null_arm(&g.steps[0], &returned(&g), |_| false), None);
        for words in [
            &[0x1a9f1100, 0xd65f03c0][..],
            &[0x9a931100, 0xd65f03c0],
            &[0x9a9f1100, 0xaa0003e1, 0xd65f03c0],
        ] {
            let g = graph(words);
            assert_eq!(null_arm(&g.steps[0], &returned(&g), |_| true), None);
        }
    }
}
