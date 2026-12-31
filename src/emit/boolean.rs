//! Carry a managed bool demand backwards through private X0 phis.
//! Rewrite only the copies on proven edges. A pointer tested by CBZ can
//! still be the receiver of a managed call on its nonzero successor.
use super::*;
use crate::graph::{Block, Phi};
use crate::structure::EdgeValues;
use std::collections::HashMap;

fn zero_edge(g: &Graph, pred: &Block, to: u64, input: Id) -> bool {
    let Some(i) = pred.ops.clone().next_back() else {
        return false;
    };
    let s = &g.steps[i];
    let Flow::Conditional(taken) = s.ins.flow else {
        return false;
    };
    let fall = s.ins.pc.wrapping_add(4);
    // A W test cannot establish null for a 64-bit managed reference.
    taken != fall
        && pred.edges == [taken, fall]
        && s.ins.operands.first().is_some_and(|v| v == "x0")
        && s.read(0) == Some(input)
        && match s.ins.mnemonic.as_str() {
            "cbz" => to == taken,
            "cbnz" => to == fall,
            _ => false,
        }
}

// Only shifting the most significant bit all the way down produces an
// unconditionally canonical 0/1 for every input. Require its exact SSA id.
fn high_bit(g: &Graph, pred: &Block, input: Id) -> bool {
    let Some(s) = g.steps[pred.ops.clone()]
        .iter()
        .rev()
        .take(16)
        .find(|s| s.written(0) == Some(input))
    else {
        return false;
    };
    let [dest, _, amount] = s.ins.operands.as_slice() else {
        return false;
    };
    s.ins.mnemonic == "lsr"
        && matches!(
            (dest.as_str(), imm(amount)),
            ("w0", Some(31)) | ("x0", Some(63))
        )
}

enum Leaf {
    Boolean,
    Replace(String),
}

type Joins<'a> = HashMap<Id, (&'a Block, &'a Phi)>;

fn return_phis(g: &Graph) -> Joins<'_> {
    g.blocks
        .iter()
        .flat_map(|b| {
            b.phis
                .iter()
                .filter(|p| p.reg == 0)
                .map(move |p| (p.id, (b, p)))
        })
        .collect()
}

fn prove(
    g: &Graph,
    joins: &Joins<'_>,
    root: Id,
    visible: impl Fn(Id) -> bool,
    leaf: impl Fn(&Block, Id) -> Option<Leaf>,
) -> Option<EdgeValues> {
    // Bound work even on malformed graphs. A nested phi used anywhere
    // outside its single outgoing copy must keep its original word type.
    let mut pending = vec![root];
    let mut changes = EdgeValues::new();
    let mut budget = 256usize;
    while let Some(id) = pending.pop() {
        let &(block, phi) = joins.get(&id)?;
        if !visible(id) || g.uses[id as usize] != 1 || phi.args.is_empty() {
            return None;
        }
        budget = budget.checked_sub(phi.args.len())?;
        for &(from, input) in &phi.args {
            let pred = &g.blocks[from?];
            let expr = if zero_edge(g, pred, block.start, input) {
                "false".to_owned()
            } else if joins.contains_key(&input) {
                pending.push(input);
                continue;
            } else {
                match leaf(pred, input)? {
                    Leaf::Boolean => continue,
                    Leaf::Replace(expr) => expr,
                }
            };
            changes.insert((pred.start, phi.id), expr);
        }
    }
    Some(changes)
}

impl Writer<'_> {
    pub(super) fn boolean_returns(&self) -> EdgeValues {
        let mut edges = EdgeValues::new();
        if self.bool_outputs.is_empty() {
            return edges;
        }
        let joins = return_phis(self.g);
        // A folded lookup or cursor plan may already own the phi.
        let visible = |id: Id| {
            !self.values[id as usize].is_empty()
                && !self.lookup.retired.contains(&id)
                && !self.cursors.contains_key(&id)
        };
        for &root in &self.bool_outputs {
            if !joins.contains_key(&root) {
                continue;
            }
            if let Some(changes) = prove(self.g, &joins, root, visible, |pred, input| {
                let word = &self.values[input as usize];
                if word.is_empty() || word == "null" {
                    return None;
                }
                let expr = if let Some(predicate) = self.bool_masks.get(&input) {
                    predicate.clone()
                } else if let Some(bit @ (0 | 1)) = imm(word) {
                    (bit == 1).to_string()
                } else if self.raw_integers.contains(&input) && high_bit(self.g, pred, input) {
                    format!("(({word}) != 0)")
                } else {
                    return self.managed_bool(input).then_some(Leaf::Boolean);
                };
                Some(Leaf::Replace(expr))
            }) {
                edges.extend(changes);
            }
        }
        edges
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const PC: u64 = 0x1000;
    const RET: u32 = 0xd65f03c0;
    const ONE: u32 = 0x52800020;
    const TREE: [u32; 9] = [
        0xb4000100, // cbz x0,ret
        0xaa0003f3, // mov x19,x0 (keep reference on the other path)
        0x34000061, // cbz w1,negative
        ONE, 0x14000003, // b join
        0x2a2203e8, // mvn w8,w2
        0x531f7d00, // lsr w0,w8,#31
        0xd503201f, // join
        RET,
    ];

    fn graph(words: &[u32]) -> Graph {
        let bytes = words
            .iter()
            .flat_map(|w| w.to_le_bytes())
            .collect::<Vec<_>>();
        Graph::build(PC, &bytes, |_| 0, 1).unwrap()
    }

    fn check(g: &Graph) -> Option<EdgeValues> {
        let root = g
            .steps
            .iter()
            .find(|s| s.ins.flow == Flow::Return)?
            .read(0)?;
        let one = g.steps.iter().find(|s| s.ins.word == ONE)?.written(0)?;
        prove(
            g,
            &return_phis(g),
            root,
            |_| true,
            |b, id| {
                if id == one {
                    Some(Leaf::Replace("true".into()))
                } else {
                    high_bit(g, b, id).then(|| Leaf::Replace("bit != 0".into()))
                }
            },
        )
    }

    #[test]
    fn full_width_zero_edge_and_private_nested_word_phi() {
        let g = graph(&TREE);
        let edges = check(&g).unwrap();
        let result = g.steps[8].read(0).unwrap();
        let inner = g.blocks[g.index[&(PC + 28)]]
            .phis
            .iter()
            .find(|p| p.reg == 0)
            .unwrap()
            .id;
        assert_eq!(edges[&(PC, result)], "false");
        assert_eq!(edges[&(PC + 12, inner)], "true");
        assert_eq!(edges[&(PC + 20, inner)], "bit != 0");
        assert_eq!(edges.len(), 3);
        assert_eq!(g.steps[1].read(0), Some(0));
        let mut wide = TREE;
        wide[6] = 0xd37ffd00; // lsr x0,x8,#63
        assert!(check(&graph(&wide)).is_some());
    }

    #[test]
    fn hidden_phi_or_cycle_cannot_partially_retype_outer_edges() {
        let g = graph(&TREE);
        let root = g.steps[8].read(0).unwrap();
        let changes = prove(
            &g,
            &return_phis(&g),
            root,
            |id| id == root,
            |_, _| Some(Leaf::Boolean),
        );
        assert!(changes.is_none());
        assert!(!zero_edge(&g, &g.blocks[0], PC + 32, 1));
        let cyclic = graph(&[
            ONE, 0xb4000081, // cbz x1,ret
            0xb4000042, // cbz x2,latch
            0x52800000, // mov w0,#0
            0x17fffffd, // latch: back to first test
            RET,
        ]);
        let root = cyclic.steps.last().unwrap().read(0).unwrap();
        assert!(return_phis(&cyclic).contains_key(&root));
        assert!(check(&cyclic).is_none());
    }

    #[test]
    fn cbnz_fallthrough_is_the_zero_path() {
        let g = graph(&[0xb5000040, RET, ONE, 0x17fffffe]);
        let edges = check(&g).unwrap();
        assert_eq!(edges[&(PC, g.steps[1].read(0).unwrap())], "false");
    }

    #[test]
    fn reject_wrong_edge_width_bit_test_and_shared_word() {
        for (i, w) in [
            (0, 0xb5000100), // cbnz x0,ret
            (0, 0x34000100), // cbz w0,ret
            (0, 0xb4000101), // cbz x1,ret
            (0, 0x36000100), // tbz w0,#0,ret
            (6, 0x531e7d00), // lsr w0,w8,#30
            (6, 0x131f7d00), // asr w0,w8,#31
            (7, 0x2a0003e2), // mov w2,w0 observes the nested integer phi
        ] {
            let mut changed = TREE;
            changed[i] = w;
            let g = graph(&changed);
            assert!(check(&g).is_none(), "{w:x}\n{}", g.dump());
        }
    }
}
