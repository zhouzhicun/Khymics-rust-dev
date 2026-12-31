//! Carry managed types backwards through private return phis.
//! Rewrite only the copies on proven edges. A pointer tested by CBZ can
//! still be the receiver of a managed call on its nonzero successor.
use super::*;
use crate::graph::{Block, Phi, SP};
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

// The zero successor may end in a bare RET rather than merging with
// the other arm. The guard dominates a single-entry return block, and
// the exact SSA id survives the epilogue. The other arm still owns the
// managed reference and can use it as a call receiver.
pub(super) fn zero_return(g: &Graph, ret: usize) -> bool {
    let idx = g.blocks.partition_point(|b| b.ops.end <= ret);
    let Some(b) = g.blocks.get(idx) else {
        return false;
    };
    if idx == 0 || b.ops.end != ret + 1 || b.preds.len() != 1 {
        return false;
    }
    let s = &g.steps[ret];
    s.ins.flow == Flow::Return
        && s.read(0)
            .is_some_and(|id| zero_edge(g, &g.blocks[b.preds[0]], b.start, id))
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

fn return_phis(g: &Graph, mask: u32) -> Joins<'_> {
    g.blocks
        .iter()
        .flat_map(|b| {
            b.phis
                .iter()
                .filter(|p| p.reg < SP && mask & (1 << p.reg) != 0)
                .map(move |p| (p.id, (b, p)))
        })
        .collect()
}

fn prove(
    g: &Graph,
    joins: &Joins<'_>,
    root: Id,
    mut visible: impl FnMut(Id) -> bool,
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

// A return register is often filled from a saved register just before
// the epilogue. Follow only unmodified, single-use register copies.
// Once the source phi is proved canonical, MOV W and MOV X agree.
fn copied_return(g: &Graph, b: &Block) -> Option<(Id, Reg, Id)> {
    let (ret, body) = g.steps[b.ops.clone()].split_last()?;
    if ret.ins.flow != Flow::Return {
        return None;
    }
    let output = ret.read(0)?;
    let (mut r, mut input) = (0, output);
    for step in body.iter().rev().take(16) {
        if step.written(r) != Some(input) {
            continue;
        }
        if step.ins.word & 0x7fe0_ffe0 != 0x2a00_03e0 || g.uses[input as usize] != 1 {
            return None;
        }
        r = ((step.ins.word >> 16) & 31) as Reg;
        if r >= SP {
            return None;
        }
        input = step.read(r)?;
    }
    (input != output
        && g.uses[input as usize] == 1
        && b.phis.iter().any(|p| p.reg == r && p.id == input))
    .then_some((output, r, input))
}

fn gpr_return(g: &Graph, b: &Block, allow_word_copy: bool) -> Option<Id> {
    let ret = g.steps.get(b.ops.clone())?.last()?;
    if ret.ins.flow != Flow::Return {
        return None;
    }
    let output = ret.read(0)?;
    if g.uses[output as usize] != 1 {
        return None;
    }
    if allow_word_copy && let Some((_, _, input)) = copied_return(g, b) {
        return Some(input);
    }
    Some(output)
}

impl Writer<'_> {
    pub(super) fn signed_copies(&self, edges: &mut EdgeValues) {
        let result = self
            .model
            .info(self.model.md.methods[self.id].return_type as u32)
            .filter(|t| !t.by_ref)
            .map(|t| t.kind);
        let signed = result == Some(8);
        // String, class, object or SZARRAY. No byrefs or open instances.
        let reference = matches!(result, Some(0x0e | 0x12 | 0x1c | 0x1d));
        if self.signed_stores.is_empty() && !signed && !reference {
            return;
        }
        for b in &self.g.blocks {
            if b.phis.is_empty() {
                continue;
            }
            // Retype only incoming constants on a private return merge.
            // The original definition can still have other, unsigned users.
            let output = gpr_return(self.g, b, signed);
            for p in &b.phis {
                let returned = output == Some(p.id);
                let null = reference && returned && p.reg == 0;
                if p.reg >= SP
                    || !(self.signed_stores.contains(&p.id) || signed && returned || null)
                    || self.values[p.id as usize].is_empty()
                    || self.lookup.retired.contains(&p.id)
                    || self.cursors.contains_key(&p.id)
                {
                    continue;
                }
                for &(from, id) in &p.args {
                    let Some(pred) = from else { continue };
                    let word = &self.values[id as usize];
                    if null {
                        if word == "0" && self.constants.bits(id) == Some(0) {
                            edges.insert((self.g.blocks[pred].start, p.id), "null".into());
                        }
                    } else if let Some(bits) = self.constants.bits(id)
                        && let Some(v) = packed::signed_word(word, bits)
                    {
                        let literal = crate::named::integer(8, i64::from(v))
                            .map_or_else(|| v.to_string(), String::from);
                        edges.insert((self.g.blocks[pred].start, p.id), literal);
                    }
                }
            }
        }
    }

    pub(super) fn boolean_returns(&self) -> (EdgeValues, std::collections::HashSet<Id>) {
        let mut typed = std::collections::HashSet::new();
        let mut edges = EdgeValues::new();
        if self.bool_outputs.is_empty() {
            return (edges, typed);
        }
        let mut mask = 1;
        let mut copies = Vec::new();
        for b in &self.g.blocks {
            if let Some((output, r, source)) = copied_return(self.g, b)
                && self.bool_outputs.contains(&output)
                && self.values[output as usize] == self.values[source as usize]
            {
                copies.push(source);
                mask |= 1 << r;
            }
        }
        let joins = return_phis(self.g, mask);
        // A folded lookup or cursor plan may already own the phi.
        let visible = |id: Id| {
            !self.values[id as usize].is_empty()
                && !self.lookup.retired.contains(&id)
                && !self.cursors.contains_key(&id)
        };
        for &root in self.bool_outputs.iter().chain(&copies) {
            if !joins.contains_key(&root) {
                continue;
            }
            // Collect declarations transactionally. A late non-boolean leaf
            // must invalidate every nested merge, including earlier siblings.
            let mut candidates = Vec::new();
            if let Some(changes) = prove(
                self.g,
                &joins,
                root,
                |id| {
                    candidates.push(id);
                    visible(id)
                },
                |pred, input| {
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
                },
            ) {
                typed.extend(candidates);
                edges.extend(changes);
            }
        }
        (edges, typed)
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

    #[test]
    fn bare_return_requires_an_exclusive_zero_edge() {
        // cbnz x0,other; ret; other: mov w0,1; ret
        let g = graph(&[0xb5000040, RET, ONE, RET]);
        assert!(zero_return(&g, 1));
        assert!(!zero_return(&g, 3));
        // Both arms reach the same RET, even though X0 is unmodified.
        let g = graph(&[0xb4000040, 0xd503201f, RET]);
        assert!(!zero_return(&g, 2));
        for guard in [0xb4000061, 0x36000060, 0xb4000020] {
            let g = graph(&[guard, ONE, RET, RET]);
            assert!(g.steps.iter().enumerate().all(|(i, _)| !zero_return(&g, i)));
        }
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
            &return_phis(g, 1),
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
    fn copied_phi_is_retyped_only_along_private_unmodified_returns() {
        // cbz x1,zero; mov w20,1; b done; zero: mov w20,0
        let words = [
            0xb4000061, 0x52800034, 0x14000002, 0x52800014, 0x2a1403e0, 0xd503201f, RET,
        ];
        let detect = |words: &[u32]| {
            let g = graph(words);
            let b = g.blocks.last().unwrap();
            let (_, r, id) = copied_return(&g, b)?;
            assert!(return_phis(&g, 1 << r).contains_key(&id));
            Some(r)
        };
        assert_eq!(detect(&words), Some(20));
        let mut changed = words;
        changed[4] = 0xaa1403e0; // full X move
        assert_eq!(detect(&changed), Some(20));
        changed[4] = 0x2a1403f5; // W21 <- W20
        changed[5] = 0xaa1503e0; // X0 <- X21
        assert_eq!(detect(&changed), Some(20));
        for op in [0x2a1407e0, 0x2a3403e0, 0x11000680, 0x2a1f03e0] {
            changed = words;
            changed[4] = op;
            assert!(detect(&changed).is_none());
        }
        // The same phi (or its destination) is also stored as an integer.
        for store in [0xb9000054, 0xb9000040] {
            changed = words;
            changed[5] = store;
            assert!(detect(&changed).is_none());
        }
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
            &return_phis(&g, 1),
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
        assert!(return_phis(&cyclic, 1).contains_key(&root));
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

    #[test]
    fn signed_return_edges_require_an_exclusive_unmodified_result() {
        let check = |copy, other, allow| {
            let g = graph(&[
                0xb4000061, 0x12800014, 0x14000002, 0x52800014, copy, other, RET,
            ]);
            let b = g.blocks.last().unwrap();
            let phi = b.phis.iter().find(|p| p.reg == 20).unwrap();
            gpr_return(&g, b, allow) == Some(phi.id)
        };
        assert!(check(0x2a1403e0, 0xd503201f, true));
        assert!(!check(0x2a1403e0, 0xd503201f, false)); // pointer return
        assert!(!check(0x2a1403e0, 0xb9000054, true)); // another user
        assert!(!check(0x2a1403e0, 0xb9000040, true)); // output escapes
        assert!(!check(0x11000680, 0xd503201f, true)); // add one
    }
}
