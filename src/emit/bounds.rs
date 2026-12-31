//! Eliminate only impossible range traps on fresh, fixed-size vectors.
//! The instruction graph, exception tables and surviving edge copies are
//! unchanged. An array that escapes before the length load loses its bound.
use super::*;
use crate::infer::lookup::LookupPlan;
use std::collections::{HashMap, HashSet};

struct Length {
    count: u32,
    block: usize,
    array: Id,
    removed: u32,
}

// Recognize the actual unsigned ARM64 comparison, including the shifted
// all-ones mask used for power-of-two thresholds. A shared flags value
// might have another reader, even in a subsequent block.
fn impossible(g: &Graph, ops: &[Step], sizes: &HashMap<Id, Length>) -> Option<Id> {
    let (branch, prior) = ops.split_last()?;
    let w = branch.ins.word;
    if w & 0x7f00_0000 == 0x3400_0000 {
        let id = branch.read((w & 31) as Reg)?;
        return (sizes.get(&id)?.count != 0).then_some(id);
    }
    let flags = branch.read(FLAGS)?;
    let cmp = prior
        .iter()
        .rev()
        .take(8)
        .find(|op| op.written(FLAGS) == Some(flags))?;
    if g.uses[flags as usize] != 1 {
        return None;
    }
    let op = cmp.ins.word;
    let len = cmp.read(((op >> 5) & 31) as Reg)?;
    let n = sizes.get(&len)?.count;
    let safe = match (op & 0xffc0_001f, w & 0xff00_001f) {
        (0x7100_001f, 0x5400_0009) => n > ((op >> 10) & 4095),
        (0x7100_001f, 0x5400_0000) => n != ((op >> 10) & 4095),
        // X form after a W load, with a mask extending through bit 31.
        (0xf240_001f, 0x5400_0000) => {
            let r = (op >> 16) & 63;
            let s = (op >> 10) & 63;
            r >= 33 && r == s + 33 && n >= (1u32 << (64 - r))
        }
        (0x7200_001f, 0x5400_0000) => {
            let r = (op >> 16) & 31;
            let s = (op >> 10) & 63;
            r == s + 1 && n >= (1u32 << (32 - r))
        }
        _ => false,
    };
    safe.then_some(len)
}

// Only X-register aliases, constant displacements and unindexed element
// stores preserve freshness. Track the old and new base separately for
// writeback. A derived pointer escaping publishes the whole allocation.
fn observe(s: &Step, r: Reg, offset: i64, barrier: &impl Fn(u64) -> bool) -> Option<Use> {
    let w = s.ins.word;
    let alias = |reg: Reg, delta| Some(Use::Alias(s.written(reg)?, offset.checked_add(delta)?));
    if w & 0xffe0_ffe0 == 0xaa00_03e0 {
        return alias((w & 31) as Reg, 0);
    }
    if w & 0xffc0_0000 == 0x9100_0000 && w & 31 != 31 {
        return alias((w & 31) as Reg, i64::from((w >> 10) & 4095));
    }
    if w & 0x7e00_0000 == 0x3400_0000
        || matches!(s.ins.flow,Flow::Call(pc) if r==0 && offset>=32 && barrier(pc))
    {
        return Some(Use::Private);
    }
    let m = s.ins.memory.as_ref()?;
    if m.index.is_some() || reg(&m.base) != Some(r) || m.post_index {
        return None;
    }
    let addr = offset.checked_add(m.offset)?;
    if addr == 24 && (w & 0xffc0_0000 == 0xb940_0000 || w & 0xffe0_0c00 == 0xb840_0000) {
        return Some(Use::Length(s.written((w & 31) as Reg)?));
    }
    if s.ins.op != Op::Store
        || addr < 32
        || s.ins
            .operands
            .iter()
            .take_while(|v| !v.starts_with('['))
            .any(|v| reg(v) == Some(r))
    {
        return None;
    }
    if m.writeback {
        alias(r, m.offset)
    } else {
        Some(Use::Private)
    }
}
enum Use {
    Length(Id),
    Alias(Id, i64),
    Private,
}

#[derive(Default)]
struct Edits {
    sizes: HashMap<Id, Length>,
    remove: Vec<(usize, usize)>,
}
fn find(
    g: &Graph,
    codes: &[Code],
    allocations: &HashMap<Id, u32>,
    barrier: impl Fn(u64) -> bool,
) -> Edits {
    let mut sizes = HashMap::new();
    let mut live = HashMap::new();
    let mut aliases = HashMap::new();
    let mut remove = Vec::new();
    // Carry only small sets through forward joins. Each incoming edge
    // must witness every surviving allocation. Missing predecessors
    // (including back edges) discard the entire state at that join.
    let mut joins = HashMap::<usize, (usize, Vec<Id>)>::new();
    for (i, b) in g.blocks.iter().enumerate() {
        if !matches!(b.preds.as_slice(),[p] if *p+1==i) {
            live.clear();
            if let Some((seen, ids)) = joins.remove(&i)
                && seen == b.preds.len()
            {
                for id in ids {
                    live.insert(id, allocations[&id]);
                }
            }
        }
        if !live.is_empty() {
            for phi in &b.phis {
                if phi.reg >= crate::graph::SP {
                    continue;
                }
                // An untracked alias created by a phi can publish a pointer.
                for &(_, id) in &phi.args {
                    let (root, _) = aliases.get(&id).copied().unwrap_or((id, 0));
                    live.remove(&root);
                }
            }
        }
        let ops = &g.steps[b.ops.clone()];
        for s in ops {
            if s.ins.op == Op::Opaque {
                live.clear();
            }
            if !live.is_empty() {
                for &(r, id) in &s.inputs {
                    if r >= crate::graph::SP {
                        continue;
                    }
                    let (root, offset) = aliases.get(&id).copied().unwrap_or((id, 0));
                    let Some(&count) = live.get(&root) else {
                        continue;
                    };
                    match observe(s, r, offset, &barrier) {
                        Some(Use::Alias(dst, delta)) => {
                            aliases.insert(dst, (root, delta));
                        }
                        Some(Use::Length(dst)) => {
                            sizes.insert(
                                dst,
                                Length {
                                    count,
                                    block: i,
                                    array: root,
                                    removed: 0,
                                },
                            );
                        }
                        Some(Use::Private) => (),
                        None => {
                            live.remove(&root);
                        }
                    }
                }
            }
            if matches!(s.ins.flow, Flow::Call(_))
                && let Some(id) = s.written(0)
                && let Some(&n) = allocations.get(&id)
            {
                live.insert(id, n);
            }
        }
        if (1..=16).contains(&live.len()) && b.switch.is_none() {
            for &addr in &b.edges {
                let Some(&j) = g.index.get(&addr) else {
                    continue;
                };
                if j <= i
                    || g.blocks[j].edges.is_empty()
                    || g.blocks[j].preds.len() > 8
                    || (j == i + 1 && g.blocks[j].preds.len() == 1)
                    || b.edges.len() == 2 && b.edges[0] == b.edges[1]
                {
                    continue;
                }
                let (seen, ids) = joins.entry(j).or_default();
                if *seen == 0 {
                    ids.extend(live.keys().copied());
                } else {
                    ids.retain(|id| live.contains_key(id));
                }
                *seen += 1;
            }
        }
        let [taken, fall] = b.edges.as_slice() else {
            continue;
        };
        if taken == fall
            || b.switch.is_some()
            || codes[i]
                .condition
                .as_ref()
                .is_none_or(|c| c.contains("Native."))
            || codes[i].metadata_guard
            || codes[i].class_guard
        {
            continue;
        }
        let Some(&j) = g.index.get(taken) else {
            continue;
        };
        let target = &g.blocks[j];
        if j == 0
            || !target.edges.is_empty()
            || !codes[j].body.is_empty()
            || codes[j].exit.as_deref() != Some(crate::structure::RANGE_THROW)
            || target.phis.iter().any(|p| p.reg != MEM)
        {
            continue;
        }
        if let Some(id) = impossible(g, ops, &sizes) {
            sizes.get_mut(&id).unwrap().removed += 1;
            remove.push((i, j));
        }
    }
    Edits { sizes, remove }
}

impl Edits {
    fn apply(
        self,
        g: &Graph,
        codes: &mut [Code],
        values: &dyn std::ops::Index<usize, Output = String>,
        decls: &str,
        plan: &mut LookupPlan,
    ) -> Option<String> {
        let Self { sizes, remove } = self;
        if remove.is_empty() {
            return None;
        }
        plan.fallthrough.resize(g.blocks.len(), false);
        plan.skip.resize(g.blocks.len(), false);
        let mut terminals = HashSet::new();
        for (i, j) in remove {
            codes[i].condition = None;
            plan.fallthrough[i] = true;
            terminals.insert(j);
        }
        for j in terminals {
            plan.skip[j] = g.blocks[j]
                .preds
                .iter()
                .all(|&p| plan.fallthrough[p] && g.blocks[p].edges[0] == g.blocks[j].start);
        }
        // Discard only an exact length snapshot with no other uses. Do this
        // after the last consumer to handle several bounds on one SSA value.
        let mut unused = HashSet::new();
        for (id, v) in sizes {
            if v.removed == 0 || g.uses[id as usize] != v.removed {
                continue;
            }
            let name = &values[id as usize];
            let rhs = &values[v.array as usize];
            if name.is_empty() || rhs.is_empty() {
                continue;
            }
            let expected = format!("{name} = {rhs}.Length;");
            let lines = &mut codes[v.block].body;
            if let Some(at) = lines.iter().position(|l| *l == expected) {
                lines.remove(at);
                // Spend only the removed assignment, never its indentation
                // or declaration. The final layout still has to fit.
                let credit = &mut codes[v.block].folded_bytes;
                *credit = credit.saturating_add(u16::try_from(expected.len()).unwrap_or(0));
                unused.insert(name.as_str());
            }
        }
        (!unused.is_empty()).then(|| {
            decls
                .split_inclusive('\n')
                .filter(|s| {
                    !s.strip_prefix("    dynamic ")
                        .and_then(|s| s.strip_suffix(";\n"))
                        .is_some_and(|n| unused.contains(n))
                })
                .collect()
        })
    }
}

impl Writer<'_> {
    pub(super) fn bounded_body(
        &mut self,
        mut codes: Vec<Code>,
        edges: &crate::structure::EdgeValues,
    ) -> String {
        let mut prior = None;
        let mut decls = None;
        if !self.fixed_arrays.is_empty() && self.lookup.redirect.is_empty() {
            let changes = find(self.g, &codes, &self.fixed_arrays, |pc| {
                self.model.helpers.get(&pc).is_some_and(|h| {
                    h.name == "il2cpp_codegen_write_barrier_dirty" && h.args == 1 && !h.returns
                })
            });
            if !changes.remove.is_empty() {
                prior = Some(crate::structure::original(
                    self.g,
                    &codes,
                    &self.values,
                    edges,
                ));
                decls = changes.apply(
                    self.g,
                    &mut codes,
                    &self.values,
                    &self.decls,
                    &mut self.lookup,
                );
            }
        }
        let next = crate::structure::prepare(self.g, codes, &self.values, &self.lookup, edges);
        if let Some(old) = prior {
            let saved = self.decls.len() - decls.as_ref().map_or(self.decls.len(), String::len);
            if !crate::structure::compact_body(&old.text, &next.text, saved) {
                return old.finish();
            }
        }
        if let Some(d) = decls {
            self.decls = d;
        }
        next.finish()
    }
}
#[cfg(test)]
mod tests {
    use super::*;
    const LOAD: u32 = 0xb9401808; // ldr w8,[x0,#24]
    const CMP: u32 = 0x7100091f; // cmp w8,#2
    const LS: u32 = 0x54000049; // b.ls +8
    const TST: u32 = 0x721c6d1f; // tst w8,#0xfffffff0
    const EQ: u32 = 0x54000040;
    fn check(n: u32, middle: &[u32], trap: &str) -> String {
        // Model a successful managed allocation and a native range failure.
        let mut ops = vec![0x94000100u32];
        ops.extend_from_slice(middle);
        ops.extend([0xd65f03c0, 0xd65f03c0]);
        let data = ops
            .into_iter()
            .flat_map(u32::to_le_bytes)
            .collect::<Vec<_>>();
        let g = Graph::build(0x1000, &data, |_| 3, 0).unwrap();
        let array = g.steps[0].written(0).unwrap();
        let mut names = vec![String::new(); g.uses.len()];
        names[array as usize] = "a".into();
        let mut codes = vec![Code::default(); g.blocks.len()];
        let mut decls = String::new();
        codes[0].body.push(format!("a = new int[{n}];"));
        for (i, b) in g.blocks.iter().enumerate() {
            for op in &g.steps[b.ops.clone()] {
                if op.ins.op == Op::Load
                    && let Some(id) = op.written(8)
                {
                    let v = ident_of(8, id);
                    decls.push_str(&format!("    dynamic {v};\n"));
                    codes[i].body.push(format!("{v} = a.Length;"));
                    names[id as usize] = v;
                }
            }
            if b.edges.len() == 2 {
                codes[i].condition = Some("bad".into());
            } else {
                codes[i].exit = Some("return;".into());
            }
        }
        codes.last_mut().unwrap().exit = Some(trap.into());
        let mut plan = crate::infer::lookup::LookupPlan::default();
        let changes = find(&g, &codes, &HashMap::from([(array, n)]), |_| false);
        let decls = changes
            .apply(&g, &mut codes, &names, &decls, &mut plan)
            .unwrap_or(decls);
        decls + &projected(&g, codes, &names, &plan, &Default::default())
    }
    const RANGE: &str = "throw new System.IndexOutOfRangeException();";
    #[test]
    fn fixed_array_guards_require_an_unsigned_impossible_edge_and_fresh_array() {
        for (n, ops) in [
            (3, &[LOAD, CMP, LS][..]),
            (16, &[LOAD, TST, EQ]),
            (5, &[LOAD, 0xf9000020, CMP, LS]), // escape after the SSA snapshot
            (10, &[LOAD, CMP, EQ]),
            (2, &[LOAD, 0xf27f791f, EQ]),
            (3, &[LOAD, CMP, 0xb900201f, LS]), // store preserves NZCV
            (3, &[0xaa0003f3, 0xf8020e61, 0xb85f8268, CMP, LS]), // pre-index, LDUR -8
            (3, &[0x91008013, 0xb85f8268, CMP, LS]), // add x19,x0,#32
            (1, &[LOAD, 0x34000048]),
            (4, &[LOAD, CMP, 0x54000089, 0x71000d1f, LS]),
            (5, &[0xaa0003f3, 0xb9401a68, CMP, LS]),
        ] {
            let s = check(n, ops, RANGE);
            assert!(
                !s.contains("bad")
                    && !s.contains("throw")
                    && !s.contains("Length")
                    && !s.contains("dynamic")
                    && s.contains("new int[")
                    && s.contains("return;"),
                "{s}"
            );
        }
        for (n, ops) in [
            (2, &[LOAD, CMP, LS][..]),
            (15, &[LOAD, TST, EQ]),
            (0, &[LOAD, 0x34000048]),
            (2, &[LOAD, CMP, EQ]),
            (6, &[0xaa0003f3, 0x94000100, 0xb9401a68, CMP, LS]), // opaque call receives array
            (
                6,
                &[0xaa0003f3, 0x91008000, 0x94000100, 0xb9401a68, CMP, LS],
            ), // or element
            (6, &[LOAD, CMP, 0x54000069, 0x1a9f17e1]), // fallthrough CSET reads the same NZCV
            (10, &[LOAD, CMP, 0x5400004d]),            // signed LE
            (1, &[LOAD, 0xf27f791f, EQ]),
            (9, &[0x91008013, 0xb85f4268, CMP, LS]), // field at +20
            (3, &[0x91008013, 0xf9000033, LOAD, CMP, LS]), // escaped interior
            (3, &[0xaa0003f3, 0xf8018e61, LOAD, CMP, LS]), // pre-index clobbers length
            (3, &[LOAD, CMP, 0x71000d1f, LS]),       // overwritten flags
            (8, &[0xb9401408, CMP, LS]),
            (4, &[0xb900181f, LOAD, CMP, LS]),
            (6, &[0xf9000020, LOAD, CMP, LS]),
            (6, &[0xaa0003f3, 0xf9000033, LOAD, CMP, LS]),
        ] {
            let s = check(n, ops, RANGE);
            assert!(
                s.contains("bad") && s.contains("Length") && s.contains("throw"),
                "{s}"
            );
        }
        let s = check(
            5,
            &[LOAD, CMP, LS],
            "throw new System.NullReferenceException();",
        );
        assert!(s.contains("bad") && s.contains("Length"), "{s}");
    }
    #[test]
    fn surviving_bound_and_other_consumers_keep_the_length_and_the_trap() {
        let s = check(3, &[LOAD, CMP, 0x54000089, 0x71000d1f, LS], RANGE);
        assert_eq!(s.matches("bad").count(), 1, "{s}");
        assert!(s.contains("Length") && s.contains("throw"), "{s}");
        let s = check(4, &[LOAD, 0x2a0803e9, CMP, LS], RANGE);
        assert!(s.contains("Length") && !s.contains("bad"), "{s}");
    }
}

#[cfg(test)]
#[test]
fn loop_carried_alias_cannot_reuse_the_first_length() {
    // A later iteration can reach the load after the array was published.
    let ops = [
        0x94000100u32,
        0xb9401808,
        0x7100091f,
        0x54000089,
        0xf9000020,
        0x35ffff82,
        0xd65f03c0,
        0xd65f03c0,
    ];
    let bytes = ops
        .into_iter()
        .flat_map(u32::to_le_bytes)
        .collect::<Vec<_>>();
    let g = Graph::build(0x1000, &bytes, |_| 3, 0).unwrap();
    assert!(g.blocks[1].preds.len() > 1);
    let mut codes = vec![Code::default(); g.blocks.len()];
    codes[1].condition = Some("bad".into());
    codes.last_mut().unwrap().exit = Some(crate::structure::RANGE_THROW.into());
    let array = g.steps[0].written(0).unwrap();
    assert!(
        find(&g, &codes, &HashMap::from([(array, 5)]), |_| false)
            .remove
            .is_empty()
    );
}

#[cfg(test)]
#[test]
fn array_join_needs_a_private_allocation_on_every_edge() {
    // Paths merge at the length read. Passing the captured pointer
    // through one conditional store must invalidate it on the join.
    for (op, count) in [(0xd503201f, 1), (0xf9000020, 0), (0xf9000033, 0)] {
        let ops = [
            0x94000100u32,
            0xaa0003f3,
            0x34000042,
            op,
            0xb9401a68,
            0x7100091f,
            0x54000049,
            0xd65f03c0,
            0xd65f03c0,
        ];
        let bytes = ops
            .into_iter()
            .flat_map(u32::to_le_bytes)
            .collect::<Vec<_>>();
        let g = Graph::build(0x1000, &bytes, |_| 3, 0).unwrap();
        let array = g.steps[0].written(0).unwrap();
        let mut codes = vec![Code::default(); g.blocks.len()];
        codes[2].condition = Some("bad".into());
        codes.last_mut().unwrap().exit = Some(crate::structure::RANGE_THROW.into());
        let edits = find(&g, &codes, &HashMap::from([(array, 5)]), |_| false);
        assert_eq!(edits.remove.len(), count, "{op:x}");
    }
}
