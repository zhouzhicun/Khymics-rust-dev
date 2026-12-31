//! Facts that depend on the projected SSA graph, never on the layout.
//! Destinations use local block indices. Assignment text still resolves
//! overrides by predecessor PC and destination SSA id, before scheduling.
use super::*;
use std::num::NonZeroUsize;

const LINEAR_LIMIT: usize = 8;

#[derive(Default)]
struct Row {
    // Local target plus one, so a back edge to the entry remains valid.
    first: Option<NonZeroUsize>,
    copies_end: usize,
}

pub(super) struct Plan {
    rows: Vec<Row>,
    // Only real assignments use space. Keep all text unindented in one
    // buffer, rather than allocating strings for each incoming edge.
    copies: Vec<(usize, std::ops::Range<usize>)>,
    text: String,
}

impl Plan {
    pub(super) fn new(g: &View<'_>, values: &Labels) -> Self {
        let mut rows = Vec::with_capacity(g.blocks.len() + 1);
        let mut assignments = Vec::new();
        let mut text = String::new();
        let mut emitter = Copies::new(g, values);
        // Row i+1 stores the end of block i's incoming assignments.
        rows.push(Row::default());
        for (to, block) in g.blocks.iter().enumerate() {
            let first = block
                .edges
                .first()
                .and_then(|pc| g.index.get(pc))
                .and_then(|&i| NonZeroUsize::new(i + 1));
            if block.phis.iter().any(|p| p.reg != crate::graph::MEM) {
                let first_row = assignments.len();
                for (slot, &from) in block.preds.iter().enumerate() {
                    let start = text.len();
                    emitter.write(&mut text, 0, from, to, Some(slot));
                    if text.len() > start {
                        assignments.push((from, start..text.len()));
                    }
                }
                // Predecessors normally arrive sorted. Keep lookups
                // logarithmic even for very wide, reordered joins.
                let row = &mut assignments[first_row..];
                if row.len() > LINEAR_LIMIT {
                    row.sort_unstable_by_key(|a| a.0);
                }
            }
            rows.push(Row {
                first,
                copies_end: assignments.len(),
            });
        }
        Self {
            rows,
            copies: assignments,
            text,
        }
    }
}

impl Writer<'_> {
    // Resolve the same incoming tuple as copies(), including overrides
    // after projection. Requested only for a bounded post-layout match.
    pub(super) fn assignment(&self, from: usize, to: usize) -> String {
        let mut text = String::new();
        Copies::new(self.graph, self.values).write(&mut text, 0, from, to, None);
        text
    }

    pub(super) fn first_target(&self, from: usize) -> Option<usize> {
        if let Some(plan) = self.edges {
            plan.rows[from + 1].first.map(|t| t.get() - 1)
        } else {
            self.graph
                .index
                .get(self.graph.blocks[from].edges.first()?)
                .copied()
        }
    }

    #[inline]
    pub(super) fn copies(&mut self, depth: usize, from: usize, to: usize) {
        let Some(plan) = self.edges else {
            return Copies::new(self.graph, self.values).write(
                &mut self.out,
                depth,
                from,
                to,
                None,
            );
        };
        let range = plan.rows[to].copies_end..plan.rows[to + 1].copies_end;
        let row = &plan.copies[range];
        let item = if row.len() > LINEAR_LIMIT {
            row.binary_search_by_key(&from, |a| a.0)
                .ok()
                .map(|i| &row[i])
        } else {
            row.iter().find(|(p, _)| *p == from)
        };
        if let Some((_, text)) = item {
            indent(&mut self.out, depth);
            self.out.push_str(&plan.text[text.clone()]);
        }
    }
}

// Reuse the right side buffer across tuple assignments in a single
// plan. Single transfers do not allocate a temporary string.
struct Copies<'a> {
    graph: &'a View<'a>,
    values: &'a Labels,
    rhs: String,
}
impl<'a> Copies<'a> {
    fn new(graph: &'a View<'a>, values: &'a Labels) -> Self {
        Self {
            graph,
            values,
            rhs: String::new(),
        }
    }
    fn write(
        &mut self,
        dst: &mut String,
        depth: usize,
        from: usize,
        index: usize,
        slot: Option<usize>,
    ) {
        let g = self.graph;
        let values = self.values;
        if g.blocks[index].phis.is_empty() {
            return;
        }
        // Large unplanned graphs still have ordered predecessor vectors.
        // A failed hint leaves the per-phi identity check authoritative.
        let slot = slot.or_else(|| {
            let preds = &g.blocks[index].preds;
            if preds.len() > LINEAR_LIMIT {
                preds.binary_search(&from).ok()
            } else {
                None
            }
        });
        // Write the common one-copy edge in place. Keep simultaneous
        // assignments paired in phi order, including per-edge overrides.
        let mut pairs = g.blocks[index].phis.iter().filter_map(|phi| {
            if phi.reg == crate::graph::MEM {
                return None;
            }
            let left = &values[phi.id as usize];
            if left.is_empty() {
                return None;
            }
            // SSA builds each phi in predecessor order, with a possible
            // synthetic entry before the first real predecessor. Validate
            // that hint against the edge, including in projected views.
            let (_, arg) = slot
                .and_then(|j| {
                    let entry = usize::from(matches!(phi.args.first(), Some((None, _))));
                    phi.args.get(j + entry).filter(|(p, _)| *p == Some(from))
                })
                .or_else(|| phi.args.iter().find(|(p, _)| *p == Some(from)))?;
            let right = g
                .edge_values
                .get(&(g.blocks[from].start, phi.id))
                .unwrap_or_else(|| &values[*arg as usize]);
            (left != right).then_some((left, right))
        });
        let Some((left, right)) = pairs.next() else {
            return;
        };
        indent(dst, depth);
        if let Some((second, value)) = pairs.next() {
            dst.push('(');
            dst.push_str(left);
            dst.push_str(", ");
            dst.push_str(second);
            let rhs = &mut self.rhs;
            rhs.clear();
            rhs.reserve(right.len() + value.len() + 2);
            rhs.push_str(right);
            rhs.push_str(", ");
            rhs.push_str(value);
            for (l, r) in pairs {
                dst.push_str(", ");
                dst.push_str(l);
                rhs.push_str(", ");
                rhs.push_str(r);
            }
            dst.push_str(") = (");
            dst.push_str(rhs);
            dst.push_str(");\n");
        } else {
            dst.push_str(left);
            dst.push_str(" = ");
            dst.push_str(right);
            dst.push_str(";\n");
        }
    }
}
