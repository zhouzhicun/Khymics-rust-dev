//! Isolate a single-entry, single-normal-exit protected subgraph. The two
//! views share the original edge value overrides and SSA labels. Keep the
//! entry and exit copies *inside* the try, including loop-carried values.
use super::{Code, EdgeValues, Labels, View, render_region};
use crate::graph::{Block, Graph};
use crate::infer::lookup::LookupPlan;
use std::collections::HashMap;

pub(crate) struct Cleanup {
    pub from: usize,
    pub to: usize,
    pub inside: Vec<bool>,
}

impl Cleanup {
    pub(crate) fn find(g: &Graph, from: usize, to: usize) -> Option<Self> {
        let entry = from.checked_add(1)?;
        if to <= entry
            || g.blocks.get(from)?.edges != [g.blocks.get(entry)?.start]
            || g.blocks.get(to)?.preds.is_empty()
        {
            return None;
        }
        let mut inside = vec![false; g.blocks.len()];
        let mut pending = vec![entry];
        while let Some(i) = pending.pop() {
            if i == to || inside[i] {
                continue;
            }
            if i < entry {
                return None;
            }
            inside[i] = true;
            for target in &g.blocks[i].edges {
                pending.push(*g.index.get(target)?);
            }
        }
        for (i, b) in g.blocks.iter().enumerate() {
            if (inside[i] || i == to)
                && b.preds
                    .iter()
                    .any(|&p| !(inside[p] || i == entry && p == from))
            {
                return None;
            }
        }
        Some(Self { from, to, inside })
    }

    /// The cleanup statement was proven equivalent to the exceptional
    /// action. Never move statements that evaluate arguments or the return.
    pub(crate) fn fold(
        &self,
        g: &Graph,
        codes: &[Code],
        values: &Labels,
        overrides: &EdgeValues,
        plan: &LookupPlan,
        dispose: &str,
    ) -> Option<String> {
        let (from, to) = (self.from, self.to);
        let skip = |i| plan.skip.get(i).copied().unwrap_or(false);
        if [from, from + 1, to].into_iter().any(skip)
            || !(from + 1..to).all(|i| self.inside[i] || skip(i))
            || plan
                .redirect
                .iter()
                .any(|(&h, &j)| h == from || h == to || self.inside[h] != self.inside[j])
        {
            return None;
        }
        let start = &codes[from];
        let exit = &codes[to];
        if start.metadata_guard
            || start.class_guard
            || start.exit.is_some()
            || start.condition.is_some()
            || exit.body.first()?.as_str() != dispose
            || start.switch.is_some()
            || g.blocks[from].switch.is_some()
        {
            return None;
        }
        // Keep implicit fallthrough, guard pairs and switch layouts within
        // a single view. Explicit outgoing edges must have an internal label.
        for (i, b) in g.blocks.iter().enumerate() {
            if skip(i) {
                continue;
            }
            if self.inside[i] {
                if !codes[i].external.is_empty()
                    || b.switch.is_some()
                    || b.edges.is_empty()
                        && !codes[i]
                            .exit
                            .as_deref()
                            .is_some_and(|s| s.starts_with("throw "))
                {
                    return None;
                }
                if b.edges.len() > 1
                    && (b.edges.len() != 2
                        || b.edges.last() != Some(&g.blocks.get(i + 1)?.start)
                        || !self.inside[i + 1] && i + 1 != to)
                {
                    return None;
                }
            }
            if (codes[i].metadata_guard || codes[i].class_guard)
                && (self.inside[i] != *self.inside.get(i + 1)?
                    || self.inside[i] != *self.inside.get(i + 2)?)
            {
                return None;
            }
        }
        let order =
            |inner| (0..g.blocks.len()).filter(move |&i| self.inside[i] == inner && !skip(i));
        // A dummy preheader preserves the incoming phi edge. An empty
        // continuation at the very end hosts release-block phi copies.
        let mut blocks = vec![g.blocks[from].clone()];
        blocks[0].preds.clear();
        blocks[0].phis.clear();
        let mut inner = vec![Code::default()];
        for i in order(true) {
            blocks.push(g.blocks[i].clone());
            inner.push(codes[i].clone());
        }
        let mut last = g.blocks[to].clone();
        last.edges.clear();
        last.switch = None;
        blocks.push(last);
        inner.push(Code::default());
        let body = part(g, blocks, &inner, values, overrides, plan)?;
        // Code labels and branches are rendered in the inner graph. A
        // label at the closing brace needs a legal empty C# statement.
        let end_label = format!("L_{:X}:", g.blocks[to].start);
        let mut result = Vec::new();
        let mut outer = Vec::new();
        for i in order(false) {
            let mut b = g.blocks[i].clone();
            let mut c = codes[i].clone();
            if i == from {
                b.edges[0] = g.blocks[to].start;
                c.body.extend(["try".into(), "{".into()]);
                c.body.extend(body.lines().map(str::to_owned));
                if body.trim_end().ends_with(&end_label) {
                    c.body.push("    ;".into());
                }
                c.body.extend([
                    "}".into(),
                    "finally".into(),
                    "{".into(),
                    format!("    {dispose}"),
                    "}".into(),
                ]);
            } else if i == to {
                b.preds = vec![from];
                b.phis.clear();
                c.body.remove(0);
            }
            result.push(b);
            outer.push(c);
        }
        part(g, result, &outer, values, overrides, plan)
    }
}

fn part(
    g: &Graph,
    mut blocks: Vec<Block>,
    codes: &[Code],
    values: &Labels,
    edge_values: &EdgeValues,
    plan: &LookupPlan,
) -> Option<String> {
    let index = blocks
        .iter()
        .enumerate()
        .map(|(i, b)| (b.start, i))
        .collect::<HashMap<_, _>>();
    let remap = |i: usize| index.get(&g.blocks[i].start).copied();
    for (&head, &join) in &plan.redirect {
        if let Some(h) = remap(head) {
            let j = remap(join)?;
            blocks[h].edges = vec![g.blocks[join].start];
            blocks[j].preds = vec![head];
            blocks[j].phis.clear();
        }
    }
    for b in &mut blocks {
        for p in &mut b.preds {
            *p = remap(*p)?;
        }
        for phi in &mut b.phis {
            for (p, _) in &mut phi.args {
                if let Some(i) = p {
                    *i = remap(*i)?;
                }
            }
        }
    }
    Some(
        render_region(
            &View {
                blocks: &blocks,
                index: &index,
                edge_values,
            },
            codes,
            values,
            true,
        )
        .finish(),
    )
}
