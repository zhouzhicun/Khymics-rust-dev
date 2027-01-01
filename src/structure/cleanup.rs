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

pub(crate) fn part(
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

// Keep the entry diamond and the completion call outside a protected
// region. A suspension returns from the try. The normal completion
// becomes the unique fallthrough; its call must never catch itself.
pub(crate) fn completion(
    g: &Graph,
    codes: &[Code],
    values: &Labels,
    overrides: &EdgeValues,
    plan: &LookupPlan,
    completion: std::ops::RangeInclusive<usize>,
    kept: &Code,
) -> Option<(String, String)> {
    // A verified class guard and its callback can form a private
    // three-block completion. Replace that diamond with its sole entry
    // and preserve only the protected prefix in this view.
    let (done, tail) = completion.into_inner();
    if tail != done && (tail != done + 2 || !codes.get(done)?.class_guard) {
        return None;
    }
    let removed = |i: usize| i > done && i <= tail;
    let [join] = g.blocks.get(tail)?.edges.as_slice() else {
        return None;
    };
    let ep = *g.index.get(join)?;
    // Preserve an explicit shared restore after every exit. Here the
    // completion block sets a flag and joins the suspension paths.
    let shared = !codes[ep].body.is_empty();
    let sink_index = if shared { ep } else { done };
    let [head, init, entry, ..] = g.blocks.as_slice() else {
        return None;
    };
    let exit = g.blocks.get(ep)?;
    let skip = |i: usize| plan.skip.get(i).copied().unwrap_or(false);
    if codes[1].metadata_guard
        || codes[1].class_guard
        || done <= 2
        || head.edges != [entry.start, init.start]
        || init.edges != [entry.start]
        || !head.preds.is_empty()
        || init.preds != [0]
        || entry.preds != [0, 1]
        || exit.phis.iter().any(|p| p.reg != crate::graph::MEM)
        || codes[ep].exit.as_deref() != Some("return;")
        || ep <= tail
        || (done..=tail).any(skip)
        || codes[ep].class_guard
        || codes[ep].metadata_guard
        || codes[ep].condition.is_some()
        || codes[ep].switch.is_some()
        || g.blocks[done]
            .phis
            .iter()
            .any(|p| p.reg != crate::graph::MEM)
        || [0, 1, 2, done, ep].into_iter().any(skip)
        || plan.fallthrough.iter().any(|&v| v)
        || plan.redirect.iter().any(|(&a, &b)| {
            [a, b]
                .into_iter()
                .any(|i| i <= 2 || (done..=tail).contains(&i) || i == ep)
        })
    {
        return None;
    }
    for (i, b) in g.blocks.iter().enumerate() {
        if !codes[i].external.is_empty()
            || i >= 2
                && b.edges
                    .iter()
                    .any(|pc| g.index.get(pc).is_none_or(|&j| j <= 2))
            || i != ep
                && b.edges.is_empty()
                && !codes[i]
                    .exit
                    .as_deref()
                    .is_some_and(|x| x.starts_with("throw "))
            || i != 0
                && (codes[i].metadata_guard || codes[i].class_guard)
                && (i + 1 == sink_index || i + 2 == sink_index)
        {
            return None;
        }
    }
    let mut front = g.blocks[..3].to_vec();
    front[2].edges.clear();
    front[2].switch = None;
    let mut pre = codes[..3].to_vec();
    pre[2] = Code::default();
    let prefix = part(g, front, &pre, values, overrides, plan)?;
    let mut blocks = Vec::new();
    let mut inner = Vec::new();
    // Keep the last ordinary predecessor next to the new fallthrough.
    // Move the chain of blocks connected by fallthrough. Its preceding
    // block has no fallthrough to it. External branches use block IDs.
    let mut cut = sink_index;
    if g.blocks[sink_index - 1]
        .edges
        .contains(&g.blocks[sink_index].start)
    {
        let mut i = sink_index - 1;
        while i > 2 && g.blocks[i - 1].edges.contains(&g.blocks[i].start) {
            i -= 1;
        }
        if i > 2
            && !g.blocks[i - 1].edges.contains(&g.blocks[i].start)
            && !skip(i)
            && !skip(i - 1)
            && !skip(sink_index - 1)
            && plan
                .redirect
                .iter()
                .all(|(&h, &j)| (i..sink_index).contains(&h) == (i..sink_index).contains(&j))
            && (i.saturating_sub(2)..i).all(|j| !codes[j].metadata_guard && !codes[j].class_guard)
        {
            cut = i;
        }
    }
    // Split only at a real two-way branch to the first suspension.
    // If the restore immediately follows the callback we may park it
    // behind the cold blocks. Otherwise keep a range-checked switch
    // next to its default path. Preserve guard pairs and phi copies.
    let adjacent = ep == tail + 1;
    let cold = tail + 1 + usize::from(adjacent);
    let mut park = !shared
        && adjacent
        && cut == sink_index
        && g.blocks.get(cold).is_some_and(|next| {
            g.blocks[sink_index - 1].edges == [next.start, g.blocks[sink_index].start]
                && !skip(cold)
        });
    if !shared && !park && tail > done && cold < g.blocks.len() && !skip(cold) {
        let split = |&j: &usize| {
            codes[j].condition.is_some()
                && g.blocks[j].edges == [g.blocks[cold].start, g.blocks[j + 1].start]
                && !skip(j)
                && !skip(j + 1)
                && (j - 1..=j).all(|k| !codes[k].metadata_guard && !codes[k].class_guard)
                && plan.redirect.iter().all(|(&h, &t)| {
                    (j + 1..sink_index).contains(&h) == (j + 1..sink_index).contains(&t)
                })
        };
        let pivot = if adjacent {
            (3..sink_index).rfind(split)
        } else if cut < sink_index
            && entry.edges.first() == Some(&g.blocks[cut].start)
            && g.blocks[3].switch.is_some()
        {
            (cut..sink_index).find(split)
        } else {
            None
        };
        if let Some(j) = pivot {
            cut = j + 1;
            park = adjacent;
        }
    }
    for i in completion_order(cut, sink_index, tail, ep, park, g.blocks.len()) {
        let b = &g.blocks[i];
        if skip(i) || removed(i) {
            continue;
        }
        let mut b = b.clone();
        if i == 2 {
            b.preds.clear();
            b.phis.clear();
        }
        if i == done && tail != done {
            b.edges = vec![exit.start];
        }
        if i == ep {
            b.preds.retain(|&p| p != tail);
            b.phis.clear();
        }
        blocks.push(b);
        inner.push(if i == done {
            kept.clone()
        } else {
            codes[i].clone()
        });
    }
    let mut sink = g.blocks[sink_index].clone();
    let label = format!("L_{:X}:", sink.start);
    if shared && tail != done {
        sink.phis.clear();
        for p in &mut sink.preds {
            if *p == tail {
                *p = done;
            }
        }
    }
    sink.edges.clear();
    sink.switch = None;
    blocks.push(sink);
    inner.push(if shared {
        Code::default()
    } else {
        kept.clone()
    });
    // A metadata guard skips the next block by its position. A
    // projected or relocated region must preserve that adjacency.
    for (i, code) in inner.iter().enumerate() {
        if code.metadata_guard
            && (blocks[i].edges.first() != Some(&blocks.get(i + 2)?.start)
                || blocks[i].edges.get(1) != Some(&blocks.get(i + 1)?.start))
        {
            return None;
        }
    }
    let mut body = part(g, blocks, &inner, values, overrides, plan)?;
    if body.trim_end().ends_with(&label) {
        body.truncate(body.trim_end().len());
        body.push_str(" ;");
    }
    Some((prefix, body))
}

#[test]
fn protected_fallthrough_crosses_only_inline_blocks_in_this_region() {
    let r = super::Region {
        end: 4,
        then: Some(8),
        enclosing: None,
        depth: 1,
    };
    let mut inline = [false, true, true, false, false];
    assert_eq!(r.next_visible(0, &inline), Some(3));
    inline[2] = false;
    assert_eq!(r.next_visible(0, &inline), Some(2));
    inline[2] = true;
    inline[3] = true;
    assert_eq!(r.next_visible(0, &inline), Some(8));
    assert_eq!(
        super::Region { then: None, ..r }.next_visible(0, &inline),
        None
    );
}

#[test]
fn projected_guard_skips_private_throws_but_keeps_the_phi_copy() {
    use crate::graph::Phi;
    let blocks: Vec<_> = [
        (vec![2, 1], vec![]),
        (vec![3, 4], vec![0]),
        (vec![], vec![0]),
        (vec![], vec![1]),
        (vec![], vec![1]),
    ]
    .into_iter()
    .enumerate()
    .map(|(i, (edges, preds))| Block {
        start: i as u64,
        edges,
        preds,
        ops: 0..0,
        switch: None,
        phis: if i == 4 {
            vec![Phi {
                reg: 1,
                id: 0,
                args: vec![(Some(1), 1)],
            }]
        } else {
            vec![]
        },
    })
    .collect();
    let mut codes = vec![Code::default(); 5];
    codes[0].condition = Some("first".into());
    codes[1].condition = Some("second".into());
    codes[2].exit = Some(super::NULL_THROW.into());
    codes[3].exit = Some(super::NULL_THROW.into());
    codes[4].body.push("Finish(dst);".into());
    let v = vec!["dst".to_string(), "src".to_string()];
    let out = render_region(
        &View {
            blocks: &blocks,
            index: &(0..5).map(|i| (i, i as usize)).collect(),
            edge_values: &Default::default(),
        },
        &codes,
        &v,
        true,
    )
    .finish();
    assert!(!out.contains("goto"), "{out}");
    assert_eq!(out.matches(super::NULL_THROW).count(), 2, "{out}");
    assert!(out.contains("dst = src;\n    Finish(dst);"), "{out}");
}

// When parking the restore behind a cold branch, advance past the entire
// callback region. Its last block may differ from the new sink.
fn completion_order(
    cut: usize,
    sink: usize,
    tail: usize,
    ep: usize,
    park: bool,
    len: usize,
) -> impl Iterator<Item = usize> {
    let after = sink.max(tail) + 1 + usize::from(park);
    (2..cut)
        .chain(after..len)
        .chain(park.then_some(ep))
        .chain(cut..sink)
}

#[cfg(test)]
mod tests {
    use super::completion_order;

    #[test]
    fn parked_restore_occurs_once_after_a_guarded_callback() {
        // Three completion blocks at 4..=6, restore at 7, cold exit at 8.
        let order = completion_order(4, 4, 6, 7, true, 9).collect::<Vec<_>>();
        assert_eq!(order, [2, 3, 8, 7]);
    }
}
