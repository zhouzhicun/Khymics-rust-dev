//! Join whole outer sequences across unconditional transfers. Split
//! only after a syntactic exit at method depth; no path can fall into a
//! relocated sequence. Internal scopes, edge assignments and labels move
//! as one unit. An open final sequence must remain last.
use super::*;
use std::num::NonZeroUsize;

pub(super) struct Stop {
    end: usize,
    jump: Option<usize>, // destination of a complete depth-one transfer
}

// Keep slices in their original coordinates until a rendering wins.
// Each deleted top-level transfer occupies exactly one line.
pub(super) struct Layout {
    order: Vec<(usize, usize)>,
    first: Vec<usize>,
    pub(super) removed_bytes: usize,
    pub(super) removed_lines: usize,
}

impl<'a> Writer<'a> {
    pub(super) fn jump(&mut self, depth: usize, target: usize) {
        self.labels[target] += 1;
        let start = self.out.len();
        let pc = self.graph.blocks[target].start;
        indent(&mut self.out, depth);
        let _ = writeln!(self.out, "goto L_{pc:X};");
        if depth == 1 {
            debug_assert_eq!(self.out.len() - start, 5 + jump_width(pc));
            self.stops.push(Stop {
                end: self.out.len(),
                jump: Some(target),
            });
        }
    }

    pub(super) fn exit(&mut self, depth: usize, text: Option<&str>) {
        if depth == 1
            && text.is_some_and(|s| {
                s == "return;" || s.starts_with("return ") || s.starts_with("throw ")
            })
        {
            self.stops.push(Stop {
                end: self.out.len(),
                jump: None,
            });
        }
    }

    pub(super) fn schedule(&mut self) {
        let count = self.stops.len();
        if count < 2 || !self.stops.iter().any(|s| s.jump.is_some()) {
            return;
        }
        let start = |i: usize| if i == 0 { 0 } else { self.stops[i - 1].end };
        // A mark in the middle of a sequence can still be a branch
        // destination. Only marks at its exact start can be joined.
        let mut at = 0;
        let mut first = Vec::with_capacity(count + 1);
        let mut targets = vec![None; self.labels.len()];
        for i in 0..count {
            first.push(at);
            while let Some(&(pos, mark)) = self.marks.get(at) {
                if pos >= self.stops[i].end {
                    break;
                }
                if pos == start(i)
                    && let Mark::Label(target) = mark
                {
                    // Sequence zero is the entry and can never be appended.
                    targets[target] = NonZeroUsize::new(i);
                }
                at += 1;
            }
        }
        first.push(at);
        let mut head = vec![true; count];
        let mut joinable = false;
        for s in &self.stops {
            if let Some(target) = s.jump
                && let Some(to) = targets[target]
            {
                head[to.get()] = false;
                joinable = true;
            }
        }
        if !joinable {
            return;
        }
        let mut used = vec![false; count];
        let mut order = Vec::with_capacity(count);
        let mut removed_bytes = 0;
        let mut removed_lines = 0;
        // Keep the real entry first, then any other chain heads, then
        // isolated cycles. Close a cycle with the original labelled edge.
        for mut i in (0..count).filter(|&i| head[i]).chain(0..count) {
            while !used[i] {
                used[i] = true;
                let s = &self.stops[i];
                if let Some(target) = s.jump
                    && let Some(to) = targets[target]
                    && !used[to.get()]
                {
                    // Every stop with a target is one outer goto line.
                    let cut = s.end - (5 + jump_width(self.graph.blocks[target].start));
                    self.labels[target] -= 1;
                    order.push((i, cut));
                    i = to.get();
                    removed_bytes += s.end - cut;
                    removed_lines += 1;
                } else {
                    order.push((i, s.end));
                    break;
                }
            }
        }
        if removed_lines != 0 {
            self.layout = Some(Layout {
                order,
                first,
                removed_bytes,
                removed_lines,
            });
        }
    }

    // Resolve temporary break costs once the baseline has been chosen.
    pub(super) fn actual_size(&mut self, mut bytes: usize) -> usize {
        if !self.breaks.is_empty() {
            for i in std::mem::take(&mut self.breaks) {
                self.labels[i] -= 1;
            }
            bytes = self.cost().1;
        }
        bytes
    }

    pub(super) fn finish(self, bytes: usize) -> skip::Scheduled {
        self.measured(bytes, false).0.render()
    }

    pub(super) fn measured(self, bytes: usize, count: bool) -> (Candidate<'a>, usize) {
        self.with_limit(bytes, count, None)
            .expect("unbounded layout")
    }

    pub(super) fn with_limit(
        mut self,
        bytes: usize,
        count: bool,
        bounds: Option<(usize, usize, bool)>,
    ) -> Option<(Candidate<'a>, usize)> {
        let limit = bounds.map_or(0, |b| b.0);
        let bytes = self.actual_size(bytes);
        if self.layout.is_none() && self.extra_bytes == 0 && bytes == self.out.len() {
            return Some((Candidate::new(self, bytes, HashMap::new()), 0));
        }
        // Compaction can exactly pay for all the live labels. Check
        // the raw-buffer fast path above, before subtracting its savings.
        let (bytes, expansions) = self.compact_guards(bytes, limit);
        let jumps = if count || bounds.is_some() {
            self.labels.iter().sum::<usize>() - expansions.values().map(|p| p.copies).sum::<usize>()
        } else {
            0
        };
        // Labels, scheduled fallthroughs and guarded throws have
        // reached their final sizes. Avoid copying deferred statements
        // for a layout that can no longer win either comparison.
        if bounds.is_some_and(|(budget, current, ties)| {
            bytes > budget || jumps > current || jumps == current && (!ties || bytes == budget)
        }) {
            return None;
        }
        Some((Candidate::new(self, bytes, expansions), jumps))
    }
}

// Keep a compact control skeleton until the winning candidate is known.
// The guard expansion plan stays immutable during all comparisons.
pub(super) struct Candidate<'a> {
    w: Writer<'a>,
    bytes: usize,
    expansions: HashMap<usize, Terminal>,
    shape: std::cell::OnceCell<Shape>,
}
impl LayoutScore for Candidate<'_> {
    fn len(&self) -> usize {
        self.bytes
    }
    fn shape(&self) -> Shape {
        *self.shape.get_or_init(|| self.measure())
    }
}
impl<'a> Candidate<'a> {
    fn new(w: Writer<'a>, bytes: usize, expansions: HashMap<usize, Terminal>) -> Self {
        Self {
            w,
            bytes,
            expansions,
            shape: Default::default(),
        }
    }
    // Folding a publication at the deepest level removes an entire
    // nested arm. A tighter layout may use that level for real work,
    // provided the publication itself does not move any deeper.
    pub(super) fn reuses_publication_arm(&self, other: &Self, jumps: usize, left: usize) -> bool {
        if left >= jumps || other.bytes >= self.bytes {
            return false;
        }
        let a = self.shape();
        let b = other.shape();
        if b.depth != a.depth + 4 || b.lines >= a.lines || b.labels >= a.labels {
            return false;
        }
        self.w.publication_depth != 0
            && self.w.publication_depth == a.depth
            && other.w.publication_depth != 0
            && other.w.publication_depth <= a.depth
    }

    fn measure(&self) -> Shape {
        let w = &self.w;
        if self.bytes == 0 {
            return Shape::default();
        }
        let mut shape = Shape {
            depth: w.deepest,
            lines: w.extra_lines,
            labels: w.embedded_labels,
        };
        // Guard fusion deletes just the second line, which might have
        // been the deepest one. The offsets are in pre-schedule order.
        if !self.expansions.is_empty() && w.style < Style::Guarded {
            let mut skip = w.marks.iter().filter_map(|&(pos, mark)| match mark {
                Mark::Guard { padding: 1.., .. } => Some(pos + 1),
                _ => None,
            });
            let mut at = 0;
            let mut next = skip.next();
            for line in w.out.split_terminator('\n') {
                if Some(at) == next {
                    next = skip.next();
                } else {
                    shape.add(line);
                }
                at += line.len() + 1;
            }
        } else {
            for line in w.out.split_terminator('\n') {
                shape.add(line);
            }
        }
        // Other removed lines are method-level transfers or throws.
        // The remaining guard is at least as deep as either.
        let removed = self.expansions.values().filter(|p| p.remove).count();
        let labels = w.labels.iter().filter(|&&n| n > 0).count() - removed;
        shape.labels += labels;
        shape.lines += labels;
        shape.lines -= removed + w.layout.as_ref().map_or(0, |layout| layout.removed_lines);
        shape
    }
    pub(super) fn render(mut self) -> skip::Scheduled {
        // Reclaim address copies only in the winning layout. Raising
        // the budget earlier can invite longer, deeper alternatives.
        // Keep the same guarded exits and only expand more of them.
        if self.w.track_guards && self.w.labels.iter().any(|&n| n >= 2) {
            let credit = self
                .w
                .codes
                .iter()
                .map(|c| {
                    usize::from(c.area_copies)
                        + if self.w.early_vectors {
                            0
                        } else {
                            usize::from(c.vector_savings)
                        }
                })
                .sum::<usize>();
            if credit != 0 {
                let (bytes, plans) = self.w.compact_guards(self.w.cost().1, self.bytes + credit);
                if plans.values().map(|p| p.copies).sum::<usize>()
                    > self.expansions.values().map(|p| p.copies).sum::<usize>()
                    && self
                        .expansions
                        .iter()
                        .all(|(i, old)| plans.get(i).is_some_and(|p| p.copies >= old.copies))
                {
                    self.bytes = bytes;
                    self.expansions = plans;
                    self.shape.take();
                }
            }
        }
        #[cfg(test)]
        let expected = self.shape();
        let Self {
            w,
            bytes,
            mut expansions,
            ..
        } = self;
        if w.layout.is_none() && w.extra_bytes == 0 && w.out.len() == bytes && expansions.is_empty()
        {
            #[cfg(test)]
            assert_eq!(expected, Shape::text(&w.out));
            return w.out.into();
        }
        let mut result = String::with_capacity(bytes);
        let mut skips = skip::Plan::default();
        let mut append = |mut at: usize, end: usize, marks: &[(usize, Mark)]| {
            for &(pos, mark) in marks {
                // A label at a removed jump now designates the continuation.
                debug_assert!(pos <= end);
                match mark {
                    Mark::Skip {
                        owner,
                        depth,
                        reverse,
                    } => {
                        skips.begin(result.len() + (pos - at), owner, depth, reverse);
                    }
                    Mark::Guard { target, padding } if !expansions.is_empty() => {
                        result.push_str(&w.out[at..pos]);
                        result.push(' ');
                        at = pos + 1 + usize::from(padding);
                        if w.labels[target] >= 2
                            && let Some(plan) = expansions.get_mut(&target)
                            && plan.copies != 0
                        {
                            plan.copies -= 1;
                            result.push_str(w.codes[target].exit.as_deref().unwrap());
                            at += plan.width;
                        }
                    }
                    Mark::Label(index)
                        if w.labels[index] >= 2
                            && expansions.get(&index).is_some_and(|p| p.remove) =>
                    {
                        result.push_str(&w.out[at..pos]);
                        at = pos + 5 + w.codes[index].exit.as_ref().unwrap().len();
                    }
                    Mark::Label(index) if w.labels[index] != 0 => {
                        result.push_str(&w.out[at..pos]);
                        let end = result.len();
                        let _ = writeln!(result, "L_{:X}:", w.graph.blocks[index].start);
                        if w.labels[index] == 1 {
                            skips.label(&w, index, &result, end);
                        }
                        at = pos;
                    }
                    Mark::Body { index, depth } => {
                        debug_assert!(pos < end && w.out.as_bytes()[pos] == b'\n');
                        result.push_str(&w.out[at..pos]);
                        for s in &w.codes[index].body {
                            line(&mut result, usize::from(depth), s);
                        }
                        at = pos + 1;
                    }
                    _ => {}
                }
            }
            result.push_str(&w.out[at..end]);
        };
        if let Some(plan) = &w.layout {
            for (i, end) in plan
                .order
                .iter()
                .copied()
                .chain([(w.stops.len(), w.out.len())])
            {
                let start = if i == 0 { 0 } else { w.stops[i - 1].end };
                let limit = plan.first.get(i + 1).copied().unwrap_or(w.marks.len());
                append(start, end, &w.marks[plan.first[i]..limit]);
            }
        } else {
            append(0, w.out.len(), &w.marks);
        }
        debug_assert_eq!(result.len(), bytes);
        #[cfg(test)]
        assert_eq!(expected, Shape::text(&result));
        skip::Scheduled {
            text: result,
            plan: skips,
        }
    }
}

#[derive(Default)]
struct Terminal {
    width: usize,
    guards: usize,
    copies: usize,
    remove: bool,
}
impl Writer<'_> {
    // The selected layout determines actual jump sites, label widths,
    // indentation and fallthrough. A retry may also spend bytes saved
    // against the previously rendered method. The same expansion
    // cannot use these savings twice. No extra traversal of the CFG.
    fn compact_guards(&self, bytes: usize, limit: usize) -> (usize, HashMap<usize, Terminal>) {
        let mut plans = HashMap::<usize, Terminal>::new();
        if !self.track_guards || self.labels.iter().all(|&n| n < 2) {
            return (bytes, plans);
        }
        // After collapsing a class test with a reload, its missing
        // fast-edge assignment and branch no longer contribute to the
        // layout savings. Allow one throw for each of the two eliminated edges of
        // a reload diamond in the baseline. Retries use the actual limit.
        let limit = if limit == 0 {
            // Count only the fixed part of a removed indexed card mark,
            // never the inferred address length, indentation or label.
            let mark = "Native.il2cpp_codegen_write_barrier_dirty();".len();
            self.codes.iter().fold(bytes, |n, c| {
                // A shared metadata publication, like a class reload,
                // removes both edges of a guarded call.
                n + usize::from(c.reload_guard || c.shared_publication) * 2 * NULL_THROW.len()
                    + usize::from(c.indexed_marks) * mark
                    + usize::from(c.folded_bytes)
                    + if self.early_vectors {
                        usize::from(c.vector_savings)
                    } else {
                        0
                    }
            })
        } else {
            limit
        };
        let mut credit = limit.saturating_sub(bytes);
        for &(pos, mark) in &self.marks {
            if let Mark::Guard { target, padding } = mark {
                credit += usize::from(padding);
                let code = &self.codes[target];
                if self.labels[target] >= 2
                    && code.body.is_empty()
                    && self.graph.blocks[target].edges.is_empty()
                    && matches!(
                        code.exit.as_deref(),
                        Some(NULL_THROW | RANGE_THROW | ARRAY_THROW)
                    )
                {
                    let p = plans.entry(target).or_insert_with(|| Terminal {
                        width: jump_width(self.graph.blocks[target].start),
                        ..Terminal::default()
                    });
                    p.guards += 1;
                    debug_assert_eq!(
                        self.out.as_bytes()[pos + 1 + usize::from(padding) + p.width],
                        b'\n'
                    );
                }
            }
        }
        if plans.is_empty() {
            return (bytes, plans);
        }
        // A terminal at method depth immediately follows a syntactic
        // stop and has no co-located labels. All of its predecessors
        // must still be real guarded jumps; never drop a fallthrough.
        for (m, &(pos, mark)) in self.marks.iter().enumerate() {
            let Mark::Label(i) = mark else {
                continue;
            };
            if self.labels[i] >= 2
                && let Some(p) = plans.get_mut(&i)
            {
                let len = self.codes[i].exit.as_ref().unwrap().len();
                p.remove = p.guards == self.labels[i]
                    && p.guards == self.graph.blocks[i].preds.len()
                    && m > 0
                    && self.marks[m - 1].0 < pos
                    && self.marks.get(m + 1).is_none_or(|a| a.0 > pos)
                    && self
                        .stops
                        .binary_search_by_key(&pos, |s| s.end)
                        .is_ok_and(|j| {
                            self.stops.get(j + 1).is_some_and(|stop| {
                                stop.end == pos + 5 + len && stop.jump.is_none()
                            })
                        });
            }
        }
        let mut allocate = |i: usize, p: &mut Terminal| {
            let len = self.codes[i].exit.as_ref().unwrap().len();
            let extra = len - p.width;
            // Reclaim the label and statement only when the final
            // reference goes away. A retained label needs a real use.
            let reclaim = len + 5 + label_width(self.graph.blocks[i].start);
            if p.remove && extra * p.guards <= credit + reclaim {
                p.copies = p.guards;
                credit = credit + reclaim - extra * p.copies;
            } else {
                p.remove = false;
                p.copies = (credit / extra).min(p.guards).min(self.labels[i] - 1);
                credit -= extra * p.copies;
            }
        };
        if plans.len() == 1 {
            let (&i, p) = plans.iter_mut().next().unwrap();
            allocate(i, p);
        } else {
            // Sort by the same total order without hashing inside the comparator.
            let mut order = plans.iter_mut().collect::<Vec<_>>();
            order.sort_unstable_by_key(|(i, p)| (!p.remove, p.guards, **i));
            for (&i, p) in order {
                allocate(i, p);
            }
        }
        plans.retain(|_, p| p.copies > 0);
        if plans.is_empty() {
            (bytes, plans)
        } else {
            (bytes.max(limit) - credit, plans)
        }
    }
}
