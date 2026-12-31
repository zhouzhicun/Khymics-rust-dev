//! Join whole outer sequences across unconditional transfers. Split
//! only after a syntactic exit at method depth; no path can fall into a
//! relocated sequence. Internal scopes, edge assignments and labels move
//! as one unit. An open final sequence must remain last.
use super::*;
use std::num::NonZeroUsize;

pub(super) struct Stop {
    end: usize,
    jump: Option<(usize, usize)>, // start of goto text and destination block
}

// Keep slices in their original coordinates until a rendering wins.
// Each deleted top-level transfer occupies exactly one line.
pub(super) struct Layout {
    order: Vec<(usize, usize)>,
    first: Vec<usize>,
    pub(super) removed_bytes: usize,
    pub(super) removed_lines: usize,
}

impl Writer<'_> {
    pub(super) fn jump(&mut self, depth: usize, target: usize) {
        self.labels[target] += 1;
        let start = self.out.len();
        let pc = self.graph.blocks[target].start;
        indent(&mut self.out, depth);
        let _ = writeln!(self.out, "goto L_{pc:X};");
        if depth == 1 {
            self.stops.push(Stop {
                end: self.out.len(),
                jump: Some((start, target)),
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
        let mut used = vec![false; count];
        let mut order = Vec::with_capacity(count);
        for s in &self.stops {
            if let Some((_, target)) = s.jump
                && let Some(to) = targets[target]
            {
                head[to.get()] = false;
            }
        }
        let mut removed_bytes = 0;
        let mut removed_lines = 0;
        // Keep the real entry first, then any other chain heads, then
        // isolated cycles. Close a cycle with the original labelled edge.
        for mut i in (0..count).filter(|&i| head[i]).chain(0..count) {
            while !used[i] {
                used[i] = true;
                let s = &self.stops[i];
                if let Some((cut, target)) = s.jump
                    && let Some(to) = targets[target]
                    && !used[to.get()]
                {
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

    pub(super) fn finish(mut self, bytes: usize) -> String {
        let bytes = self.actual_size(bytes);
        if self.layout.is_none() && self.extra_bytes == 0 && bytes == self.out.len() {
            return self.out;
        }
        let mut result = String::with_capacity(bytes);
        let mut append = |mut at: usize, end: usize, marks: &[(usize, Mark)]| {
            for &(pos, mark) in marks {
                // A label at a removed jump now designates the continuation.
                debug_assert!(pos <= end);
                match mark {
                    Mark::Label(index) if self.labels[index] != 0 => {
                        result.push_str(&self.out[at..pos]);
                        let _ = writeln!(result, "L_{:X}:", self.graph.blocks[index].start);
                        at = pos;
                    }
                    Mark::Body { index, depth } => {
                        debug_assert!(pos < end && self.out.as_bytes()[pos] == b'\n');
                        result.push_str(&self.out[at..pos]);
                        for s in &self.codes[index].body {
                            line(&mut result, depth, s);
                        }
                        at = pos + 1;
                    }
                    _ => {}
                }
            }
            result.push_str(&self.out[at..end]);
        };
        if let Some(plan) = self.layout {
            for (i, end) in plan
                .order
                .into_iter()
                .chain([(self.stops.len(), self.out.len())])
            {
                let start = if i == 0 { 0 } else { self.stops[i - 1].end };
                let limit = plan.first.get(i + 1).copied().unwrap_or(self.marks.len());
                append(start, end, &self.marks[plan.first[i]..limit]);
            }
        } else {
            append(0, self.out.len(), &self.marks);
        }
        debug_assert_eq!(result.len(), bytes);
        result
    }
}
