//! Join whole outer sequences across unconditional transfers. Split
//! only after a syntactic exit at method depth; no path can fall into a
//! relocated sequence. Internal scopes, edge assignments and labels move
//! as one unit. An open final sequence must remain last.
use super::*;

pub(super) struct Stop {
    end: usize,
    jump: Option<(usize, usize)>, // start of goto text and destination block
}

impl Writer<'_> {
    pub(super) fn jump(&mut self, depth: usize, target: usize) {
        self.labels[target] += 1;
        let start = self.out.len();
        let pc = self.graph.blocks[target].start;
        line(&mut self.out, depth, &format!("goto L_{pc:X};"));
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
            while let Some(&(pos, target)) = self.marks.get(at) {
                if pos >= self.stops[i].end {
                    break;
                }
                if pos == start(i) && i > 0 {
                    targets[target] = Some(i);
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
                head[to] = false;
            }
        }
        let mut joined = false;
        // Keep the real entry first, then any other chain heads, then
        // isolated cycles. Close a cycle with the original labelled edge.
        for mut i in (0..count).filter(|&i| head[i]).chain(0..count) {
            while !used[i] {
                used[i] = true;
                let s = &self.stops[i];
                if let Some((cut, target)) = s.jump
                    && let Some(to) = targets[target]
                    && !used[to]
                {
                    self.labels[target] -= 1;
                    order.push((i, cut));
                    i = to;
                    joined = true;
                } else {
                    order.push((i, s.end));
                    break;
                }
            }
        }
        if !joined {
            return;
        }
        let mut text = String::with_capacity(self.out.len());
        let mut marks = Vec::with_capacity(self.marks.len());
        for (i, end) in order.into_iter().chain([(count, self.out.len())]) {
            let pos = start(i);
            let limit = first.get(i + 1).copied().unwrap_or(self.marks.len());
            for &(off, target) in &self.marks[first[i]..limit] {
                // Marks on a removed jump now designate its continuation.
                debug_assert!(off <= end);
                marks.push((text.len() + (off - pos), target));
            }
            text.push_str(&self.out[pos..end]);
        }
        self.out = text;
        self.marks = marks;
    }
}
