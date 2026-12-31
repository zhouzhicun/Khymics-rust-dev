//! A guard can skip a short straight-line arm after layout. Only
//! consider genuine branch and label events in final schedule order.
//! The scheduled interval must still be the complete arm on the other
//! edge, without intervening labels, phi copies or scope boundaries.
use super::*;

#[derive(Default)]
pub(super) struct Plan {
    pending: Option<(usize, usize, u8, bool)>,
    edits: Vec<(usize, usize, String, usize)>,
}
impl Plan {
    pub fn begin(&mut self, start: usize, owner: usize, depth: u8, reverse: bool) {
        self.pending = Some((start, owner, depth, reverse));
    }
    pub fn label(&mut self, w: &Writer<'_>, index: usize, src: &str, end: usize) {
        let Some((start, owner, d, reverse)) = self.pending.take() else {
            return;
        };
        let g = w.graph;
        let depth = usize::from(d);
        let b = &g.blocks[owner];
        let to = g.blocks[index].start;
        if b.edges[usize::from(reverse)] != to || start >= end {
            return;
        }
        let Some(&a) = g.index.get(&b.edges[usize::from(!reverse)]) else {
            return;
        };
        // Tail scheduling and a projected lookup can place short pieces
        // from different address ranges next to each other. Follow the
        // actual CFG, and require a single predecessor at every piece.
        let mut items = [""; 3];
        let mut len = 0;
        let mut prev = owner;
        let mut at = a;
        for _ in 0..4 {
            if at == index || at == owner {
                return;
            }
            let arm = &w.codes[at];
            let block = &g.blocks[at];
            if arm.metadata_guard
                || arm.class_guard
                || arm.switch.is_some()
                || block.switch.is_some()
                || arm.condition.is_some()
                || block.phis.iter().any(|p| p.reg != crate::graph::MEM)
            {
                return;
            }
            if let Some(exit) = arm.exit.as_deref() {
                if !block.edges.is_empty()
                    || !arm.body.is_empty()
                    || !plain_return(exit)
                    || len == items.len()
                {
                    return;
                }
                items[len] = exit;
                len += 1;
                at = index;
                break;
            }
            if block.preds != [prev]
                || arm.body.len() > items.len() - len
                || !arm.body.iter().all(|s| Writer::embedded(s))
            {
                return;
            }
            for text in &arm.body {
                items[len] = text;
                len += 1;
            }
            let [next] = block.edges.as_slice() else {
                return;
            };
            let Some(&next) = g.index.get(next) else {
                return;
            };
            prev = at;
            at = next;
            if at == index {
                break;
            }
        }
        if at != index || len == 0 {
            return;
        }
        let items = &items[..len];
        let cond = w.codes[owner].condition.as_deref().unwrap();
        let head = Guard { cond, reverse };
        let span = &src[start..end];
        let mut check = String::new();
        let jump = format!("goto L_{to:X};");
        head.emit(&mut check, depth, Some(&jump));
        if !span.starts_with(&check) {
            check.clear();
            head.emit(&mut check, depth, None);
            line(&mut check, depth + 1, &jump);
        }
        for stmt in items {
            line(&mut check, depth, stmt);
        }
        if check != span {
            return;
        }
        let guard = Guard {
            cond,
            reverse: !reverse,
        };
        let mut replacement = String::new();
        let needed = if let [stmt] = items
            && depth * 4 + cond.len() + 10 + stmt.len() <= 120
        {
            guard.emit(&mut replacement, depth, Some(stmt));
            depth * 4
        } else {
            guard.emit(&mut replacement, depth, None);
            replacement.pop();
            replacement.push_str(" {\n");
            for stmt in items {
                line(&mut replacement, depth + 1, stmt);
            }
            line(&mut replacement, depth, "}");
            (depth + 1) * 4
        };
        if replacement.len() <= src.len() - start
            && replacement.lines().count() <= span.lines().count() + 1
        {
            self.edits.push((start, src.len(), replacement, needed));
        }
    }
    pub fn apply(self, src: String) -> String {
        if self.edits.is_empty() {
            return src;
        }
        let max = src.lines().map(indent_width).max().unwrap_or(0);
        let mut at = 0;
        let mut out = String::new();
        for (start, end, replacement, needed) in self.edits {
            if needed > max {
                continue;
            }
            if at == 0 {
                out.reserve(src.len());
            }
            out.push_str(&src[at..start]);
            out.push_str(&replacement);
            at = end;
        }
        if at == 0 {
            return src;
        }
        out.push_str(&src[at..]);
        out
    }
}

// Array pruning compares two alternative CFGs and their declaration
// sets. Freeze that decision before applying late schedule cleanups.
pub(crate) struct Scheduled {
    pub(crate) text: String,
    pub(super) plan: Plan,
}
impl Scheduled {
    pub(crate) fn finish(self) -> String {
        self.plan.apply(self.text)
    }
}
impl From<String> for Scheduled {
    fn from(text: String) -> Self {
        Self {
            text,
            plan: Plan::default(),
        }
    }
}
