//! A guard can skip a short straight-line arm after layout. Only
//! consider genuine branch and label events in final schedule order.
//! The scheduled interval must still be the complete arm on the other
//! edge, without intervening labels or scope boundaries. Incoming
//! assignments at the join must agree with each edge independently.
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
        let join = &g.blocks[index];
        let braced = join.phis.iter().any(|phi| phi.reg != crate::graph::MEM);
        let cond = w.codes[owner].condition.as_deref().unwrap();
        let shared = w.labels[index] > 1;
        // Reversing a bare guard must not introduce an overloaded !
        // on a newly eligible shared target. Copy guards retain polarity.
        if braced && (join.phis.len() > 64 || join.preds.len() > 64)
            || !braced && shared && !cascade::predicate(cond, true)
        {
            return;
        }
        // Keep a shared label in its old scope, immediately after the
        // new arm. Last-use labels can be consumed with the jump.
        let stop = if shared { end } else { src.len() };
        let mut storage = [""; 6];
        let items = &mut storage[..if braced { 6 } else { 3 }];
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
                if braced
                    || !block.edges.is_empty()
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
        if at != index || !braced && len == 0 {
            return;
        }
        let items = &items[..len];
        let head = Guard { cond, reverse };
        let span = &src[start..end];
        let mut check = String::new();
        let jump = format!("goto L_{to:X};");
        if braced {
            if let Some(replacement) = copy_guard(
                head,
                depth,
                &jump,
                span,
                [w.assignment(owner, index), w.assignment(prev, index)],
                items,
            ) && replacement.len() <= stop - start
            {
                self.edits.push((start, stop, replacement, (depth + 1) * 4));
            }
            return;
        }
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
        if replacement.len() <= stop - start
            && replacement.lines().count() <= span.lines().count() + usize::from(!shared)
        {
            self.edits.push((start, stop, replacement, needed));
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

// Keep the condition and its polarity, and execute each incoming
// assignment only on the original path. The second tuple (if any)
// must still follow every statement of the private arm.
fn copy_guard(
    head: Guard<'_>,
    depth: usize,
    jump: &str,
    span: &str,
    [direct, via]: [String; 2],
    items: &[&str],
) -> Option<String> {
    let first = direct.strip_suffix('\n')?;
    let rhs = first.strip_suffix(';')?;
    if rhs.contains([';', '\n', '\r']) || rhs.contains("//") || rhs.contains("/*") {
        return None;
    }
    let second = via.strip_suffix('\n');
    if items.is_empty() && second.is_none() || second.is_some_and(|s| s.contains(['\n', '\r'])) {
        return None;
    }

    let mut check = String::new();
    head.emit(&mut check, depth, None);
    if span.starts_with(&check) {
        line(&mut check, depth, "{");
    } else {
        check.pop();
        check.push_str(" {\n");
    }
    line(&mut check, depth + 1, first);
    line(&mut check, depth + 1, jump);
    line(&mut check, depth, "}");
    let path = |dst: &mut String, d| {
        for stmt in items.iter().copied().chain(second) {
            line(dst, d, stmt);
        }
    };
    path(&mut check, depth);
    if check != span {
        return None;
    }

    let mut replacement = String::new();
    if depth * 4 + 10 + head.cond.len() + first.len() <= 120 {
        head.emit(&mut replacement, depth, Some(first));
    } else {
        head.emit(&mut replacement, depth, None);
        line(&mut replacement, depth + 1, first);
    }
    line(&mut replacement, depth, "else {");
    path(&mut replacement, depth + 1);
    line(&mut replacement, depth, "}");
    Some(replacement)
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
