//! A guard can skip a short straight-line arm after layout or share a
//! short-circuit condition with the next guard on its false edge. Only
//! consider genuine branch and label events in final schedule order.
//! The scheduled interval must still be the complete arm on the other
//! edge, without intervening labels or scope boundaries. Incoming
//! assignments at the join must agree with each edge independently.
use super::*;
mod exits;
mod nulls;
pub(super) use nulls::NullChecks;

#[derive(Clone, Copy)]
struct GuardSite {
    start: usize,
    owner: usize,
    depth: u8,
    reverse: bool,
}

// Source byte range, replacement and minimum indentation budget.
type Edit = (usize, usize, String, usize);

#[derive(Default)]
pub(super) struct Plan {
    pub(super) alternative: Option<String>,
    previous: Option<GuardSite>,
    pending: Option<GuardSite>,
    edits: Vec<Edit>,
    pub(super) exits: exits::Exits,
}
impl Plan {
    pub fn begin(&mut self, start: usize, owner: usize, depth: u8, reverse: bool) {
        self.previous = self.pending.replace(GuardSite {
            start,
            owner,
            depth,
            reverse,
        });
    }
    pub fn paired(&self) -> bool {
        self.previous.is_some()
    }

    // A short-circuit test can contain a single local assignment on its
    // right. Delay this until both transfers have actually been printed:
    // the layout winner may already have expanded one into a throw.
    pub fn combine(&mut self, w: &Writer<'_>, src: &str) {
        let (Some(a), Some(b)) = (self.previous.take(), self.pending) else {
            return;
        };
        let (first, second) = (a.owner, b.owner);
        if a.reverse || b.reverse || a.depth != b.depth || b.start <= a.start || first == second {
            return;
        }
        let g = w.graph;
        let block = &g.blocks[second];
        let [to, fall] = g.blocks[first].edges.as_slice() else {
            return;
        };
        let [target, other] = block.edges.as_slice() else {
            return;
        };
        if *fall != block.start
            || target != to
            || target == other
            || to == fall
            || block.preds != [first]
            || block.switch.is_some()
        {
            return;
        }
        let c = &w.codes[second];
        let [stmt] = c.body.as_slice() else { return };
        if c.class_guard
            || c.metadata_guard
            || c.exit.is_some()
            || c.switch.is_some()
            || stmt.len() > 120
            || !Writer::embedded(stmt)
        {
            return;
        }
        let Some(assign) = stmt.strip_suffix(';') else {
            return;
        };
        let Some((name, value)) = assign.split_once(" = ") else {
            return;
        };
        // Only merge an SSA register temporary. A property read after
        // an assignment can run a getter or yield a different value.
        let Some((reg, id)) = name.strip_prefix("__x").and_then(|s| s.split_once('_')) else {
            return;
        };
        let number = |s: &str| !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit());
        if !number(reg) || !number(id) {
            return;
        }
        let Some(right) = c.condition.as_deref() else {
            return;
        };
        let Some(cond) = right.strip_prefix(name) else {
            return;
        };
        let Some(left) = w.codes[first].condition.as_deref() else {
            return;
        };
        // Pattern tests produce built-in bool even when the local is
        // dynamic. Never turn a dynamic equality or truth test into ||.
        if !matches!(cond, " is null" | " is not null")
            || !cascade::predicate(left, true)
            || value.trim_start().starts_with("ref ")
            || value.contains("out var ")
        {
            return;
        }
        let Some(&join) = g.index.get(to) else { return };
        if w.labels[join] < 2
            || block
                .phis
                .iter()
                .chain(&g.blocks[join].phis)
                .any(|p| p.reg != crate::graph::MEM)
        {
            return;
        }
        let depth = usize::from(a.depth);
        let jump = format!("goto L_{to:X};");
        let start = a.start;
        let mut check = String::new();
        Guard {
            cond: left,
            reverse: false,
        }
        .emit(&mut check, depth, Some(&jump));
        line(&mut check, depth, stmt);
        if check.len() != b.start - start {
            return;
        }
        Guard {
            cond: right,
            reverse: false,
        }
        .emit(&mut check, depth, Some(&jump));
        if !src.get(start..).is_some_and(|s| s.starts_with(&check)) {
            return;
        }
        let mut replacement = String::new();
        Guard {
            cond: &format!("{left} || ({assign}){cond}"),
            reverse: false,
        }
        .emit(&mut replacement, depth, Some(&jump));
        // Limit the line to 120 columns plus the newline.
        if replacement.len() <= 121 && replacement.len() < check.len() {
            self.edits
                .push((start, start + check.len(), replacement, depth * 4));
            self.pending = None;
        }
    }

    pub fn label(&mut self, w: &Writer<'_>, index: usize, src: &str, end: usize) {
        let Some(site) = self.pending else { return };
        // First try to eliminate the last jump and possibly its label.
        // If this failed, the last pair might still share a destination.
        let count = self.edits.len();
        self.skip_arm(w, index, src, end, site);
        if self.edits.len() == count {
            self.combine(w, &src[..end]);
        }
        self.previous = None;
        self.pending = None;
    }

    fn skip_arm(&mut self, w: &Writer<'_>, index: usize, src: &str, end: usize, site: GuardSite) {
        let GuardSite {
            start,
            owner,
            depth: d,
            reverse,
        } = site;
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
    pub(crate) fn finish(mut self) -> String {
        let exits = std::mem::take(&mut self.plan.exits);
        let alternative = self.plan.alternative.take();
        let old = exits.expand(self.plan.apply(self.text));
        if let Some(new) = alternative
            && compact_body(&old, &new, 0)
            && new.matches("goto L_").count() < old.matches("goto L_").count()
            && Shape::text(&new).labels <= Shape::text(&old).labels
        {
            new
        } else {
            old
        }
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
