//! Merge two adjacent, ordered tests of a common exit. The second test
//! is reachable only on the first test's false edge.
use super::*;

// A dynamic operand could select an overloaded ||. Only accept built-in
// null patterns or primitive integer comparisons of locals and literals.
pub(super) fn predicate(cond: &str, extended: bool) -> bool {
    let id = |s: &str| {
        if !extended {
            return s.starts_with("__")
                && s.bytes().all(|c| c.is_ascii_alphanumeric() || c == b'_');
        }
        let s = s.strip_prefix('@').unwrap_or(s);
        s.starts_with(|c: char| c == '_' || c.is_ascii_alphabetic())
            && s.bytes().all(|c| c.is_ascii_alphanumeric() || c == b'_')
    };
    if let Some(x) = cond
        .strip_suffix(" is null")
        .or_else(|| cond.strip_suffix(" is not null"))
    {
        return id(x);
    }
    let number = |s: &str| !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit());
    let operand = |s: &str| {
        if number(s) {
            return true;
        }
        ["(int)", "(uint)", "(long)", "(ulong)"].iter().any(|p| {
            s.strip_prefix(p).is_some_and(|s| {
                id(s)
                    || extended && number(s)
                    || s.strip_prefix('(')
                        .and_then(|s| s.strip_suffix(')'))
                        .is_some_and(id)
            })
        })
    };
    let mut parts = cond.split(' ');
    let (Some(a), Some(op), Some(b), None) =
        (parts.next(), parts.next(), parts.next(), parts.next())
    else {
        return false;
    };
    matches!(op, "==" | "!=" | ">" | "<" | ">=" | "<=") && operand(a) && operand(b)
}
impl Writer<'_> {
    pub(super) fn cascade(
        &mut self,
        i: usize,
        cond: &str,
        t: usize,
        fall: u64,
        r: Region,
    ) -> Option<usize> {
        let a = i + 1;
        let g = self.graph;
        if a >= r.end
            || t <= a + 1
            || self.inline[a]
            || self.labels[a] != 0
            || g.blocks[a].start != fall
        {
            return None;
        }
        let b = &g.blocks[a];
        let [yes, no] = b.edges.as_slice() else {
            return None;
        };
        let c = &self.codes[a];
        if *yes != g.blocks[t].start
            || *yes == *no
            || b.preds != [i]
            || !c.body.is_empty()
            || c.switch.is_some()
            || b.switch.is_some()
            || c.exit.is_some()
            || c.class_guard
            || c.metadata_guard
            || b.phis
                .iter()
                .chain(&g.blocks[t].phis)
                .any(|p| p.reg != crate::graph::MEM)
        {
            return None;
        }
        let second = c.condition.as_deref()?;
        let d = r.depth;
        let width = d * 4 + cond.len() + second.len() + 14;
        if width + jump_width(*yes) > 120 {
            return None;
        }
        if !predicate(cond, self.extended) || !predicate(second, self.extended) {
            if self.style == Style::Brief && predicate(cond, true) && predicate(second, true) {
                self.more_cascades = true;
            }
            return None;
        }
        let guard = Guard {
            cond: &format!("({cond}) || ({second})"),
            reverse: false,
        };
        if self.inline[t] {
            let exit = self.codes[t].exit.as_deref()?;
            if !self.codes[t].body.is_empty()
                || !matches!(exit, NULL_THROW | RANGE_THROW | ARRAY_THROW | "return;")
                || width + exit.len() > 120
            {
                return None;
            }
            guard.emit(&mut self.out, d, Some(exit));
        } else {
            guard.emit(&mut self.out, d, None);
            self.out.pop();
            let split = self.out.len();
            self.out.push(' ');
            let jump = self.local_edge(i, t, 0, None, r.enclosing);
            if jump
                && self.track_guards
                && self.codes[t]
                    .exit
                    .as_deref()
                    .is_some_and(|e| width + e.len() <= 120)
            {
                self.marks.push((
                    split,
                    Mark::Guard {
                        target: t,
                        padding: 0,
                    },
                ));
            }
        }
        self.edge(a, *no, d, r.next(a + 1), r.enclosing);
        Some(a + 1)
    }
}
