//! Rejoin single-entry alternatives separated by a cold code island.
//! Preserve copies on each original edge, including the outgoing edge
//! of a continuation moved into the same region as both alternatives.
use super::*;

impl Writer<'_> {
    fn straight(&self, i: usize) -> Option<usize> {
        let b = &self.graph.blocks[i];
        let c = &self.codes[i];
        let [_] = b.edges.as_slice() else {
            return None;
        };
        if self.inline[i]
            || self.labels[i] != 0
            || b.switch.is_some()
            || c.switch.is_some()
            || c.exit.is_some()
            || c.condition.is_some()
            || c.class_guard
            || c.metadata_guard
        {
            return None;
        }
        self.first_target(i)
    }
    pub(super) fn separated_diamond(
        &mut self,
        i: usize,
        t: usize,
        fall: u64,
        cond: &str,
        r: Region,
    ) -> Option<usize> {
        let g = self.graph;
        let a = i + 1;
        if r.enclosing.is_some()
            || r.depth >= MAX_DEPTH
            || a >= r.end
            || t <= a + 1
            || g.blocks[a].start != fall
            || g.blocks[t].preds != [i]
            || g.blocks[a].preds != [i]
        {
            return None;
        }
        let join = self.straight(a)?;
        if join <= t || self.inline[join] || self.straight(t)? != join {
            return None;
        }
        let arm = Region {
            then: Some(join),
            ..r
        };
        Guard {
            cond,
            reverse: false,
        }
        .emit(&mut self.out, r.depth, None);
        if !self.arm(i, t, t + 1, arm) {
            line(&mut self.out, r.depth, "else");
        } else {
            self.out.pop();
            self.out.push_str(" else\n");
        }
        self.arm(i, a, a + 1, arm);
        self.inline[t] = true;
        // Once a private arm moves, the next *emitted* block can
        // differ from the next address. No other incoming edge can
        // target this gap. Always retain a non-adjacent shared join.
        let mut k = a + 1;
        while k < r.end && self.inline[k] {
            k += 1;
        }
        let next = r.next(k);
        if next != Some(join) {
            let preds = &g.blocks[join].preds;
            if preds.len() == 2
                && preds.contains(&t)
                && preds.contains(&a)
                && let Some(out) = self.straight(join)
                && out > join
                && !self.inline[out]
            {
                self.write_block(join, r.depth);
                self.inline[join] = true;
                self.local_edge(join, out, r.depth, next, None);
            } else {
                self.jump(r.depth, join);
            }
        }
        Some(k)
    }

    // A single invocation or local assignment may be used as an embedded
    // statement. Reject declarations, labels, directives and extra effects.
    pub(super) fn embedded(text: &str) -> bool {
        let Some(stmt) = text.strip_suffix(';') else {
            return false;
        };
        if stmt.contains([';', '\n', '\r', '#']) || stmt.contains("//") || stmt.contains("/*") {
            return false;
        }
        let id = |s: &str| s.len() > 2 && s.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_');
        // A property setter on a cast SSA receiver is still a single
        // statement. Recognize only the emitter's closed cast and simple
        // argument; never move the setter or duplicate its evaluation.
        if let Some(rest) = stmt.strip_prefix("((global::")
            && let Some((owner, rest)) = rest.split_once(")(object)(")
            && let Some((receiver, rest)) = rest.split_once(")).")
            && let Some((member, value)) = rest.split_once(" = ")
        {
            let word = |s: &str| {
                !s.is_empty() && s.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
            };
            return owner.split('.').all(word)
                && receiver.starts_with("__")
                && id(receiver)
                && word(member)
                && (value == "this" || value.starts_with("__") && id(value));
        }
        if !stmt.starts_with("__") {
            return false;
        }
        stmt.split_once(" = ").is_some_and(|(name, _)| id(name))
            || stmt
                .strip_suffix(')')
                .and_then(|s| s.split_once('('))
                .is_some_and(|(head, _)| {
                    head.split('.').all(|word| {
                        !word.is_empty()
                            && word.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
                    })
                })
    }
    // The true or false arm can consist solely of a parallel assignment
    // on one edge. Inspect actual copies including per-edge overrides.
    pub(super) fn copy_arm(&mut self, owner: usize, start: usize, end: usize, r: Region) -> bool {
        if end != start + 1
            || !self.codes[start].body.is_empty()
            || self.graph.blocks[start].preds != [owner]
        {
            return false;
        }
        let Some(join) = self.straight(start) else {
            return false;
        };
        if r.then != Some(join) || self.inline[join] {
            return false;
        }
        let body = self.out.len();
        self.copies(r.depth + 1, owner, start);
        self.copies(r.depth + 1, start, join);
        if self.join_copy(body, r.depth + 1) {
            true
        } else {
            self.out.truncate(body);
            false
        }
    }
    pub(super) fn join_copy(&mut self, body: usize, depth: usize) -> bool {
        let Some(copy) = self.out[body..].strip_suffix(";\n") else {
            return false;
        };
        if copy.contains([';', '\r', '\n', '#']) || copy.contains("//") || copy.contains("/*") {
            return false;
        }
        if !self.fits_guard(body, copy.len() + 1 - 4 * depth) {
            return false;
        }
        self.out.replace_range(body - 1..body + 4 * depth, " ");
        true
    }
    pub(super) fn fits_guard(&self, body: usize, width: usize) -> bool {
        self.out[..body]
            .strip_suffix('\n')
            .and_then(|s| s.lines().next_back())
            .is_some_and(|head| !head.contains("//") && head.len() + 1 + width <= 120)
    }
    pub(super) fn embedded_arm(&self, owner: usize, start: usize, end: usize, r: Region) -> bool {
        if self.style < Style::Diamonds
            || end != start + 1
            || self.graph.blocks[start].preds != [owner]
        {
            return false;
        }
        let Some(next) = self.straight(start) else {
            return false;
        };
        let g = self.graph;
        r.then == Some(next)
            && !self.inline[next]
            && g.blocks[start]
                .phis
                .iter()
                .chain(&g.blocks[next].phis)
                .all(|p| p.reg == crate::graph::MEM)
            && matches!(&self.codes[start].body[..],[s]if Self::embedded(s))
    }
    // Two private arms leave the method by tail calls. Put the shorter
    // arm first and let the other one continue at the current depth.
    pub(super) fn short_tail(
        &mut self,
        i: usize,
        t: usize,
        fall: u64,
        cond: &str,
        r: Region,
    ) -> Option<usize> {
        let g = self.graph;
        let a = i + 1;
        if r.enclosing.is_some()
            || r.depth >= MAX_DEPTH
            || t != a + 1
            || t >= r.end
            || g.blocks[a].start != fall
        {
            return None;
        }
        for j in [a, t] {
            let b = &g.blocks[j];
            let c = &self.codes[j];
            if self.inline[j]
                || self.labels[j] != 0
                || b.preds != [i]
                || b.switch.is_some()
                || c.switch.is_some()
                || c.metadata_guard
                || c.class_guard
                || c.condition.is_some()
                || c.exit.is_some()
            {
                return None;
            }
            let ([pc], [(out, tail)]) = (&b.edges[..], &c.external[..]) else {
                return None;
            };
            if pc != out
                || g.index.contains_key(pc)
                || !(tail.ends_with("; return;")
                    || tail.starts_with("return ")
                    || tail == "return;")
                || tail.contains("//")
                || tail.contains('\n')
            {
                return None;
            }
        }
        if self.codes[t].body.len() >= self.codes[a].body.len() {
            return None;
        }
        Guard {
            cond,
            reverse: false,
        }
        .emit(&mut self.out, r.depth, None);
        self.arm(i, t, t + 1, r);
        self.copies(r.depth, i, a);
        self.write_block(a, r.depth);
        self.edge(a, g.blocks[a].edges[0], r.depth, None, None);
        Some(t + 1)
    }
}

impl Writer<'_> {
    // A private cold block may follow its own join in address order.
    // Prove the other region is single-entry. Its internal edges and
    // exits are rendered at their original positions in that region.
    pub(super) fn outlined_diamond(
        &mut self,
        i: usize,
        t: usize,
        fall: u64,
        cond: &str,
        r: Region,
    ) -> Option<usize> {
        let g = self.graph;
        let a = i + 1;
        if r.depth >= MAX_DEPTH
            || t <= a + 1
            || t >= r.end
            || g.blocks[a].start != fall
            || g.blocks[t].preds != [i]
        {
            return None;
        }
        let join = self.straight(t)?;
        if join <= a || join >= t || join - a > MAX_ARM || self.inline[join] {
            return None;
        }
        if !self.closed(i, a, join) || self.inline[a] {
            return None;
        }
        let d = r.depth;
        Guard {
            cond,
            reverse: false,
        }
        .emit(&mut self.out, d, None);
        self.out.pop();
        self.out.push_str(" {\n");
        self.copies(d + 1, i, t);
        self.write_block(t, d + 1);
        self.copies(d + 1, t, join);
        line(&mut self.out, d, "} else {");
        self.inline[t] = true;
        self.copies(d + 1, i, a);
        self.region(
            a,
            Region {
                end: join,
                then: Some(join),
                depth: d + 1,
                ..r
            },
        );
        line(&mut self.out, d, "}");
        Some(join)
    }
}
