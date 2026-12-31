//! A cold side path can be scheduled after its continuation. Use the
//! original edge identities for both copies. A private block can move
//! exactly once; no assignment or test is duplicated.
use super::*;

impl Writer<'_> {
    fn island(&self, owner: usize, at: usize, region: Region) -> Option<(usize, u64)> {
        let g = self.graph;
        let pc = g.blocks[at].start;
        if self.style < Style::Relocate
            || at <= owner + 1
            || at >= region.end && (self.style < Style::Cascade || region.enclosing.is_some())
            || self.inline[at]
            || self.labels[at] != 0
        {
            return None;
        }
        let b = &g.blocks[at];
        let code = &self.codes[at];
        let &[out] = b.edges.as_slice() else {
            return None;
        };
        // Never displace a fallthrough, a loop header, an initialization
        // pair or a table. In particular, a unique predecessor can still
        // have TWO edges to this block.
        // Moving a private block with a forward successor still emits
        // the outgoing edge (and any copies) at its unique use. Reserve
        // this for the candidate checked against the complete layout.
        if at >= region.end
            && !g
                .index
                .get(&out)
                .is_some_and(|&end| end > owner && !self.inline[end])
            || b.preds != [owner]
            || g.blocks[owner].edges.iter().filter(|&&a| a == pc).count() != 1
            || b.switch.is_some()
            || code.switch.is_some()
            || code.condition.is_some()
            || code.exit.is_some()
            || code.class_guard
            || code.metadata_guard
            || g.index
                .get(&out)
                .is_some_and(|&end| end == at || (self.style < Style::Tight && end > at))
        {
            return None;
        }
        Some((at, out))
    }

    pub(super) fn move_guard(
        &mut self,
        owner: usize,
        guard: Guard<'_>,
        yes: usize,
        no: u64,
        r: Region,
    ) -> Option<()> {
        let (at, out) = self.island(owner, yes, r)?;
        let next = r.next(owner + 1);
        let g = self.graph;
        let other = *g.index.get(&no)?;
        // When the cold arm also reaches the very next block, it must
        // bypass the copies on the guard's false edge. They are a single
        // parallel assignment. Otherwise keep the explicit side exit.
        if next != Some(other) || self.inline[other] || r.depth >= MAX_DEPTH {
            return None;
        }
        let d = r.depth;
        guard.emit(&mut self.out, d, None);
        if self.style == Style::Cascade {
            self.out.pop();
            self.out.push_str(" {\n");
        } else {
            line(&mut self.out, d, "{");
        }
        copies(&mut self.out, d + 1, owner, at, g, self.values);
        self.write_block(at, d + 1);
        self.edge(at, out, d + 1, next, r.enclosing);
        line(&mut self.out, d, "}");
        self.inline[at] = true;
        if out == no {
            let mark = self.out.len();
            line(&mut self.out, d, "else");
            line(&mut self.out, d, "{");
            let start = self.out.len();
            copies(&mut self.out, d + 1, owner, other, g, self.values);
            if self.out.len() == start {
                self.out.truncate(mark);
            } else {
                line(&mut self.out, d, "}");
            }
        } else {
            self.edge(owner, no, d, next, r.enclosing);
        }
        Some(())
    }

    pub(super) fn move_jump(&mut self, owner: usize, target: u64, r: Region) -> Option<()> {
        let (at, out) = self.island(owner, *self.graph.index.get(&target)?, r)?;
        copies(&mut self.out, r.depth, owner, at, self.graph, self.values);
        self.write_block(at, r.depth);
        self.inline[at] = true;
        self.edge(at, out, r.depth, r.next(owner + 1), r.enclosing);
        Some(())
    }
}
