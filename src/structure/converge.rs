//! Recover switch arms by following their own edges rather than dividing
//! the address interval at each case label. The range guard's default
//! may be between two arms. One case can even enter the join directly.
use super::*;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum CaseLayout {
    Standard,
    Search,
    Joined,
}

impl Writer<'_> {
    // A private straight path, optionally guarded by exits which the layout
    // can inline or leave shared. Stop before the first continuation.
    fn case_path(&self, owner: usize, start: usize) -> Option<(usize, usize)> {
        let g = self.graph;
        if start <= owner || start - owner > MAX_LOOP {
            return None;
        }
        let mut prev = owner;
        for i in start..start + MAX_ARM {
            let b = g.blocks.get(i)?;
            let c = &self.codes[i];
            if b.preds != [prev]
                || self.labels[i] != 0
                || self.inline[i]
                || b.switch.is_some()
                || c.switch.is_some()
                || c.exit.is_some()
                || c.class_guard
                || c.metadata_guard
                || !c.external.is_empty()
            {
                return None;
            }
            match b.edges.as_slice() {
                [pc] if c.condition.is_none() => {
                    let join = *g.index.get(pc)?;
                    return (join > i
                        && (!self.inline[join]
                            || self.codes[join].exit.as_deref() == Some("return;")
                                && g.blocks[join].edges.is_empty()))
                    .then_some((i + 1, join));
                }
                [yes, no] if c.condition.is_some() => {
                    let t = *g.index.get(yes)?;
                    if (!self.inline[t]
                        && !(self.codes[t].direct_throw
                            && bare_null_throw(&self.codes[t], &g.blocks[t])))
                        || g.blocks.get(i + 1)?.start != *no
                        || !g.blocks[t].edges.is_empty()
                        || g.blocks[t].phis.iter().any(|p| p.reg != crate::graph::MEM)
                        || !self.codes[t].body.is_empty()
                        || !matches!(
                            self.codes[t].exit.as_deref(),
                            Some(NULL_THROW | ARRAY_THROW | RANGE_THROW | "return;")
                        )
                    {
                        return None;
                    }
                }
                _ => return None,
            }
            prev = i;
        }
        None
    }

    pub(super) fn converging_cases(
        &mut self,
        owner: usize,
        r: Region,
    ) -> Option<(usize, HashMap<usize, usize>)> {
        let g = self.graph;
        let sw = g.blocks[owner].switch.as_ref()?;
        if r.depth >= MAX_DEPTH || sw.residual || !(2..=MAX_LOOP).contains(&sw.cases.len()) {
            return None;
        }
        let (end, join) = self.case_path(owner, owner + 1)?;
        if end > r.end || join - owner > MAX_LOOP || self.inline[join] {
            return None;
        }
        let mut ends = HashMap::new();
        let mut joined = 0;
        for (pc, _) in &sw.cases {
            let start = *g.index.get(pc)?;
            // A different switch may also target a case. Preserve such
            // edges verbatim. Neither move nor duplicate that case.
            if start != join
                && let Some((end, target)) = self.case_path(owner, start)
                && (target == join || self.inline[target])
            {
                if ends.insert(start, end).is_some() {
                    return None;
                }
                joined += usize::from(target == join);
            }
        }
        if joined < 2 || !ends.contains_key(&(owner + 1)) {
            return None;
        }
        self.cases = CaseLayout::Joined;
        Some((join, ends))
    }
}
