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

// A compiler can share a second set of phi transfers between several
// cases. Preserve *both* parallel assignments in order, never substitute
// strings or move a shared operation past an arm. Only a closed forward
// subgraph of empty blocks can be replaced this way.
pub(super) struct CopyArms {
    pub join: usize,
    pub transfers: HashMap<u64, String>,
}
impl Writer<'_> {
    pub(super) fn copy_arms(&self, owner: usize, r: Region) -> Option<CopyArms> {
        let g = self.graph;
        let dispatch = g.blocks[owner].switch.as_ref()?;
        if self.cases == CaseLayout::Standard
            || dispatch.residual
            || r.enclosing.is_some()
            || r.depth >= MAX_DEPTH
            || !(3..=32).contains(&dispatch.cases.len())
        {
            return None;
        }
        let forward = |i: usize| -> Option<usize> {
            if i <= owner
                || i >= r.end
                || i - owner > MAX_LOOP
                || self.inline[i]
                || self.labels[i] != 0
            {
                return None;
            }
            let b = &g.blocks[i];
            let c = &self.codes[i];
            if b.switch.is_some()
                || c.switch.is_some()
                || c.exit.is_some()
                || c.condition.is_some()
                || c.class_guard
                || c.metadata_guard
                || !c.external.is_empty()
                || !c.body.is_empty()
                || b.phis.len() > 8
            {
                return None;
            }
            let [pc] = b.edges.as_slice() else {
                return None;
            };
            let target = *g.index.get(pc)?;
            (target > i && target - i <= MAX_LOOP).then_some(target)
        };
        let mut routes = HashMap::new();
        let mut tails = std::collections::HashSet::new();
        let mut common = None;
        for (pc, labels) in &dispatch.cases {
            let a = *g.index.get(pc)?;
            if labels.is_empty() || g.blocks[a].preds != [owner] {
                return None;
            }
            let tail = forward(a)?;
            let join = forward(tail)?;
            if common.replace(join).is_some_and(|prev| prev != join)
                || routes.insert(a, tail).is_some()
            {
                return None;
            }
            tails.insert(tail);
        }
        let join = common?;
        if tails.len() < 2
            || join > r.end
            || join - owner > MAX_LOOP
            || r.next(join) != Some(join)
            || self.inline[join]
            || g.blocks[join].phis.len() > 8
        {
            return None;
        }
        for &tail in &tails {
            if routes.contains_key(&tail)
                || g.blocks[tail]
                    .preds
                    .iter()
                    .any(|i| routes.get(i) != Some(&tail))
            {
                return None;
            }
        }
        if (owner + 1..join)
            .any(|i| !self.inline[i] && !routes.contains_key(&i) && !tails.contains(&i))
        {
            return None;
        }
        let mut transfers = HashMap::new();
        for (a, tail) in routes {
            let mut body = String::new();
            for (from, to) in [(owner, a), (a, tail), (tail, join)] {
                let copy = self.assignment(from, to);
                let text = copy.trim();
                if !text.is_empty() {
                    if text.contains(['\r', '\n'])
                        || text.contains("//")
                        || !text.ends_with(';')
                        || body.len() + text.len() > 100
                    {
                        return None;
                    }
                    body.push_str(text);
                    body.push(' ');
                }
            }
            body.push_str("break;");
            transfers.insert(g.blocks[a].start, body);
        }
        Some(CopyArms { join, transfers })
    }
}
