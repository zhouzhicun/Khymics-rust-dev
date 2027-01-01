use super::*;
use crate::{graph::Graph, structure::cleanup::part};

impl Lifetime {
    // Traverse the unprojected graph, including slow lookup calls and
    // out-of-line throws. No edge may enter after the receiver was saved.
    fn region(&self, g: &Graph, r: &Release<'_>, eh: &ExceptionGraph) -> Option<Vec<bool>> {
        let mut inside = vec![false; g.blocks.len()];
        let mut pending = vec![self.from];
        while let Some(i) = pending.pop() {
            if i == self.to || inside[i] {
                continue;
            }
            if i < self.from || (self.to..=self.done).contains(&i) || i == self.fail {
                return None;
            }
            inside[i] = true;
            for t in &g.blocks[i].edges {
                let j = *g.index.get(t)?;
                if j == self.from {
                    return None;
                }
                pending.push(j)
            }
        }
        let mut calls = eh.edges().iter();
        let preserved =
            |reg: u8| reg as u32 == r.rx || r.slot_address.is_none() && reg as u32 == r.slot;
        for (i, b) in g.blocks.iter().enumerate() {
            if i == self.from {
                continue;
            }
            if i == self.to || inside[i] {
                if b.preds.iter().any(|&p| !inside[p]) || b.phis.iter().any(|p| preserved(p.reg)) {
                    return None;
                }
            } else if (self.to + 1..=self.check).contains(&i)
                && b.preds.iter().any(|&p| !(self.to..self.check).contains(&p))
            {
                return None;
            }
            if !inside[i] {
                continue;
            }
            for s in &g.steps[b.ops.clone()] {
                if s.outputs.iter().any(|&(reg, _)| preserved(reg)) {
                    return None;
                }
                match s.ins.flow {
                    Flow::Call(_) | Flow::CallIndirect if calls.next()?.call != s.ins.pc => {
                        return None;
                    }
                    Flow::Return | Flow::JumpIndirect | Flow::Trap => return None,
                    _ => (),
                }
            }
        }
        if !g.blocks[self.to].preds.iter().any(|&i| inside[i]) || calls.next().is_some() {
            return None;
        }
        Some(inside)
    }

    pub(super) fn fold(
        &self,
        w: &Writer<'_>,
        codes: &[Code],
        eh: &ExceptionGraph,
        edge_values: &EdgeValues,
        r: &Release<'_>,
    ) -> Option<String> {
        let g = w.g;
        let inside = self.region(g, r, eh)?;
        let plan = &w.lookup;
        let removed = |i| (self.to..=self.check).contains(&i) || i == self.fail;
        let skip = |i| plan.skip.get(i).copied().unwrap_or(false);
        if [self.from, self.to, self.done].into_iter().any(skip)
            || plan
                .redirect
                .iter()
                .any(|(&h, &j)| inside[h] != inside[j] || removed(h) != removed(j))
            || g.blocks[self.to].phis.iter().any(|p| p.reg != MEM)
        {
            return None;
        }
        let mut blocks = vec![];
        let mut inner = vec![];
        for (i, b) in g.blocks.iter().enumerate() {
            if !inside[i] || skip(i) {
                continue;
            }
            let mut b = b.clone();
            let mut c = codes[i].clone();
            if !c.external.is_empty()
                || b.switch.is_some()
                || b.edges.is_empty() && !c.exit.as_deref().is_some_and(|v| v.starts_with("throw "))
                || b.edges.len() == 2 && b.edges[1] != g.blocks.get(i + 1)?.start
            {
                return None;
            }
            if i == self.from {
                b.preds.clear();
                b.phis.clear();
                c.body.clear();
            }
            blocks.push(b);
            inner.push(c);
        }
        let mut stop = g.blocks[self.to].clone();
        stop.edges.clear();
        stop.phis.clear();
        blocks.push(stop);
        inner.push(Code::default());
        let body = part(g, blocks, &inner, &w.values, edge_values, plan)?;
        let receiver = &w.values[self.resource as usize];
        let mut result = vec![];
        let mut outer = vec![];
        for (i, b) in g.blocks.iter().enumerate() {
            if removed(i) || skip(i) || inside[i] && i != self.from {
                continue;
            }
            let mut b = b.clone();
            let mut c = codes[i].clone();
            if i == self.from {
                b.edges = vec![g.blocks[self.done].start];
                c.condition = None;
                c.body.extend(["try".into(), "{".into()]);
                c.body.extend(body.lines().map(str::to_string));
                if body
                    .trim_end()
                    .ends_with(&format!("L_{:X}:", g.blocks[self.to].start))
                {
                    c.body.push("    ;".into())
                }
                c.body.extend([
                    "}".into(),
                    "finally".into(),
                    "{".into(),
                    format!("    ((object){receiver} as global::System.IDisposable)?.Dispose();"),
                    "}".into(),
                ]);
            } else if i == self.done {
                for p in &mut b.preds {
                    if *p == self.check {
                        *p = self.from;
                    }
                }
                b.phis.clear();
            }
            result.push(b);
            outer.push(c);
        }
        part(g, result, &outer, &w.values, edge_values, plan)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::graph::exception::ExceptionEdge;

    #[test]
    fn exact_call_coverage_includes_cold_edges_and_excludes_acquisition_and_release() {
        // Acquire; save X19; CBZ to an outlined throw. The ordinary loop
        // calls BLR, then exits to the release and pending-exception check.
        // An outlined block can be physically after the epilogue.
        let words = [
            0x94000040_u32,
            0xaa0003f3,
            0xb4000120,
            0xd503201f,
            0xd63f0100,
            0xb5ffffc0,
            0x94000042,
            0x14000001,
            0xb5000054,
            0xd65f03c0,
            0xd65f03c0,
            0x94000044,
            0x17fffffa,
        ];
        let bytes: Vec<_> = words.iter().flat_map(|w| w.to_le_bytes()).collect();
        let mut g = Graph::build(0x1000, &bytes, |_| 0, 0).unwrap();
        let [head, body, release, check, done, fail, cold] =
            [0x1000, 0x100c, 0x1018, 0x1020, 0x1024, 0x1028, 0x102c].map(|pc| g.index[&pc]);
        let life = Lifetime {
            from: head,
            to: release,
            check,
            fail,
            done,
            resource: 0,
        };
        let mut r = Release {
            rx: 19,
            pending: 20,
            slot: 21,
            slot_address: None,
            cast: 0,
            resume: 0,
            lookup: &[],
            trigger: 0,
        };
        let table = |calls: &[u64]| ExceptionGraph::Decoded {
            sites: vec![],
            edges: calls
                .iter()
                .map(|&call| ExceptionEdge {
                    call,
                    landing_pad: 0x2000,
                    site: 0,
                })
                .collect(),
            dispatches: vec![],
            handler: None,
        };
        let exact = table(&[0x1010, 0x102c]);
        let mask = life.region(&g, &r, &exact).unwrap();
        for (i, &inside) in mask.iter().enumerate() {
            assert_eq!(inside, [head, body, cold].contains(&i));
        }
        for calls in [
            &[0x1010][..],             // omitted cold throw
            &[0x102c],                 // omitted indirect call
            &[0x1000, 0x1010, 0x102c], // acquisition under the handler
            &[0x1010, 0x1018, 0x102c], // release under the handler
            &[0x1010, 0x102c, 0x1038], // extra edge
        ] {
            assert!(life.region(&g, &r, &table(calls)).is_none());
        }
        let step = g.blocks[body].ops.start;
        g.steps[step].outputs.push((19, 0));
        assert!(life.region(&g, &r, &exact).is_none());
        g.steps[step].outputs.pop();
        g.steps[step].outputs.push((21, 0));
        assert!(life.region(&g, &r, &exact).is_none());
        // Re-materializing the slot after the try makes it a scratch
        // register in the body, but never relaxes receiver preservation.
        r.slot_address = Some(0x3000);
        assert!(life.region(&g, &r, &exact).is_some());
        g.blocks[cold].preds.push(done);
        assert!(life.region(&g, &r, &exact).is_none());
        g.blocks[cold].preds.pop();
        g.blocks[cold].edges = vec![g.blocks[head].start];
        assert!(life.region(&g, &r, &exact).is_none());
        g.blocks[cold].edges = vec![g.blocks[done].start];
        assert!(life.region(&g, &r, &exact).is_none());
    }
}
