//! A reference-valued resource released via a bound System.IDisposable
//! call. Prove identity of all three exits before replacing the native
//! pending-exception test. No handler is inferred from the method name.
mod conditional;
mod pad;
#[cfg(test)]
mod tests;
use super::{Code, Detached, EdgeValues, ExceptionGraph, Flow, Graph, Wrapper, Writer};
use crate::{
    graph::{Id, MEM, Step, exception::Dispatch},
    infer::lookup::LookupPlan,
    structure::projected,
};

struct Release<'g> {
    lookup: &'g [Step],
    rx: u32,
    slot: u32,
    pending: u32,
    guarded: bool,
    check: u64,
}

struct Exit<'g> {
    release: Release<'g>,
    resource: Id,
    held: Id,
    clear: usize,
    last: usize,
    check: usize,
    done: usize,
    rethrow: usize,
}

// A private interface lookup already has a verified call target and
// internal edges. It must be self-contained at the exceptional entry:
// no result, stack spill or volatile input from the protected operation.
fn inputs(
    g: &Graph,
    ops: &[Step],
    head: usize,
    join: usize,
    pending: u32,
) -> Option<(u32, u32, Id)> {
    let [klass, interface, ..] = ops else {
        return None;
    };
    let reg = |s: &Step| {
        let w = s.ins.word;
        let r = (w >> 5) & 31;
        (w & 0xffff_fc00 == 0xf9400000 && (19..=28).contains(&r)).then_some(r)
    };
    let rx = reg(klass)?;
    let slot = reg(interface)?;
    if rx == slot || [rx, slot].contains(&pending) {
        return None;
    }
    let v = klass.read(rx as u8)?;
    let t = interface.read(slot as u8)?;
    let mut local = std::collections::HashSet::new();
    for s in ops {
        for &(r, id) in &s.outputs {
            if matches!(r, 19..=29 | 31) {
                return None;
            }
            local.insert(id);
        }
    }
    for b in &g.blocks[head + 1..=join] {
        local.extend(b.phis.iter().map(|p| p.id));
    }
    let known = |r, id| r == MEM || id == v || id == t || local.contains(&id);
    if ops
        .iter()
        .any(|s| s.inputs.iter().any(|&(r, id)| !known(r, id)))
        || g.blocks[head + 1..=join]
            .iter()
            .flat_map(|b| &b.phis)
            .any(|p| p.args.iter().any(|&(_, id)| !known(p.reg, id)))
    {
        return None;
    }
    Some((rx, slot, v))
}

impl Writer<'_> {
    fn disposable(&self, call: &Step) -> Option<Id> {
        let m = self.model;
        let id = *self.analysis.calls.get(&call.ins.pc)?;
        let method = &m.md.methods[id];
        let owner = method.declaring_type as usize;
        let ty = &m.md.types[owner];
        let image = &m.md.images[*m.image_of_type.get(owner)?];
        if !matches!(call.ins.flow, Flow::CallIndirect)
            || method.name != "Dispose"
            || !method.parameters.is_empty()
            || ty.namespace != "System"
            || ty.name != "IDisposable"
            || !matches!(
                image.name.as_str(),
                "mscorlib.dll" | "System.Private.CoreLib.dll"
            )
        {
            return None;
        }
        Some(self.analysis.root(call.read(0)?))
    }

    fn normal_release(&self, codes: &[Code]) -> Option<Exit<'_>> {
        let g = self.g;
        // The normal lookup pass has already proved the receiver, slot,
        // private fast path, slow resolver and join for this interface.
        if self.lookup.redirect.len() != 1 || !self.lookup.fallthrough.is_empty() {
            return None;
        }
        let (&head, &join) = self.lookup.redirect.iter().next()?;
        if head >= join
            || self
                .lookup
                .skip
                .iter()
                .enumerate()
                .any(|(i, &skipped)| skipped != (head < i && i < join))
        {
            return None;
        }
        let (check, guarded) = match &g.steps[g.blocks[join].ops.clone()] {
            [_, _, _] => (join + 1, true),
            [_, _, _, _] => (join, false),
            _ => return None,
        };
        let end = g.blocks.get(check)?.ops.end.checked_sub(1)?;
        let test = &g.steps[end];
        let pending = test.ins.word & 31;
        let [fail, ok] = g.blocks[check].edges[..] else {
            return None;
        };
        if !(19..=28).contains(&pending)
            || pad::cb(test.ins.word, test.ins.pc, pending, true)? != fail
            || ok != test.ins.pc + 4
            || (guarded
                && (g.blocks[join].edges != [test.ins.pc]
                    || g.blocks[check].ops.len() != 1
                    || !codes[check].body.is_empty()
                    || g.blocks[check].phis.iter().any(|p| p.reg != MEM)))
        {
            return None;
        }
        let done = *g.index.get(&ok)?;
        let rethrow = *g.index.get(&fail)?;
        let [arg, throw] = &g.steps[g.blocks[rethrow].ops.clone()] else {
            return None;
        };
        let Flow::Call(t) = throw.ins.flow else {
            return None;
        };
        if arg.ins.word != 0xaa0003e0 | pending << 16
            || self.model.helpers.get(&t)?.name != pad::RETHROW
            || g.blocks[rethrow].preds != [check]
            || !g.blocks[rethrow].edges.is_empty()
            || g.blocks[done].preds != [check]
            || !g.blocks[done].phis.is_empty()
            || !g.blocks[done].edges.is_empty()
            || !codes[done].exit.as_deref()?.starts_with("return")
        {
            return None;
        }
        let at = g.blocks[head].ops.end.checked_sub(4)?;
        let lookup = g.steps.get(at..end)?;
        if at < g.blocks[head].ops.start
            || lookup.len() > 48
            || lookup
                .iter()
                .enumerate()
                .any(|(i, s)| s.ins.pc + 4 * (lookup.len() - i) as u64 != test.ins.pc)
        {
            return None;
        }
        let root = self.disposable(lookup.last()?)?;
        let (rx, slot, held) = inputs(g, lookup, head, join, pending)?;
        let receiver = &self.values[root as usize];
        if root != self.analysis.root(held)
            || !receiver.starts_with("__")
            || !receiver
                .bytes()
                .all(|b| b.is_ascii_alphanumeric() || b == b'_')
            || codes[join].body != [format!("{receiver}.Dispose();")]
        {
            return None;
        }
        let mut clear = at.checked_sub(1)?;
        if guarded {
            let guard = &g.steps[clear].ins;
            if pad::cb(guard.word, guard.pc, rx, false)? != test.ins.pc
                || guard.pc + 4 != lookup[0].ins.pc
                || g.blocks[head].ops.start != at
                || !codes[head].body.is_empty()
            {
                return None;
            }
            clear = clear.checked_sub(1)?;
        }
        if g.steps[clear].ins.word != 0xaa1f03e0 | pending
            || g.steps[clear].written(pending as u8)? != test.read(pending as u8)?
        {
            return None;
        }
        let release = Release {
            lookup,
            rx,
            slot,
            pending,
            guarded,
            check: test.ins.pc,
        };
        let last = head.checked_sub(usize::from(guarded))?;
        if done <= check || rethrow <= check || clear < g.blocks[last].ops.start {
            return None;
        }
        Some(Exit {
            release,
            resource: root,
            held,
            clear,
            last,
            check,
            done,
            rethrow,
        })
    }

    pub(super) fn resource_body(
        &self,
        bytes: &[u8],
        eh: &ExceptionGraph,
        d: &Dispatch,
        codes: &[Code],
        edge_values: &EdgeValues,
    ) -> Option<String> {
        let g = self.g;
        let ExceptionGraph::Decoded { sites, edges, .. } = eh else {
            return None;
        };
        let Exit {
            release,
            resource: root,
            held,
            clear,
            last,
            check,
            done,
            rethrow,
        } = self.normal_release(codes)?;
        let (rx, slot) = (release.rx, release.slot);
        let receiver = &self.values[root as usize];
        let code = Detached::new(g.steps.first()?.ins.pc, bytes, g);
        release.exceptional(
            &Wrapper {
                model: self.model,
                code: &code,
                sites,
            },
            d,
        )?;

        // The protected lifetime begins *after* the factory call or the
        // constructor of a freshly allocated object. A throwing constructor
        // must not dispose an incompletely initialized receiver.
        let save = g.steps[..clear]
            .iter()
            .position(|s| s.written(rx as u8) == Some(held))?;
        let start = g.blocks.partition_point(|b| b.ops.end <= save);
        let mut begin = save + 1;
        if g.steps[save].ins.word != 0xaa0003e0 | rx
            || g.steps[save].read(0)? != root
            || !g.steps[g.blocks[start].ops.start..save]
                .iter()
                .any(|s| matches!(s.ins.flow, Flow::Call(_)) && s.written(0) == Some(root))
        {
            return None;
        }
        if let Flow::Call(t) = g.steps[begin].ins.flow
            && self
                .model
                .unique(t)
                .is_some_and(|id| self.model.md.methods[id].name == ".ctor")
            && g.steps[begin].read(0) == Some(root)
        {
            begin += 1;
        }
        // The receiver is a materialized SSA local. This final emission
        // check locates the proven acquisition within a shared block.
        let after = format!("{receiver} = ");
        let split = 1 + codes[start]
            .body
            .iter()
            .position(|s| s.starts_with(&after))?;
        if start > last || begin >= clear {
            return None;
        }
        let (body, null) = protected(g, codes, start, last, split, receiver, &release)?;
        let fault = null.map(|n| g.blocks[n].ops.start);
        if !covered(g, begin..clear, fault, edges, rx, slot) {
            return None;
        }
        // All remaining references to the private subgraph must be
        // internal. No phi copies or side entries may cross the try.
        let mut plan = LookupPlan {
            skip: vec![false; g.blocks.len()],
            ..Default::default()
        };
        plan.skip[start + 1..=check].fill(true);
        plan.skip[rethrow] = true;
        if let Some(n) = null {
            plan.skip[n] = true;
        }
        if plan.skip[done]
            || plan.skip[start]
            || plan.skip[0]
            || g.blocks.iter().enumerate().any(|(i, b)| {
                // The lookup and null fault are private. Neither a side
                // entry nor an outgoing copy can survive the projection.
                if plan.skip[i] {
                    b.preds.iter().any(|&p| p != start && !plan.skip[p])
                        || b.edges.iter().any(|t| {
                            g.index
                                .get(t)
                                .is_none_or(|&j| !plan.skip[j] && !(i == check && j == done))
                        })
                } else {
                    i != done && b.preds.iter().any(|&p| plan.skip[p])
                }
            })
        {
            return None;
        }
        plan.redirect.insert(start, done);
        let mut outer = codes.to_vec();
        let c = &mut outer[start];
        c.condition = None;
        c.body.truncate(split);
        c.body.extend(["try".into(), "{".into()]);
        c.body.extend(body.into_iter().map(|s| format!("    {s}")));
        c.body.extend([
            "}".into(),
            "finally".into(),
            "{".into(),
            format!("    ((global::System.IDisposable)(object){receiver})?.Dispose();"),
            "}".into(),
        ]);
        Some(projected(g, outer, &self.values, &plan, edge_values))
    }
}

// Every call inside must have a local handler, and every exceptional
// transfer must be included. The two saved aliases cannot change even
// along a path with no further calls before the normal release.
fn covered(
    g: &Graph,
    region: std::ops::Range<usize>,
    fault: Option<usize>,
    edges: &[crate::graph::exception::ExceptionEdge],
    rx: u32,
    slot: u32,
) -> bool {
    let mut calls = edges.iter();
    for i in region.chain(fault) {
        let s = &g.steps[i];
        if s.written(rx as u8).is_some() || s.written(slot as u8).is_some() {
            return false;
        }
        if matches!(s.ins.flow, Flow::Call(_) | Flow::CallIndirect)
            && calls.next().map(|e| e.call) != Some(s.ins.pc)
        {
            return false;
        }
    }
    calls.next().is_none()
}

// Project a single forward path, including an optional null fault and
// existing verified class-initialization diamonds. Reject all other
// branches and all observable phi copies.
fn protected(
    g: &Graph,
    codes: &[Code],
    start: usize,
    last: usize,
    split: usize,
    receiver: &str,
    r: &Release<'_>,
) -> Option<(Vec<String>, Option<usize>)> {
    let mut body = vec![];
    let mut null = None;
    for i in start..=last {
        let b = &g.blocks[i];
        let c = &codes[i];
        if (i != start && b.phis.iter().any(|p| p.reg != MEM))
            || (i == start && c.class_guard)
            || c.exit.is_some()
            || !c.external.is_empty()
            || c.metadata_guard
            || b.switch.is_some()
            || c.switch.is_some()
        {
            return None;
        }
        body.extend(
            c.body
                .iter()
                .skip(if i == start { split } else { 0 })
                .cloned(),
        );
        if i == last && !r.guarded {
            break;
        }
        let next = g.blocks.get(i + 1)?.start;
        if c.class_guard && i != start && i + 2 <= last && b.edges == [g.blocks[i + 2].start, next]
        {
            continue;
        }
        if b.edges == [next] && i != last {
            continue;
        }
        let [target, fall] = b.edges[..] else {
            return None;
        };
        let s = &g.steps[b.ops.end - 1].ins;
        if fall != next
            || pad::cb(s.word, s.pc, r.rx, false)? != target
            || c.condition.as_deref()? != format!("{receiver} is null")
        {
            return None;
        }
        if i == last {
            if target != r.check {
                return None;
            }
            break;
        }
        let n = *g.index.get(&target)?;
        let fault = &g.blocks[n];
        if null.replace(n).is_some()
            || fault.preds != [i]
            || fault.ops.len() != 1
            || !fault.edges.is_empty()
            || !codes[n].body.is_empty()
            || codes[n].exit.as_deref()? != "throw new System.NullReferenceException();"
        {
            return None;
        }
        body.push(format!(
            "if ({receiver} is null) {}",
            codes[n].exit.as_deref()?
        ));
    }
    (!body.is_empty() && (r.guarded || null.is_some())).then_some((body, null))
}
