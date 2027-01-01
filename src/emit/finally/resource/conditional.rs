//! Optional release of a managed receiver, e.g. a non-generic enumerator.
//! The input register and the result of "as IDisposable" are distinct SSA
//! definitions. Only the input is live at the exceptional entries.
mod detached;
mod region;
use super::{
    Code, Detached, Dispatch, EdgeValues, ExceptionGraph, Flow, Step, Wrapper, Writer, pad,
};
use crate::{
    graph::{Id, MEM},
    helpers::{destination, page, unwind_resume},
};

struct Release<'g> {
    rx: u32,
    pending: u32,
    slot: u32,
    // None means a nonvolatile slot pointer held for the entire try.
    slot_address: Option<u64>,
    cast: u64,
    resume: u64,
    // The normal lookup excluding the receiver/class/slot preamble.
    lookup: &'g [Step],
    trigger: u64,
}

struct Lifetime {
    from: usize,
    to: usize,
    check: usize,
    fail: usize,
    done: usize,
    resource: Id,
}

// Materialized metadata references may use different scratch registers
// and relocations in the copy. Compare the two effective addresses.
fn metadata(pc: u64, base: u32, load: u32) -> Option<(u32, u64)> {
    let reg = base & 31;
    if !(19..=28).contains(&reg)
        || base & 0x9f000000 != 0x90000000
        || load & 0xffc003ff != 0xf9400000 | reg << 5 | reg
    {
        return None;
    }
    Some((
        reg,
        page(pc, base)?.checked_add(u64::from(load >> 10 & 4095) * 8)?,
    ))
}

impl Writer<'_> {
    fn release_at(
        &self,
        head: usize,
        join: usize,
        codes: &[Code],
    ) -> Option<(Lifetime, Release<'_>)> {
        let g = self.g;
        let to = head.checked_sub(1)?;
        let check = join + 1;
        let test = g.blocks.get(check)?;
        let [pending_test] = &g.steps[test.ops.clone()] else {
            return None;
        };
        let pending = pending_test.ins.word & 31;
        let [bad, ok] = test.edges[..] else {
            return None;
        };
        if !(19..=28).contains(&pending)
            || pad::cb(pending_test.ins.word, test.start, pending, true)? != bad
            || ok != test.start + 4
            || test.phis.iter().any(|phi| phi.reg != MEM)
            || !codes[check].body.is_empty()
            || g.blocks[join].edges != [test.start]
        {
            return None;
        }
        let fail = *g.index.get(&bad)?;
        let done = *g.index.get(&ok)?;
        let [arg, rethrow] = &g.steps[g.blocks[fail].ops.clone()] else {
            return None;
        };
        let Flow::Call(t) = rethrow.ins.flow else {
            return None;
        };
        if arg.ins.word != 0xaa0003e0 | pending << 16
            || self.model.helpers.get(&t)?.name != pad::RETHROW
            || g.blocks[fail].preds != [check]
            || !g.blocks[fail].edges.is_empty()
            || fail <= check
            || done != check + 1
            || g.blocks[done].phis.iter().any(|p| p.reg != MEM)
            || g.blocks[to].edges != [test.start, g.blocks[head].start]
        {
            return None;
        }
        let [clear, setup @ .., isinst, guard] = &g.steps[g.blocks[to].ops.clone()] else {
            return None;
        };
        let Flow::Call(cast) = isinst.ins.flow else {
            return None;
        };
        if clear.ins.word != 0xaa1f03e0 | pending
            || self.model.helpers.get(&cast)?.name != "il2cpp_codegen_isinst"
            || pad::cb(guard.ins.word, guard.ins.pc, 0, false)? != test.start
        {
            return None;
        }
        let (slot_address, slot, send) = match setup {
            [adrp, ldr, send, target] => {
                let (slot, address) = metadata(adrp.ins.pc, adrp.ins.word, ldr.ins.word)?;
                if target.ins.word != 0xf9400001 | slot << 5 {
                    return None;
                }
                (Some(address), slot, send)
            }
            [target, send] => {
                let slot = target.ins.word >> 5 & 31;
                if !(19..=28).contains(&slot) || target.ins.word != 0xf9400001 | slot << 5 {
                    return None;
                }
                (None, slot, send)
            }
            _ => return None,
        };
        let rx = send.ins.word >> 16 & 31;
        if !(19..=28).contains(&rx)
            || [pending, slot].contains(&rx)
            || pending == slot
            || send.ins.word != 0xaa0003e0 | rx << 16
        {
            return None;
        }
        let held = send.read(rx as u8)?;
        let resource = self.analysis.root(held);
        let receiver = &self.values[resource as usize];
        let result = isinst.written(0)?;
        let disposable = &self.values[result as usize];
        let [class, interface, save, lookup @ ..] = g
            .steps
            .get(g.blocks[head].ops.start..g.blocks[join].ops.end)?
        else {
            return None;
        };
        let method = lookup.last()?;
        let ty = self.analysis.class(isinst.read(1)?)?;
        let owner = self.model.md.methods[*self.analysis.calls.get(&method.ins.pc)?].declaring_type;
        if self.disposable(method)? != result
            || self.model.info(ty as u32)?.definition != Some(owner)
            || class.ins.word != 0xf9400008
            || interface.ins.word != 0xf9400001 | slot << 5
            || save.ins.word != 0xaa0003e0 | rx
            || method.ins.pc + 4 != test.start
            || lookup.len() > 48
            || lookup.iter().enumerate().any(|(i, s)| {
                s.ins.pc + 4 * (lookup.len() - i) as u64 != test.start
                    || s.outputs.iter().any(|&(r, _)| matches!(r, 19..=29 | 31))
            })
            || codes[join].body != [format!("{disposable}.Dispose();")]
            || codes[to].body.len() != 1
            || !codes[to].body[0].starts_with(&format!("{disposable} = ({receiver} as "))
            || codes[to].condition.as_deref() != Some(&format!("{disposable} is null"))
            || !receiver.starts_with("__")
            || !receiver
                .bytes()
                .all(|b| b.is_ascii_alphanumeric() || b == b'_')
        {
            return None;
        }
        // Acquisition and the null guard are adjacent. The null edge
        // itself is protected but acquisition failure must not dispose.
        let save_at = g.steps[..g.blocks[to].ops.start]
            .iter()
            .position(|s| s.written(rx as u8) == Some(held))?;
        let from = g.blocks.partition_point(|b| b.ops.end <= save_at);
        let b = g.blocks.get(from)?;
        let [create, keep, null] = &g.steps[save_at.checked_sub(1)?..b.ops.end] else {
            return None;
        };
        if from >= to
            || save_at <= b.ops.start
            || !matches!(create.ins.flow, Flow::Call(_) | Flow::CallIndirect)
            || create.written(0) != Some(resource)
            || keep.ins.word != 0xaa0003e0 | rx
            || pad::cb(null.ins.word, null.ins.pc, 0, false)? != *b.edges.first()?
            || codes[from].condition.as_deref() != Some(&format!("{receiver} is null"))
            || !codes[from]
                .body
                .last()?
                .starts_with(&format!("{receiver} = "))
        {
            return None;
        }
        Some((
            Lifetime {
                from,
                to,
                check,
                fail,
                done,
                resource,
            },
            Release {
                rx,
                pending,
                slot,
                slot_address,
                cast,
                resume: clear.ins.pc + 4,
                lookup,
                trigger: test.start,
            },
        ))
    }

    pub(in crate::emit::finally) fn conditional_release(
        &self,
        bytes: &[u8],
        eh: &ExceptionGraph,
        d: &Dispatch,
        codes: &[Code],
        edge_values: &EdgeValues,
    ) -> Option<String> {
        let ExceptionGraph::Decoded { sites, .. } = eh else {
            return None;
        };
        if !self.lookup.fallthrough.is_empty() {
            return None;
        }
        let mut releases = self
            .lookup
            .redirect
            .iter()
            .filter_map(|(&i, &j)| self.release_at(i, j, codes));
        let (scope, release) = releases.next()?;
        if releases.next().is_some() {
            return None;
        }
        let code = Detached::new(self.g.steps.first()?.ins.pc, bytes, self.g);
        let wrapper = Wrapper {
            model: self.model,
            code: &code,
            sites,
        };
        release.verify(&wrapper, d)?;
        scope.fold(self, codes, eh, edge_values, &release)
    }
}
