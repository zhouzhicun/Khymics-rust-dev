//! Translate the ABI and nonescaping frame analysis to semantic effects.
//! For a fixed frame, register-only calls have no implicit stack input.
//! Explicit addresses still require an exact extent and direction.
use super::*;
use crate::semantic::memory::{Address, CallMemory, Versions};

impl Scan {
    // SP changes do not define MEM. A pop followed by a later allocation
    // of the same bytes is a different lifetime, even without a store.
    pub(super) fn stable_frame(&self, g: &Graph) -> Option<i64> {
        let sp = self.call_sp?;
        if sp >= 0
            || sp % 16 != 0
            || self.pops.iter().any(|(s, _)| {
                !terminal(g, s.block)
                    || g.steps[s.i + 1..g.blocks[s.block].ops.end]
                        .iter()
                        .any(|step| matches!(step.ins.flow, Flow::Call(_) | Flow::CallIndirect))
            })
        {
            return None;
        }
        Some(sp)
    }

    pub(super) fn frame_calls(
        &self,
        g: &Graph,
        m: &Model<'_>,
        a: &Analysis,
        facts: Option<&crate::usage::Facts>,
    ) -> Option<HashMap<usize, CallMemory>> {
        if self.invalid
            || self.indexed
            || !self.pointer_slots.is_empty()
            || self.arguments.len() > 512
            || self.unbounded.len() > 1024
        {
            return None;
        }
        let sp = self.stable_frame(g)?;
        let range = |offset: i64, width: i64| {
            let p = Address::frame(offset).lane(width, 0)?;
            (offset >= sp && p.end <= 0).then_some(p)
        };
        // stack_arg_end is a method-wide upper bound. Unknown indirect
        // signatures are only admitted after proving their register layout.
        let mut effects = HashMap::<usize, CallMemory>::new();
        for &i in &self.unbounded {
            let n = boxing::outgoing_limit(g, i, m, a)
                .or_else(|| footprint::window(m, a, &g.steps[i]))?;
            if n > 0 {
                effects.insert(i, CallMemory::default().clobber(range(sp, n)?));
            }
        }
        for &(site, offset) in &self.arguments {
            let s = &g.steps[site.i];
            let bytes = unwind::argument_bytes(g, m, site)
                .or_else(|| unwind::managed_bytes(g, m, a, facts?, site))
                .or_else(|| {
                    (!a.specialized.contains_key(&s.ins.pc))
                        .then(|| footprint::record(m, s, site))
                        .flatten()
                })?;
            let place = range(offset, bytes)?;
            let effect = effects.entry(site.i).or_default();
            let previous = std::mem::take(effect);
            *effect = if site.n == 1
                && matches!(s.ins.flow,Flow::Call(pc) if m.helpers.get(&pc).is_some_and(|h|h.name=="il2cpp_value_box" && h.args==2 && h.returns))
            {
                previous.read(place)
            } else {
                previous.clobber(place)
            };
        }
        if let Some(end) = self.outgoing_end {
            let window = range(sp, end.checked_sub(sp)?)?;
            for (i, s) in g.steps.iter().enumerate() {
                if matches!(s.ins.flow, Flow::Call(_) | Flow::CallIndirect) {
                    let e = effects.entry(i).or_default();
                    *e = std::mem::take(e).clobber(window);
                }
            }
        }
        Some(effects)
    }
    pub(super) fn versions<'g>(
        &self,
        g: &'g Graph,
        plan: &Plan,
        m: &Model<'_>,
        a: &Analysis,
        facts: &crate::usage::Facts,
    ) -> Versions<'g> {
        let mut effects = self.frame_calls(g, m, a, Some(facts));
        Versions::build(
            g,
            |s| Some(Address::frame(*plan.get(&s.ins.pc)?)),
            |i, _| Some(effects.as_mut()?.remove(&i).unwrap_or_default()),
        )
    }
}
