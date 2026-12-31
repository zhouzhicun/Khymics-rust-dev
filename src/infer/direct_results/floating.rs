// A direct call to a closed generic may put the last parameter in S0/D0
// or a homogeneous set of FP lanes. The open signature reads an X register
// there instead, incorrectly treating the hidden MethodInfo* as a value.
use super::*;
use crate::graph::V0;

struct Binding {
    hidden: u8,
    method: Id,
    inputs: Vec<(u8, Id)>,
    bits: u8,
    sig: MethodDef<'static>,
    suffix: String,
}

impl Analysis {
    // A missing FP input must have an explicit local scalar definition. No
    // reaching into a previous block, vector lane or unknown call clobber.
    pub(in crate::infer) fn float_inputs(
        prior: &[Step],
        bits: u8,
        count: u8,
    ) -> Option<Vec<(u8, Id)>> {
        if !matches!(bits, 32 | 64) || !(1..=4).contains(&count) {
            return None;
        }
        let p = if bits == 32 { 's' } else { 'd' };
        (V0..V0 + count)
            .map(|r| {
                let step = prior.iter().rev().find(|s| s.written(r).is_some())?;
                let dst = step.ins.operands.first()?;
                // MOVI Dn,#0 defines +0 in either scalar view.
                let zero = step.ins.word == 0x2f00e400 | u32::from(r - V0);
                if reg(dst) != Some(r)
                    || !(zero
                        || (dst.starts_with(p)
                            && matches!(step.ins.op, Op::Float | Op::Copy | Op::Load | Op::Select)))
                {
                    return None;
                }
                Some((r, step.written(r)?))
            })
            .collect()
    }

    fn fp_binding(
        &self,
        m: &Model<'_>,
        caller: usize,
        call: &Step,
        prior: &[Step],
        facts: &Facts,
        uses: &[u32],
    ) -> Option<Binding> {
        let target = match call.ins.flow {
            Flow::Call(t) | Flow::Jump(t) => t,
            _ => return None,
        };
        let (hidden, method) = *call.inputs.iter().rev().find(|(r, _)| *r < 8)?;
        if hidden > 6 || !facts.fixed_specs.contains(&method) || uses[method as usize] != 1 {
            return None;
        }
        let spec = *facts.specs.get(&method)?;
        let mid = *facts.methods.get(&method)?;
        let open = m.md.methods.get(mid)?;
        let last = m.info(open.parameters.last()?.type_index as u32)?;
        if !matches!(last.kind, 0x13 | 0x1e)
            || last.by_ref
            || m.helpers.contains_key(&target)
            || self.specialized.contains_key(&call.ins.pc)
            || self.calls.get(&call.ins.pc).is_some_and(|&id| id != mid)
            || m.native.method_spec(spec)? as usize != mid
            || m.unique_spec(target)? != spec
            || m.unique(target)? != mid
            || m.param_mask(open) != bit(hidden + 1) - 1
            || open.parameters.len() + usize::from(open.flags & 16 == 0) != hidden as usize + 1
            || m.abi_inputs(open).last()?.0 != hidden
            || (0..hidden).any(|r| call.read(r).is_none())
        {
            return None;
        }
        let prior = &prior[prior.len().saturating_sub(24)..];
        let start = prior
            .iter()
            .rposition(|s| s.ins.flow != Flow::Next || s.ins.op == Op::Opaque)
            .map_or(0, |i| i + 1);
        let prior = &prior[start..];
        if Self::local_definition(prior, hidden) != Some(method) {
            return None;
        }
        let (sig, suffix) = if last.kind == 0x1e {
            let (_, sig, suffix) = crate::specialize::resolve_with(m, spec, true)?;
            (sig, suffix)
        } else {
            (self.class_result(m, call, spec, mid, true)?, String::new())
        };
        // Keep the original result ABI. A void caller can discard a
        // scalar result on a tail branch, just as for an ordinary call.
        let result = m.info(sig.return_type as u32)?;
        if sig.return_type != open.return_type
            || result.by_ref
            || !crate::specialize::register_call(m, &sig)
        {
            return None;
        }
        if matches!(call.ins.flow, Flow::Jump(_)) {
            let expected = m.info(m.md.methods.get(caller)?.return_type as u32)?;
            if expected.by_ref
                || (expected.kind != 1
                    && (expected.kind, expected.data) != (result.kind, result.data))
            {
                return None;
            }
        }
        let ty = sig.parameters.last()?.type_index;
        let (bits, count) = match m.info(ty as u32)?.kind {
            12 => (32, 1),
            13 => (64, 1),
            _ => m.hfa(ty)?,
        };
        if m.param_mask(&sig) != (bit(hidden) - 1) | ((bit(count) - 1) << V0)
            || sig.parameters.len() != open.parameters.len()
            || m.abi_inputs(&sig).last()?.0 != V0
            || (V0..V0 + count).any(|r| call.read(r).is_some())
        {
            return None;
        }
        // No earlier parameter may move or split. An instantiated ref T
        // must refer to proven writable storage of exactly that type.
        for (i, (r, receiver, ty)) in m.abi_inputs(&sig).take(hidden as usize).enumerate() {
            if r as usize != i {
                return None;
            }
            let t = m.info(ty as u32)?;
            if !receiver && t.by_ref {
                self.reference_access(m, call.read(r)?, t)?;
            }
        }
        let inputs = Self::float_inputs(prior, bits, count)?;
        Some(Binding {
            hidden,
            method,
            inputs,
            bits,
            sig,
            suffix,
        })
    }

    pub(super) fn direct_fp(
        &mut self,
        m: &Model<'_>,
        caller: usize,
        call: &mut Step,
        prior: &[Step],
        facts: &Facts,
        uses: &mut [u32],
    ) -> Option<u8> {
        let b = self.fp_binding(m, caller, call, prior, facts, uses)?;
        call.inputs.retain(|&(r, _)| r != b.hidden);
        uses[b.method as usize] -= 1;
        for (reg, id) in b.inputs {
            call.inputs.push((reg, id));
            uses[id as usize] += 1;
        }
        self.specialized.insert(call.ins.pc, (b.sig, b.suffix));
        Some(b.bits)
    }
}
