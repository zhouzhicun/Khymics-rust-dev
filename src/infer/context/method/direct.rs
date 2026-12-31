//! Hidden MethodInfo arguments loaded from a class context at a direct
//! call. A VAR may move the last argument from X to S/D on instantiation.
//! The open signature can then mistake the hidden pointer for the value.
use super::*;
use crate::graph::V0;
use crate::guard::class::pointer;

struct Chain {
    base: Id,
    slot: u32,
    reads: [Id; 3],
}

// No following clobber, intervening store or other use of an intermediate
// pointer. The last load can have one use in the open argument list.
fn chain(prior: &[Step], call: &Step, hidden: u8, uses: &[u32]) -> Option<Chain> {
    let mut steps = prior.iter().rev();
    let last = steps.find(|s| s.written(hidden).is_some())?;
    let (method, table, offset) = pointer(last)?;
    let bytes = u32::try_from(offset).ok()?;
    let mem = last.read(MEM)?;
    if !bytes.is_multiple_of(8)
        || last.written(hidden) != Some(method)
        || call.read(MEM).is_some_and(|id| id != mem)
        || uses[method as usize] != u32::from(call.read(hidden) == Some(method))
    {
        return None;
    }
    let mut back = |wanted, delta| {
        let load = steps.find(|s| s.outputs.iter().any(|&(_, v)| v == wanted))?;
        let (id, base, off) = pointer(load)?;
        (id == wanted && off == delta && uses[id as usize] == 1 && load.read(MEM) == Some(mem))
            .then_some(base)
    };
    let class = back(table, 192)?;
    let base = back(class, 32)?;
    Some(Chain {
        base,
        slot: bytes / 8,
        reads: [class, table, method],
    })
}

// A missing FP input must have an explicit local scalar definition. No
// reaching into a previous block, vector lane or unknown call clobber.
fn float_inputs(prior: &[Step], bits: u8, count: u8) -> Option<Vec<(u8, Id)>> {
    if !matches!(bits, 32 | 64) || !(1..=4).contains(&count) {
        return None;
    }
    let p = if bits == 32 { 's' } else { 'd' };
    (V0..V0 + count)
        .map(|r| {
            let step = prior.iter().rev().find(|s| s.written(r).is_some())?;
            let dst = step.ins.operands.first()?;
            if !dst.starts_with(p)
                || reg(dst) != Some(r)
                || !matches!(step.ins.op, Op::Float | Op::Copy | Op::Load)
            {
                return None;
            }
            Some((r, step.written(r)?))
        })
        .collect()
}

impl Analysis {
    pub(in crate::infer) fn direct_context(
        &mut self,
        m: &Model<'_>,
        call: &mut Step,
        prior: &[Step],
        f: &Facts,
        uses: &mut [u32],
    ) -> bool {
        let target = match call.ins.flow {
            Flow::Call(t) | Flow::Jump(t) => t,
            _ => return false,
        };
        let Some(mid) = m.unique(target) else {
            return false;
        };
        let open = &m.md.methods[mid];
        let n = open.parameters.len();
        if !(1..=6).contains(&n)
            || open.flags & 0x450 != 0
            || open.generic_container != -1
            || m.typedef(open.declaring_type).generic_container < 0
            || !matches!(m.md.version, 29 | 31 | 39)
            || m.helpers.contains_key(&target)
            || self.specialized.contains_key(&call.ins.pc)
            || self.calls.get(&call.ins.pc).is_some_and(|&id| id != mid)
            || !m
                .info(open.parameters[n - 1].type_index as u32)
                .is_some_and(|t| t.kind == 0x13 && !t.by_ref)
            || m.result_mask(open) != 0
            || m.param_mask(open) != (1u128 << (n + 1)) - 1
            || (0..=n as u8).any(|r| call.read(r).is_none())
        {
            return false;
        }
        let Some(receiver) = call.read(0).and_then(|v| self.ty(self.root(v))) else {
            return false;
        };
        let prior = &prior[prior.len().saturating_sub(24)..];
        let start = prior
            .iter()
            .rposition(|s| {
                s.ins.flow != Flow::Next || s.ins.op == Op::Opaque || s.written(MEM).is_some()
            })
            .map_or(0, |i| i + 1);
        let prior = &prior[start..];
        let resolve = |hidden| {
            let c = chain(prior, call, hidden, uses)?;
            if !f.fixed_specs.contains(&c.base) || uses[c.base as usize] != 1 {
                return None;
            }
            let owner = *f.methods.get(&c.base)?;
            let spec = *f.specs.get(&c.base)?;
            let (id, closed) = signature(m, receiver, owner, spec, c.slot)?;
            if id != mid
                || closed.parameters.len() != n
                || (0..hidden).any(|r| {
                    call.read(r)
                        .is_none_or(|id| id == c.base || c.reads.contains(&id))
                })
            {
                return None;
            }
            let mask = m.param_mask(&closed);
            let extra = if hidden as usize == n + 1 {
                if mask != m.param_mask(open) || call.read(hidden).is_some() {
                    return None;
                }
                Vec::new()
            } else {
                // Only the final parameter changes register bank.
                let last = closed.parameters.last()?.type_index;
                let (bits, count) = match m.info(last as u32)?.kind {
                    12 => (32, 1),
                    13 => (64, 1),
                    _ => m.hfa(last)?,
                };
                if mask != ((1u128 << n) - 1) | (((1u128 << count) - 1) << V0)
                    || call.read(hidden) != Some(c.reads[2])
                    || m.abi_inputs(&closed).last()?.0 != V0
                    || (V0..V0 + count).any(|r| call.read(r).is_some())
                {
                    return None;
                }
                float_inputs(prior, bits, count)?
            };
            let same_reference = reference(m, m.info(closed.parameters.last()?.type_index as u32)?);
            Some((c, closed, extra, same_reference))
        };
        let Some((c, closed, extra, same_reference)) =
            resolve(n as u8 + 1).or_else(|| resolve(n as u8))
        else {
            return false;
        };
        if !extra.is_empty() {
            call.inputs.retain(|&(r, _)| r != n as u8);
            uses[c.reads[2] as usize] -= 1;
            for (r, v) in extra {
                call.inputs.push((r, v));
                uses[v as usize] += 1;
            }
        }
        self.context_reads.push(c.base);
        self.context_reads.extend(c.reads);
        // Reference substitution preserves both the physical inputs
        // and the managed expression. Keep the existing call binding.
        if !same_reference {
            self.specialized
                .insert(call.ins.pc, (closed, String::new()));
        }
        true
    }
}
