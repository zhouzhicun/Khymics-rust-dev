// A direct call to a closed generic may put its last integer argument in S0/D0
// or a homogeneous set of FP lanes. The open signature reads an X register
// there instead, incorrectly treating the hidden MethodInfo* as a value.
use super::*;
use crate::graph::V0;

pub(super) struct History<'a> {
    pub local: &'a [Step],
    pub earlier: &'a [Step],
}

// A vector move has no scalar width of its own. Follow only whole V
// copies to an exact incoming scalar formal. SSA identity excludes a
// clobber or phi, including copies saved across calls in V8..V15.
fn scalar_forward(
    m: &Model<'_>,
    caller: usize,
    earlier: &[Step],
    mut r: u8,
    mut id: Id,
    bits: u8,
) -> Option<()> {
    let mut earlier = earlier.iter().rev().take(256);
    for _ in 0..8 {
        let def = earlier.find(|s| s.written(r) == Some(id))?;
        let [dst, src] = def.ins.operands.as_slice() else {
            return None;
        };
        if def.ins.mnemonic != "mov"
            || !dst.ends_with(".16b")
            || !src.ends_with(".16b")
            || reg(dst)? != r
        {
            return None;
        }
        r = reg(src)?;
        id = def.read(r)?;
        if id == Id::from(r) {
            let (_, _, ty) = m
                .abi_inputs(m.md.methods.get(caller)?)
                .find(|&(arg, _, _)| arg == r)?;
            let t = m.info(ty as u32)?;
            return (!t.by_ref && matches!((t.kind, bits), (12, 32) | (13, 64))).then_some(());
        }
    }
    None
}

fn scalar_definition(step: &Step, r: u8, bits: u8) -> Option<Id> {
    let p = if bits == 32 { 's' } else { 'd' };
    let dst = step.ins.operands.first()?;
    // LDP has two independent scalar destinations. The second is not
    // a use of the first, and an overlapping pair is unpredictable.
    if step.ins.mnemonic == "ldp" {
        let other = step.ins.operands.get(1)?;
        let (a, b) = (reg(dst)?, reg(other)?);
        if step.ins.op != Op::Load
            || a == b
            || (r != a && r != b)
            || !dst.starts_with(p)
            || !other.starts_with(p)
            || crate::stack::layout(&step.ins)? != (i64::from(bits) / 8, 2)
        {
            return None;
        }
        return step.written(r);
    }
    // MOVI Dn,#0 defines +0 in either scalar view.
    let zero = step.ins.word == 0x2f00e400 | u32::from(r - V0);
    if reg(dst) != Some(r)
        || !(zero
            || (dst.starts_with(p)
                && matches!(step.ins.op, Op::Float | Op::Copy | Op::Load | Op::Select)))
    {
        return None;
    }
    step.written(r)
}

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
        (V0..V0 + count)
            .map(|r| {
                let step = prior.iter().rev().find(|s| s.written(r).is_some())?;
                Some((r, scalar_definition(step, r, bits)?))
            })
            .collect()
    }

    fn fp_binding(
        &self,
        m: &Model<'_>,
        caller: usize,
        call: &Step,
        history: History<'_>,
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
        // X(hidden) is the final open integer argument. A following
        // scalar suffix uses V0.. and shifts up when that argument closes
        // to a float. An earlier HFA or stack argument is not this ABI.
        let index = (hidden as usize).checked_sub(usize::from(open.flags & 16 == 0))?;
        let last = m.info(open.parameters.get(index)?.type_index as u32)?;
        let trailing = u8::try_from(open.parameters.len().checked_sub(index + 1)?).ok()?;
        if !matches!(last.kind, 0x13 | 0x1e)
            || last.by_ref
            || m.helpers.contains_key(&target)
            || self.specialized.contains_key(&call.ins.pc)
            || self.calls.get(&call.ins.pc).is_some_and(|&id| id != mid)
            || m.native.method_spec(spec)? as usize != mid
            || m.unique_spec(target)? != spec
            || m.unique(target)? != mid
            || trailing >= 8
            || m.param_mask(open) != (bit(hidden + 1) - 1) | ((bit(trailing) - 1) << V0)
            || m.abi_inputs(open).nth(hidden as usize)?.0 != hidden
            || (0..hidden).any(|r| call.read(r).is_none())
        {
            return None;
        }
        let prior = history.local;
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
        let ty = sig.parameters.get(index)?.type_index;
        let (bits, count) = match m.info(ty as u32)?.kind {
            12 => (32, 1),
            13 => (64, 1),
            _ => m.hfa(ty)?,
        };
        // Existing readers must keep the same scalar view. Do not
        // reinterpret S as D, split an aggregate or spill onto the stack.
        let lanes = trailing + count;
        if lanes > 8
            || m.param_mask(&sig) != (bit(hidden) - 1) | ((bit(lanes) - 1) << V0)
            || sig.parameters.len() != open.parameters.len()
            || m.abi_inputs(&sig).nth(hidden as usize)?.0 != V0
            || open.parameters[index + 1..].iter().any(|p| {
                !m.info(p.type_index as u32)
                    .is_some_and(|t| !t.by_ref && matches!((t.kind, bits), (12, 32) | (13, 64)))
            })
            || (V0..V0 + trailing).any(|r| call.read(r).is_none())
            || (V0 + trailing..V0 + lanes).any(|r| call.read(r).is_some())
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
        let mut inputs = Vec::with_capacity(count as usize);
        for r in V0 + trailing..V0 + lanes {
            let def = prior.iter().rev().find(|s| s.written(r).is_some())?;
            let id = def.written(r)?;
            if scalar_definition(def, r, bits).is_none() {
                scalar_forward(m, caller, history.earlier, r, id, bits)?;
            }
            inputs.push((r, id));
        }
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
        history: History<'_>,
        facts: &Facts,
        uses: &mut [u32],
    ) -> Option<(u8, u8)> {
        let b = self.fp_binding(m, caller, call, history, facts, uses)?;
        let start = b.inputs.first()?.0;
        call.inputs.retain(|&(r, _)| r != b.hidden);
        uses[b.method as usize] -= 1;
        for (reg, id) in b.inputs {
            call.inputs.push((reg, id));
            uses[id as usize] += 1;
        }
        self.specialized.insert(call.ins.pc, (b.sig, b.suffix));
        Some((b.bits, start))
    }
}

#[test]
fn paired_scalar_definitions_are_width_and_destination_specific() {
    let observes = |word, bits, r| {
        let bytes = [word, 0xd65f03c0u32]
            .into_iter()
            .flat_map(u32::to_le_bytes)
            .collect::<Vec<_>>();
        let g = Graph::build(0x1000, &bytes, |_| 0, 0).unwrap();
        let def = &g.steps[0];
        let actual = scalar_definition(def, r, bits);
        if actual.is_some() {
            assert_eq!(actual, def.written(r));
        }
        actual.is_some()
    };
    for (opcode, bits) in [(0x2d400500, 32), (0x6d400500, 64)] {
        // ldp s0,s1 or d0,d1,[x8]
        assert!(observes(opcode, bits, V0));
        assert!(observes(opcode, bits, V0 + 1));
        assert!(!observes(opcode, 96 - bits, V0 + 1));
        assert!(!observes(opcode, bits, V0 + 2));
        assert!(!observes(opcode & !0x400, bits, V0)); // overlapping destinations
        assert!(!observes(opcode & !0x0040_0000, bits, V0 + 1)); // STP reads its operands
    }
}
