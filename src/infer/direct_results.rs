//! A shared generic implementation address identifies the method definition,
//! not its type arguments. A local load of the corresponding MethodInfo in
//! the trailing integer register can supply that missing evidence.
mod floating;
use super::*;
use crate::{graph::bit, metadata::MethodDef};

struct PairSignature {
    extra: Option<(u8, Id)>,
    owner: Option<i32>,
    signature: MethodDef<'static>,
    suffix: String,
}

pub(super) fn fp_result_matches(
    m: &Model<'_>,
    g: &Graph,
    call: &Step,
    sig: &MethodDef<'_>,
    widths: &std::collections::HashMap<Id, u8>,
) -> bool {
    use crate::graph::V0;
    let bits = match m.info(sig.return_type as u32).map(|t| t.kind) {
        Some(12) => 32,
        Some(13) => 64,
        _ => match m.hfa(sig.return_type) {
            Some((bits, _)) => bits,
            None => return false,
        },
    };
    let mask = m.result_mask(sig);
    let mut live = false;
    for &(r, id) in &call.outputs {
        if g.uses[id as usize] == 0 || r > 1 && !(V0..V0 + 8).contains(&r) {
            continue;
        }
        if mask & bit(r) == 0 || widths.get(&id) != Some(&bits) {
            return false;
        }
        live = true;
    }
    live
}

impl Analysis {
    pub(crate) fn local_method_spec(
        &self,
        steps: &[Step],
        hidden: u8,
        facts: &Facts,
    ) -> Option<u32> {
        let id = Self::local_definition(steps, hidden)?;
        facts.specs.get(&self.root(id)).copied()
    }

    pub(super) fn local_definition(steps: &[Step], reg: u8) -> Option<Id> {
        if reg >= 8 {
            return None;
        }
        // The managed call mask omits MethodInfo. Use only an actual local
        // definition. No scan past a call, unknown instruction or block edge.
        for prior in steps.iter().rev().take(24) {
            if prior.ins.flow != Flow::Next || prior.ins.op == Op::Opaque {
                return None;
            }
            if let Some(id) = prior.written(reg) {
                return Some(id);
            }
        }
        None
    }

    pub(crate) fn class_result(
        &self,
        m: &Model<'_>,
        call: &Step,
        spec: u32,
        mid: usize,
        wrappers: bool,
    ) -> Option<MethodDef<'static>> {
        Self::class_result_on(m, self.ty(call.read(0)?)?, spec, mid, wrappers)
    }

    fn class_result_on(
        m: &Model<'_>,
        ty: i32,
        spec: u32,
        mid: usize,
        wrappers: bool,
    ) -> Option<MethodDef<'static>> {
        let f = m.md.methods.get(mid)?;
        let receiver = m.info(ty as u32)?;
        let d = m.md.types.get(f.declaring_type as usize)?;
        let c = m.md.generic_containers.get(d.generic_container as usize)?;
        if f.flags & 16 != 0
            || receiver.definition != Some(f.declaring_type)
            || !reference(m, receiver)
            || !(1..=32).contains(&c.parameter_count)
            || m.native.class_arguments(receiver, c.parameter_count)?
                != m.native.owner_arguments(spec, c.parameter_count)?
        {
            return None;
        }
        let args = crate::layout::arguments(m, receiver, d)?;
        crate::specialize::class_call_with(m, ty, mid, &args, wrappers)
    }

    // A non-generic derived class can inherit a closed generic base.
    // Stop at the first constructed type. Walking past it would require
    // substituting a new set of type arguments at every level.
    fn inherited_fp(
        m: &Model<'_>,
        mut ty: i32,
        spec: u32,
        mid: usize,
    ) -> Option<MethodDef<'static>> {
        for _ in 0..16 {
            let t = m.info(ty as u32)?;
            let d = m.md.types.get(t.definition? as usize)?;
            if t.by_ref
                || t.kind != 0x12
                || d.generic_container >= 0
                || d.bitfield & 1 != 0
                || d.flags & 0x20 != 0
            {
                return None;
            }
            ty = d.parent_type;
            if m.info(ty as u32)?.kind == 0x15 {
                let f = Self::class_result_on(m, ty, spec, mid, true)?;
                return (m.result_mask(&f) & bit(crate::graph::V0) != 0).then_some(f);
            }
        }
        None
    }

    // Seeing two words is insufficient: x1 can be the undefined clobber
    // of a call with a scalar result. Accept full-width copies only from
    // one known incoming aggregate or one proven earlier return.
    fn forwarded(
        &self,
        m: &Model<'_>,
        caller: usize,
        prior: &[Step],
        lo: Id,
        hi: Id,
    ) -> Option<i32> {
        let (lo, hi) = (self.root(lo), self.root(hi));
        if lo < 7 && hi == lo + 1 {
            return m
                .abi_inputs(&m.md.methods[caller])
                .find_map(|(r, receiver, ty)| (Id::from(r) == lo && !receiver).then_some(ty));
        }
        let src = prior.iter().rev().take(128).find(|s| {
            matches!(s.ins.flow, Flow::Call(_) | Flow::CallIndirect)
                && s.written(0) == Some(lo)
                && s.written(1) == Some(hi)
        })?;
        if let Some((sig, _)) = self.specialized.get(&src.ins.pc) {
            return Some(sig.return_type);
        }
        let id = match src.ins.flow {
            Flow::Call(pc) if !m.helpers.contains_key(&pc) => m.unique(pc)?,
            Flow::CallIndirect => *self.calls.get(&src.ins.pc)?,
            _ => return None,
        };
        Some(m.md.methods[id].return_type)
    }

    fn direct_pair(
        &self,
        m: &Model<'_>,
        caller: usize,
        earlier: &[Step],
        local_start: usize,
        step: &Step,
        facts: &Facts,
    ) -> Option<PairSignature> {
        let target = match step.ins.flow {
            Flow::Call(pc) | Flow::Jump(pc) => pc,
            _ => return None,
        };
        let mid = m.unique(target)?;
        let f = &m.md.methods[mid];
        let open = |ty: i32| {
            m.info(ty as u32).is_some_and(|t| {
                !t.by_ref
                    && (matches!(t.kind, 0x13 | 0x1e)
                        || t.kind == 0x15 && !crate::layout::closed_element(m, t))
            })
        };
        let last = f.parameters.last().is_some_and(|p| open(p.type_index));
        let result = open(f.return_type);
        if (!last && !result) || m.helpers.contains_key(&target) {
            return None;
        }
        let prior = &earlier[local_start..];
        let mask = m.param_mask(f);
        let high = (mask & 255).count_ones() as u8;
        let same = |a: i32, b: i32| {
            m.info(a as u32)
                .zip(m.info(b as u32))
                .is_some_and(|(a, b)| {
                    !a.by_ref && !b.by_ref && a.kind == b.kind && a.data == b.data
                })
        };
        let resolve = |hidden| {
            let spec = self.local_method_spec(prior, hidden, facts)?;
            if m.native.method_spec(spec)? as usize != mid {
                return None;
            }
            let (signature, suffix, owner) = if f.generic_container >= 0 {
                let (_, closed, names) = crate::specialize::resolve_with(m, spec, true)?;
                (closed, names, None)
            } else if result && f.flags & 16 != 0 {
                let (closed, owner) = crate::specialize::static_pair(m, spec)?;
                (closed, String::new(), Some(owner))
            } else {
                (
                    self.class_result(m, step, spec, mid, true).or_else(|| {
                        if !result || hidden != high || !matches!(step.ins.flow, Flow::Call(_)) {
                            return None;
                        }
                        Self::inherited_fp(m, self.ty(step.read(0)?)?, spec, mid)
                    })?,
                    String::new(),
                    None,
                )
            };
            if !crate::specialize::register_call(m, &signature)
                || !m
                    .abi_inputs(f)
                    .zip(m.abi_inputs(&signature))
                    .all(|(a, b)| a.0 == b.0)
                || (matches!(step.ins.flow, Flow::Jump(_))
                    && !same(m.md.methods[caller].return_type, signature.return_type))
            {
                return None;
            }
            Some((signature, suffix, owner))
        };
        // A closed result may occupy both words even when every input
        // remains unchanged. A tail branch can also forward an exact FP
        // scalar or HFA through v0..v3 without defining new SSA outputs.
        // Ordinary calls require separate tracking of the produced lanes.
        if result
            && let Some((signature, suffix, owner)) = resolve(high)
            && (m.result_mask(&signature) == 3
                || m.result_mask(&signature) & bit(crate::graph::V0) != 0
                    && (matches!(step.ins.flow, Flow::Jump(_))
                        || Self::local_definition(prior, high)
                            .is_some_and(|id| facts.fixed_specs.contains(&self.root(id)))))
            && m.param_mask(&signature) == mask
        {
            return Some(PairSignature {
                extra: None,
                owner,
                signature,
                suffix,
            });
        }
        if !last || !(1..7).contains(&high) || step.read(high).is_some() {
            return None;
        }
        let (signature, suffix, owner) = resolve(high + 1)?;
        if m.param_mask(&signature) != mask | bit(high)
            || m.abi_inputs(&signature).last()?.0 != high - 1
        {
            return None;
        }
        // The preceding call can itself define the pair. Never scan past
        // it or accept a clobber from a different or untyped result.
        let id = prior.iter().rev().take(24).find(|s| {
            s.ins.flow != Flow::Next || s.ins.op == Op::Opaque || s.written(high).is_some()
        })?;
        if id.ins.op == Op::Opaque {
            return None;
        }
        let id = id.written(high)?;
        let source = self.forwarded(m, caller, earlier, step.read(high - 1)?, id)?;
        m.pair_size(source)?;
        if !same(source, signature.parameters.last()?.type_index) {
            return None;
        }
        Some(PairSignature {
            extra: Some((high, id)),
            owner,
            signature,
            suffix,
        })
    }
    // An open last argument can be one register in the definition but two
    // in its instantiation. The extra register is absent from initial SSA.
    // Extend only the proven call edge, keeping all other calls unchanged.
    pub(crate) fn direct_pairs(
        &mut self,
        g: &mut Graph,
        m: &Model<'_>,
        caller: usize,
        facts: &Facts,
    ) {
        if facts.specs.is_empty() {
            return;
        }
        let mut floating = Vec::new();
        let mut fp_uses = Vec::new();
        for block in &g.blocks {
            for i in block.ops.clone() {
                let (earlier, rest) = g.steps.split_at_mut(i);
                let step = &mut rest[0];
                if matches!(step.ins.flow, Flow::Jump(pc) if g.index.contains_key(&pc)) {
                    continue;
                }
                if !facts.fixed_specs.is_empty() {
                    let prior = &earlier[block.ops.start..];
                    let history = floating::History {
                        local: prior,
                        earlier,
                    };
                    if let Some((bits, start)) =
                        self.direct_fp(m, caller, step, history, facts, &mut g.uses)
                    {
                        // The open prototype cannot describe these readers.
                        fp_uses.extend(
                            step.inputs
                                .iter()
                                .filter(|(r, _)| (start..crate::graph::V0 + 8).contains(r))
                                .map(|&(_, v)| (v, bits)),
                        );
                        continue;
                    }
                    if self.direct_context(m, step, prior, facts, &mut g.uses) {
                        continue;
                    }
                }
                let Some(PairSignature {
                    extra,
                    owner,
                    signature,
                    suffix,
                }) = self.direct_pair(m, caller, earlier, block.ops.start, step, facts)
                else {
                    continue;
                };
                if extra.is_none()
                    && matches!(step.ins.flow, Flow::Call(_))
                    && m.result_mask(&signature) & bit(crate::graph::V0) != 0
                {
                    floating.push((i, owner, signature, suffix));
                    continue;
                }
                if let Some((high, id)) = extra {
                    step.inputs.push((high, id));
                    g.uses[id as usize] += 1;
                }
                if let Some(ty) = owner {
                    self.static_owners.insert(step.ins.pc, ty);
                }
                self.specialized.insert(step.ins.pc, (signature, suffix));
            }
        }
        if floating.is_empty() {
            return;
        }
        // Demand analysis walks the graph once for all candidates. The exact
        // MethodInfo gives us the type. Every live result must agree with it,
        // including uses reached through scalar copies and phi nodes.
        let widths = crate::graph::scalar::scalar_views_with(g, m, caller, fp_uses);
        for (i, owner, signature, suffix) in floating {
            let step = &g.steps[i];
            if fp_result_matches(m, g, step, &signature, &widths) {
                if let Some(ty) = owner {
                    self.static_owners.insert(step.ins.pc, ty);
                }
                self.specialized.insert(step.ins.pc, (signature, suffix));
            }
        }
    }

    // A constructed method result such as List<T> must be known before
    // stack and enumerator recognition. Use only a registered closed type
    // and a fixed MethodInfo for the exact direct target.
    pub(super) fn constructed_results(&mut self, g: &Graph, m: &Model<'_>, facts: &Facts) {
        let candidate = |f: &MethodDef<'_>| {
            f.generic_container >= 0
                && m.info(f.return_type as u32)
                    .is_some_and(|t| matches!(t.kind, 0x15 | 0x1d) && reference(m, t))
        };
        // Usage analysis already resolved each fixed MethodSpec to a
        // MethodDef. If none can supply a wrapper, skip the entire graph.
        // A missing cache entry must still take the normal proof path.
        if !facts.fixed_specs.iter().any(|id| {
            facts
                .methods
                .get(id)
                .is_none_or(|&mid| m.md.methods.get(mid).is_some_and(candidate))
        }) {
            return;
        }
        for block in &g.blocks {
            let steps = &g.steps[block.ops.clone()];
            // The hidden argument needs a definition in this block.
            for (i, step) in steps.iter().enumerate().skip(1) {
                let Flow::Call(pc) = step.ins.flow else {
                    continue;
                };
                if !step.written(0).is_some_and(|x| g.uses[x as usize] != 0) {
                    continue;
                }
                let Some(mid) = m.unique(pc) else { continue };
                let f = &m.md.methods[mid];
                if !candidate(f) {
                    continue;
                }
                let mask = m.param_mask(f);
                let hidden = (mask & 255).count_ones() as u8;
                let Some(id) = Self::local_definition(&steps[..i], hidden) else {
                    continue;
                };
                let id = self.root(id);
                if !facts.fixed_specs.contains(&id) {
                    continue;
                }
                let Some(&spec) = facts.specs.get(&id) else {
                    continue;
                };
                if m.native.method_spec(spec) != Some(mid as u32) {
                    continue;
                }
                let Some((_, signature, suffix)) = crate::specialize::resolve_with(m, spec, true)
                    .or_else(|| crate::specialize::reference_projection(m, spec))
                else {
                    continue;
                };
                if signature.return_type != f.return_type
                    && m.param_mask(&signature) == mask
                    && m.abi_inputs(f)
                        .map(|(r, _, _)| r)
                        .eq(m.abi_inputs(&signature).map(|(r, _, _)| r))
                    && m.result_mask(&signature) == 1
                    && m.info(signature.return_type as u32)
                        .is_some_and(|t| !t.by_ref && reference(m, t))
                {
                    self.specialized.insert(step.ins.pc, (signature, suffix));
                }
            }
        }
    }

    pub(super) fn direct_results(&mut self, g: &Graph, m: &Model<'_>, facts: &Facts) {
        // A shared direct call can feed a field access without any indirect
        // call in its caller. Prove the result from the local MethodInfo.
        if facts.specs.is_empty() && facts.spec_slots.is_empty() {
            return;
        }
        let phis = std::cell::OnceCell::new();
        let mut slots = std::collections::HashMap::new();
        for block in &g.blocks {
            let steps = &g.steps[block.ops.clone()];
            for (i, step) in steps.iter().enumerate() {
                let Flow::Call(pc) = step.ins.flow else {
                    continue;
                };
                let Some(mid) = m.unique(pc) else { continue };
                let method = &m.md.methods[mid];
                let Some(ret) = m.info(method.return_type as u32) else {
                    continue;
                };
                let live = |reg| {
                    step.written(reg)
                        .is_some_and(|out| g.uses[out as usize] > 0)
                };
                if !matches!(ret.kind, 0x13 | 0x1e | 0x1d)
                    || ret.by_ref
                    || !(live(0) || ret.kind == 0x13 && live(1))
                {
                    continue;
                }
                let mask = m.param_mask(method);
                let hidden = (mask & 255).count_ones() as u8;
                let Some(arg) = Self::local_definition(&steps[..i], hidden) else {
                    continue;
                };
                let arg = self.root(arg);
                let index = if let Some(&index) = facts.specs.get(&arg) {
                    index
                } else {
                    // A loop may keep a MethodInfo slot address in a
                    // callee-saved register, including X-register copies
                    // along a back edge. Preserve the actual memory read.
                    // Do not generalize this evidence to static calls or
                    // generic methods without an independent receiver.
                    if facts.spec_slots.is_empty()
                        || ret.kind != 0x13
                        || !live(0)
                        || method.flags & 16 != 0
                        || method.generic_container != -1
                        || !method.parameters.is_empty()
                        || hidden != 1
                        || m.helpers.contains_key(&pc)
                    {
                        continue;
                    }
                    let Some(src) = steps[..i]
                        .iter()
                        .rev()
                        .take(24)
                        .find(|p| p.written(1).is_some())
                        .filter(|p| {
                            p.ins.word & 0xffff_fc1f == 0xf940_0001 && p.written(1) == Some(arg)
                        })
                        .and_then(|p| p.read(((p.ins.word >> 5) & 31) as u8))
                        .map(|v| self.root(v))
                    else {
                        continue;
                    };
                    let map = phis.get_or_init(|| {
                        g.blocks
                            .iter()
                            .flat_map(|b| &b.phis)
                            .filter(|p| p.reg < 31)
                            .map(|p| (p.id, p))
                            .collect()
                    });
                    let Some(index) = *slots.entry(src).or_insert_with(|| {
                        let slot = crate::usage::joined_value(
                            src,
                            map,
                            |v| self.root(v),
                            |v| facts.spec_slots.get(&v).copied(),
                        )?;
                        let (tag, index) =
                            crate::usage::unpack(m.native.pointer(slot)?, m.md.version)?;
                        (tag == 6).then_some(index)
                    }) else {
                        continue;
                    };
                    index
                };
                if m.native.method_spec(index).map(|n| n as usize) != Some(mid) {
                    continue;
                }
                if ret.kind == 0x1d {
                    // Prefer an exact, already constructed array TypeIndex.
                    if self.specialized.contains_key(&step.ins.pc)
                        || m.helpers.contains_key(&pc)
                        || !facts.fixed_specs.contains(&arg)
                    {
                        continue;
                    }
                    let receiver = step.read(0).and_then(|r| self.ty(r));
                    let Some((sig, suffix, element)) =
                        crate::specialize::direct_vector(m, index, receiver)
                    else {
                        continue;
                    };
                    if m.param_mask(&sig) == mask
                        && m.result_mask(&sig) == 1
                        && m.abi_inputs(method)
                            .map(|(r, _, _)| r)
                            .eq(m.abi_inputs(&sig).map(|(r, _, _)| r))
                    {
                        self.vector_results.insert(step.ins.pc, element);
                        self.specialized.insert(step.ins.pc, (sig, suffix));
                    }
                    continue;
                }
                let resolve = |wrappers| {
                    if ret.kind == 0x1e {
                        let (_, signature, suffix) =
                            crate::specialize::resolve_with(m, index, wrappers)?;
                        Some((signature, suffix))
                    } else {
                        Some((
                            self.class_result(m, step, index, mid, wrappers)?,
                            String::new(),
                        ))
                    }
                };
                // A method returning T can also take e.g. Predicate<T>.
                // Close the wrapped arguments only at a fixed, direct site.
                // ABI-compatible parameters are required individually: an
                // unchanged mask alone does not rule out a bank permutation.
                let Some((signature, suffix)) = resolve(false).or_else(|| {
                    if !facts.fixed_specs.contains(&arg) || m.helpers.contains_key(&pc) || !live(0)
                    {
                        return None;
                    }
                    let (sig, suffix) = resolve(true).or_else(|| {
                        if ret.kind != 0x1e {
                            return None;
                        }
                        let (_, sig, suffix) = crate::specialize::reference_projection(m, index)?;
                        Some((sig, suffix))
                    })?;
                    (m.result_mask(&sig) == 1
                        && reference(m, m.info(sig.return_type as u32)?)
                        && m.abi_inputs(method)
                            .map(|v| v.0)
                            .eq(m.abi_inputs(&sig).map(|v| v.0)))
                    .then_some((sig, suffix))
                }) else {
                    continue;
                };
                // The high word can be the only live result. Propagate it
                // before retrying virtual calls, using the exact same fixed
                // descriptor and register contract as direct pair emission.
                if ret.kind == 0x13
                    && live(1)
                    && m.result_mask(&signature) == 3
                    && facts.fixed_specs.contains(&arg)
                    && !m.helpers.contains_key(&pc)
                    && m.param_mask(&signature) == mask
                    && m.abi_inputs(method)
                        .map(|x| x.0)
                        .eq(m.abi_inputs(&signature).map(|x| x.0))
                {
                    self.specialized.insert(step.ins.pc, (signature, suffix));
                    continue;
                }
                if live(0)
                    && m.param_mask(&signature) == mask
                    && m.result_mask(&signature) == 1
                    && m.info(signature.return_type as u32)
                        .is_some_and(|t| reference(m, t))
                {
                    self.specialized.insert(step.ins.pc, (signature, suffix));
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        input::Inputs,
        metadata::{GenericContainer, GenericParameter},
    };

    fn fixture(method: bool, actual: u64) -> Inputs {
        let mut elf = crate::native::tests::example();
        elf[0x480..0x48b].copy_from_slice(b"Example.dll");
        let mut put = |p: usize, v: u64| elf[p..p + 8].copy_from_slice(&v.to_le_bytes());
        put(0x640, if method { 0xffff_ffff_0000_0000 } else { 0 });
        put(0x648, if method { 0 } else { 0xffff_ffff });
        put(0x670, actual);
        put(0x680, 0);
        put(0x688, 0x120000);
        put(0x690, 0x700);
        put(0x698, 0x150000);
        put(0x6a0, 0);
        put(0x6a8, if method { 0x1e0000 } else { 0x130000 });
        put(0x6b0, 0);
        put(0x6b8, 0x1c0000);
        put(0x700, 0x680);
        put(0x708, 0x720);
        put(0x720, 1);
        put(0x728, 0x730);
        put(0x730, 0x6b0);
        Inputs {
            elf,
            metadata: crate::metadata::tests::fixture(31, 4),
        }
    }

    #[test]
    fn stack_borrow_needs_matching_closed_class_and_exact_slot() {
        let borrow = |actual, spec, between, init, receiver, result, kind| {
            let mut input = fixture(false, actual);
            let mut put = |offset: usize, bits: u64| {
                input.elf[offset..offset + 8].copy_from_slice(&bits.to_le_bytes())
            };
            put(0x530, 5);
            put(0x538, 0x800);
            for (i, offset) in [0x680, 0x690, 0x6a0, 0x6b0, 0x740].into_iter().enumerate() {
                put(0x800 + 8 * i, offset);
            }
            put(0x6a8, 0x2013_0002); // out T
            put(0x748, 0x0002_0000); // bool
            put(0x6b8, kind);
            let mut m = Model::load(&input).unwrap();
            let d = &mut m.md.types[0];
            d.byval_type = 0;
            d.generic_container = 0;
            d.bitfield = 0;
            let f = &mut m.md.methods[0];
            f.generic_container = -1;
            f.parameters[0].type_index = 2;
            f.flags = 0;
            f.return_type = result;
            m.md.generic_containers = vec![GenericContainer {
                owner: 0,
                is_method: false,
                parameter_start: 0,
                parameter_count: 1,
            }];
            m.md.generic_parameters = vec![GenericParameter {
                owner: 0,
                number: 0,
                name: "T".into(),
                constraint_start: 0,
                constraint_count: 0,
                flags: 0,
            }];
            // sub sp,sp,16; str xzr,[sp,8]; add x1,sp,8; ldr x2,[x3];
            // ...; bl 0x4100; ldr x8,[sp,8]; add sp,sp,16; ret
            let bytes = [
                0xd10043ffu32,
                init,
                0x910023e1,
                0xf9400062,
                between,
                0x9400003b,
                0xf94007e8,
                0x910043ff,
                0xd65f03c0,
            ]
            .into_iter()
            .flat_map(u32::to_le_bytes)
            .collect::<Vec<_>>();
            let g = Graph::build(0x4000, &bytes, |_| 3, 1).unwrap();
            let mut facts = Facts::default();
            facts.specs.insert(g.steps[3].written(2).unwrap(), spec);
            let mut a = Analysis {
                tags: vec![Tag::Unknown; g.uses.len()],
                ..Default::default()
            };
            a.track(&g);
            a.tags[0] = Tag::Value(receiver);
            let p =
                crate::stack::Plan::build_with_facts(&g, |_| None, Some((&m, &a)), Some(&facts));
            matches!(p.action(0x4014, 1), crate::stack::Action::Borrow(_))
        };
        let nop = 0xd503201f;
        let init = 0xf90007ff;
        let reference = 0x1c0000;
        assert!(borrow(0x6b0, 0, nop, init, 1, 4, reference));
        assert!(!borrow(0x680, 0, nop, init, 1, 4, reference)); // receiver and spec disagree
        assert!(!borrow(0x6b0, 1, nop, init, 1, 4, reference)); // missing spec
        assert!(!borrow(0x6b0, 0, 0xaa1f03e2, init, 1, 4, reference)); // overwritten MethodInfo
        assert!(!borrow(0x6b0, 0, nop, 0xb9000bff, 1, 4, reference)); // partial write
        assert!(!borrow(0x6b0, 0, nop, init, 0, 4, reference)); // open receiver
        assert!(!borrow(0x6b0, 0, nop, init, 1, 3, reference)); // uncertain return
        assert!(!borrow(0x6b0, 0, nop, init, 1, 4, 0x0a0000)); // integer out
    }

    #[test]
    fn direct_float_needs_matching_entry_spec_and_local_width() {
        use crate::graph::V0;
        let site = |method, fixed, receiver, definition, branch| {
            let mut input = fixture(method, 0x6b0);
            input.elf[0x6b8..0x6c0].copy_from_slice(&0x0c0000u64.to_le_bytes());
            input.elf[0x530..0x538].copy_from_slice(&5u64.to_le_bytes());
            input.elf[0x538..0x540].copy_from_slice(&0x800u64.to_le_bytes());
            for (i, addr) in [0x680u64, 0x690, 0x6a0, 0x6b0, 0x740]
                .into_iter()
                .enumerate()
            {
                input.elf[0x800 + 8 * i..0x808 + 8 * i].copy_from_slice(&addr.to_le_bytes());
            }
            input.elf[0x748..0x750].copy_from_slice(&0x020000u64.to_le_bytes());
            let mut m = Model::load(&input).unwrap();
            m.md.types[0].byval_type = 0;
            m.md.types[0].generic_container = if method { -1 } else { 0 };
            m.md.types[0].bitfield = 0;
            m.md.generic_containers = vec![GenericContainer {
                owner: 0,
                is_method: method,
                parameter_start: 0,
                parameter_count: 1,
            }];
            m.md.generic_parameters = vec![GenericParameter {
                owner: 0,
                number: 0,
                name: "T".into(),
                constraint_start: 0,
                constraint_count: 0,
                flags: 0,
            }];
            let f = &mut m.md.methods[0];
            f.flags = 6;
            f.generic_container = if method { 0 } else { -1 };
            f.return_type = 4;
            f.parameters[0].type_index = 2;
            let caller = f.owned_signature();
            m.md.methods.push(caller);
            // ldr x1,[x2]; <scalar definition>; bl/b 0x4108
            let bytes = [0xf9400041u32, definition, branch, 0xd65f03c0]
                .into_iter()
                .flat_map(u32::to_le_bytes)
                .collect::<Vec<_>>();
            let mut g = Graph::build(0x4000, &bytes, |_| 3, 1).unwrap();
            let hidden = g.steps[0].written(1).unwrap();
            let mut facts = Facts::default();
            facts.specs.insert(hidden, 0);
            facts.methods.insert(hidden, 0);
            if fixed {
                facts.fixed_specs.insert(hidden);
            }
            let mut a = Analysis {
                tags: vec![Tag::Unknown; g.uses.len()],
                ..Default::default()
            };
            a.track(&g);
            a.tags[0] = Tag::Value(receiver);
            let old = g.uses.clone();
            a.direct_pairs(&mut g, &m, 1, &facts);
            if let Some((sig, suffix)) = a.specialized.get(&0x4008) {
                assert_eq!(sig.parameters[0].type_index, 3);
                assert_eq!(suffix, if method { "<float>" } else { "" });
                assert_eq!(g.steps[2].read(1), None);
                let v = g.steps[1].written(V0).unwrap();
                assert_eq!(g.steps[2].read(V0), Some(v));
                let mut wanted = old;
                wanted[hidden as usize] -= 1;
                wanted[v as usize] += 1;
                assert_eq!(wanted, g.uses);
                true
            } else {
                assert_eq!(old, g.uses);
                assert_eq!(g.steps[2].read(1), Some(hidden));
                false
            }
        };
        let single = 0x1e204020; // fmov s0,s1
        for method in [false, true] {
            for branch in [0x94000040, 0x14000040] {
                assert!(site(method, true, 1, single, branch));
                assert!(!site(method, false, 1, single, branch));
                assert!(!site(method, true, 1, 0x1e604020, branch)); // fmov d0,d1
                assert!(!site(method, true, 1, 0xd503201f, branch)); // no definition
                assert!(!site(method, true, 1, single, branch - 2)); // same MethodDef, wrong entry
            }
        }
        assert!(!site(false, true, 0, single, 0x94000040)); // no class arguments
    }

    #[test]
    fn closing_a_generic_before_float_shifts_the_scalar_not_method_info() {
        use crate::graph::V0;
        let site = |actual, saved, transfer, tail, suffix| {
            let mut input = fixture(true, 0x6b0);
            let mut put =
                |at: usize, data: u64| input.elf[at..at + 8].copy_from_slice(&data.to_le_bytes());
            put(0x530, 6);
            put(0x538, 0x800);
            for (i, addr) in [0x680, 0x690, 0x6a0, 0x6b0, 0x740, 0x750]
                .into_iter()
                .enumerate()
            {
                put(0x800 + i * 8, addr);
            }
            put(0x6b8, 0x0c0000); // float
            put(0x748, 0x020000); // bool
            put(0x758, 0x0d0000); // double
            let mut m = Model::load(&input).unwrap();
            m.md.types[0].byval_type = 0;
            m.md.types[0].generic_container = -1;
            m.md.types[0].bitfield = 0;
            m.md.generic_containers = vec![GenericContainer {
                owner: 0,
                is_method: true,
                parameter_start: 0,
                parameter_count: 1,
            }];
            m.md.generic_parameters = vec![GenericParameter {
                owner: 0,
                number: 0,
                name: "T".into(),
                constraint_start: 0,
                constraint_count: 0,
                flags: 0,
            }];
            let f = &mut m.md.methods[0];
            f.flags = 6;
            f.generic_container = 0;
            f.return_type = 4;
            f.parameters[0].type_index = 2;
            let mut caller = f.owned_signature();
            caller.generic_container = -1;
            caller.parameters[0].type_index = actual;
            let mut trailing = f.parameters[0].clone();
            trailing.type_index = suffix;
            f.parameters.push(trailing);
            let mask = m.param_mask(&m.md.methods[0]);
            m.md.methods.push(caller);
            // Save V0 across a call. The open signature assigns X1 to T
            // and S0 to float. In reality X1 is the hidden MethodInfo,
            // S0 contains T and S1 carries the forwarded argument.
            let branch = if tail { 0x1400003d } else { 0x9400003d };
            let words = [
                saved, 0x94000300, 0xf9400041, 0x1e2703e0, transfer, branch, 0xd65f03c0,
            ];
            let bytes = words
                .into_iter()
                .flat_map(u32::to_le_bytes)
                .collect::<Vec<_>>();
            let mut g =
                Graph::build(0x4000, &bytes, |t| if t == 0x4108 { mask } else { 0 }, 1).unwrap();
            let hidden = g.steps[2].written(1).unwrap();
            let mut facts = Facts::default();
            facts.methods.insert(hidden, 0);
            facts.specs.insert(hidden, 0);
            facts.fixed_specs.insert(hidden);
            let mut a = Analysis {
                tags: vec![Tag::Unknown; g.uses.len()],
                ..Default::default()
            };
            a.track(&g);
            let mut uses = g.uses.clone();
            a.direct_pairs(&mut g, &m, 1, &facts);
            if let Some((sig, suffix)) = a.specialized.get(&0x4014) {
                assert_eq!(suffix, "<float>");
                assert_eq!(m.param_mask(sig), 1 | bit(V0) | bit(V0 + 1));
                assert_eq!(g.steps[5].read(1), None);
                assert_eq!(g.steps[5].read(V0), g.steps[3].written(V0));
                let forwarded = g.steps[4].written(V0 + 1).unwrap();
                assert_eq!(g.steps[5].read(V0 + 1), Some(forwarded));
                uses[hidden as usize] -= 1;
                uses[forwarded as usize] += 1;
                assert_eq!(g.uses, uses);
                true
            } else {
                assert_eq!(g.uses, uses);
                assert_eq!(g.steps[5].read(1), Some(hidden));
                false
            }
        };
        let save = 0x4ea01c08; // mov v8.16b,v0.16b
        let forward = 0x4ea81d01; // mov v1.16b,v8.16b
        for tail in [false, true] {
            assert!(site(3, save, forward, tail, 3));
            assert!(site(3, save, 0x1e204101, tail, 3)); // fmov s1,s8
            assert!(!site(5, save, forward, tail, 3)); // caller double
            assert!(!site(3, save, forward, tail, 5)); // incompatible suffix
            assert!(!site(3, 0x4ea11c28, forward, tail, 3)); // undeclared v1
            assert!(!site(3, save, 0x4ea01c01, tail, 3)); // clobbered v0
            assert!(!site(3, save, 0x1e604101, tail, 3)); // fmov d1,d8
            assert!(!site(3, save, 0xd503201f, tail, 3)); // no local definition
        }
    }

    #[test]
    fn fp_calls_require_matching_receiver_specialization_and_result_uses() {
        let site = |between, branch, receiver, spec, ret, fixed, uses: &[u32]| {
            let mut input = fixture(false, 0x6b0);
            input.elf[0x6b8..0x6c0].copy_from_slice(&0x0c0000u64.to_le_bytes());
            let mut put = |offset: usize, bits: u64| {
                input.elf[offset..offset + 8].copy_from_slice(&bits.to_le_bytes())
            };
            put(0x530, 6);
            put(0x538, 0x800);
            for (i, offset) in [0x680, 0x690, 0x6a0, 0x6b0, 0x740, 0x750]
                .into_iter()
                .enumerate()
            {
                put(0x800 + 8 * i, offset);
            }
            put(0x740, 1);
            put(0x748, 0x120000);
            put(0x750, 2);
            put(0x758, 0x120000);
            put(0x550, 3);
            put(0x558, 0x830);
            put(0x560, 3);
            put(0x568, 0x848);
            for i in 0..6 {
                put(0x830 + i * 8, (0x880 + i * 16) as u64);
            }
            let mut m = Model::load(&input).unwrap();
            let d = &mut m.md.types[0];
            d.byval_type = 0;
            d.generic_container = 0;
            d.bitfield = 0;
            let mut derived = d.clone();
            derived.generic_container = -1;
            derived.byval_type = 4;
            derived.parent_type = 1;
            m.md.types.push(derived.clone());
            derived.byval_type = 5;
            derived.parent_type = 5; // malformed cycle
            m.md.types.push(derived);
            let f = &mut m.md.methods[0];
            f.generic_container = -1;
            f.parameters.clear();
            f.flags = 0;
            f.return_type = 2;
            let mut caller = f.owned_signature();
            caller.return_type = ret;
            m.md.methods.push(caller);
            m.md.generic_containers = vec![GenericContainer {
                owner: 0,
                is_method: false,
                parameter_start: 0,
                parameter_count: 1,
            }];
            m.md.generic_parameters = vec![GenericParameter {
                owner: 0,
                number: 0,
                name: "T".into(),
                constraint_start: 0,
                constraint_count: 0,
                flags: 0,
            }];
            // ldr x1,[x2]; ... ; b 0x4100
            let bytes = [0xf9400041u32, between, branch]
                .into_iter()
                .chain(uses.iter().copied())
                .flat_map(u32::to_le_bytes)
                .collect::<Vec<_>>();
            let mut g = Graph::build(
                0x4000,
                &bytes,
                |_| 1,
                if branch == 0x1400003e {
                    bit(crate::graph::V0)
                } else {
                    0
                },
            )
            .unwrap();
            let mut facts = Facts::default();
            facts.specs.insert(g.steps[0].written(1).unwrap(), spec);
            if fixed {
                facts.fixed_specs.insert(g.steps[0].written(1).unwrap());
            }
            let mut a = Analysis {
                tags: vec![Tag::Unknown; g.uses.len()],
                ..Default::default()
            };
            a.track(&g);
            a.tags[0] = Tag::Value(receiver);
            a.direct_pairs(&mut g, &m, 1, &facts);
            a.specialized.get(&0x4008).map(|(f, _)| f.return_type)
        };
        let check = |between, branch, receiver, spec, ret| {
            site(between, branch, receiver, spec, ret, false, &[])
        };
        let nop = 0xd503201f;
        let jump = 0x1400003e;
        assert_eq!(check(nop, jump, 1, 0, 3), Some(3));
        assert_eq!(check(nop, jump, 0, 0, 3), None);
        assert_eq!(check(nop, jump, 1, 1, 3), None);
        assert_eq!(check(nop, jump, 1, 0, 0), None);
        assert_eq!(check(0xaa1f03e1, jump, 1, 0, 3), None);
        let call = 0x9400003e;
        let single = 0x1e202803; // fadd s3,s0,s0
        let double = 0x1e602803; // fadd d3,d0,d0
        let ret = 0xd65f03c0;
        assert_eq!(check(nop, call, 1, 0, 3), None);
        assert_eq!(site(nop, call, 4, 0, 0, true, &[single, ret]), Some(3));
        assert_eq!(site(nop, call, 5, 0, 0, true, &[single, ret]), None);
        assert_eq!(site(nop, call, 1, 0, 0, true, &[single, ret]), Some(3));
        assert_eq!(site(nop, call, 1, 0, 0, false, &[single, ret]), None);
        assert_eq!(site(nop, call, 1, 0, 0, true, &[ret]), None);
        assert_eq!(site(nop, call, 1, 0, 0, true, &[double, ret]), None);
        assert_eq!(site(nop, call, 1, 0, 0, true, &[single, double, ret]), None);
        assert_eq!(
            site(nop, call, 1, 0, 0, true, &[single, 0xaa0003e8, ret]),
            None
        );
        assert_eq!(site(nop, call, 1, 1, 0, true, &[single, ret]), None);
    }

    fn resolve_site(
        method: bool,
        actual: u64,
        between: u32,
        spec: u32,
        receiver: i32,
        consumer: &[u32],
    ) -> Option<(i32, String)> {
        let input = fixture(method, actual);
        let mut m = Model::load(&input).unwrap();
        let d = &mut m.md.types[0];
        d.byval_type = 0;
        d.generic_container = if method { -1 } else { 0 };
        d.bitfield = 0;
        let f = &mut m.md.methods[0];
        f.generic_container = if method { 0 } else { -1 };
        f.parameters.clear();
        f.flags = 0;
        f.return_type = 2;
        m.md.generic_containers = vec![GenericContainer {
            owner: 0,
            is_method: method,
            parameter_start: 0,
            parameter_count: 1,
        }];
        m.md.generic_parameters = vec![GenericParameter {
            owner: 0,
            number: 0,
            name: "T".into(),
            constraint_start: 0,
            constraint_count: 0,
            flags: 0,
        }];
        // ldr x1,[x2] ; ... ; bl 0x4100 ; consume x0 ; ret
        let bytes = [0xf9400041u32, between, 0x9400003e]
            .into_iter()
            .chain(consumer.iter().copied())
            .chain([0xd65f03c0])
            .flat_map(u32::to_le_bytes)
            .collect::<Vec<_>>();
        let g = Graph::build(0x4000, &bytes, |_| 1, 0).unwrap();
        let mut facts = Facts::default();
        facts.specs.insert(g.steps[0].written(1)?, spec);
        let mut a = Analysis {
            tags: vec![Tag::Unknown; g.uses.len()],
            ..Default::default()
        };
        a.track(&g);
        a.tags[0] = Tag::Value(receiver);
        a.direct_results(&g, &m, &facts);
        a.specialized
            .remove(&0x4008)
            .map(|(f, s)| (f.return_type, s))
    }

    fn resolve(
        method: bool,
        actual: u64,
        between: u32,
        spec: u32,
        receiver: i32,
    ) -> Option<(i32, String)> {
        // ldr x9,[x0] ; blr x9
        resolve_site(
            method,
            actual,
            between,
            spec,
            receiver,
            &[0xf9400009, 0xd63f0120],
        )
    }

    #[test]
    fn direct_field_load_needs_matching_spec_but_no_indirect_call() {
        // ldr w0,[x0,24]
        let check = |actual, between, spec, receiver| {
            resolve_site(false, actual, between, spec, receiver, &[0xb9401800])
        };
        let nop = 0xd503201f;
        assert_eq!(check(0x6b0, nop, 0, 1), Some((3, String::new())));
        assert_eq!(check(0x680, nop, 0, 1), None); // conflicting class arguments
        assert_eq!(check(0x6b0, nop, 0, 0), None); // open receiver
        assert_eq!(check(0x6b0, nop, 1, 1), None); // missing MethodSpec
        assert_eq!(check(0x6b0, 0xaa1f03e1, 0, 1), None); // overwritten x1
        assert_eq!(check(0x6b0, 0x94000020, 0, 1), None); // clobbered by a call
        assert_eq!(resolve_site(false, 0x6b0, nop, 0, 1, &[]), None); // unused x0
        assert_eq!(
            resolve_site(true, 0x6b0, nop, 0, 0, &[0xb9401800]),
            Some((3, "<object>".into()))
        );
    }

    #[test]
    fn direct_method_spec_needs_the_local_hidden_argument() {
        let check = |between| resolve(true, 0x6b0, between, 0, 0);
        assert_eq!(check(0xd503201f), Some((3, "<object>".into())));
        assert_eq!(check(0xaa1f03e1), None); // mov x1,xzr
        assert_eq!(check(0x94000020), None); // another call
        assert_eq!(check(0x14000001), None); // next block
        assert_eq!(resolve(true, 0x6b0, 0xd503201f, 1, 0), None); // unknown spec
        assert_eq!(resolve(true, 0x6a0, 0xd503201f, 0, 0), None); // unresolved MVAR
    }

    #[test]
    fn direct_class_instance_must_agree_with_the_method_spec() {
        assert_eq!(
            resolve(false, 0x6b0, 0xd503201f, 0, 1),
            Some((3, String::new()))
        );
        assert_eq!(resolve(false, 0x680, 0xd503201f, 0, 1), None);
        assert_eq!(resolve(false, 0x6b0, 0xd503201f, 0, 0), None);
    }

    // Marker<U> { long tag; U payload; } and Map<T>(Marker<T>).
    // The only registered closed instance is Marker<long>.
    fn pair_fixture() -> Inputs {
        let mut input = fixture(true, 0x6b0);
        let mut put = |p: usize, v: u64| input.elf[p..p + 8].copy_from_slice(&v.to_le_bytes());
        put(0x530, 6);
        put(0x6f0, 0);
        put(0x538, 0x800);
        for (i, offset) in [0x680, 0x690, 0x6a0, 0x6b0, 0x740, 0x750]
            .into_iter()
            .enumerate()
        {
            put(0x800 + 8 * i, offset);
        }
        put(0x688, 0x80110000);
        put(0x698, 0x80150000);
        put(0x6b8, 0x0a0000);
        put(0x740, 0x760);
        put(0x748, 0x80150000);
        put(0x750, 1);
        put(0x758, 0x130000);
        put(0x760, 0x680);
        put(0x768, 0x780);
        put(0x780, 1);
        put(0x788, 0x790);
        put(0x790, 0x6a0);
        input
    }

    fn pair_model(input: &Inputs) -> Model<'_> {
        let mut m = Model::load(input).unwrap();
        m.md.types.push(m.md.types[0].clone());
        m.md.types[1].generic_container = -1;
        let d = &mut m.md.types[0];
        d.bitfield = 1;
        d.flags = 8;
        d.generic_container = 1;
        d.field_count = 2;
        d.byval_type = 0;
        m.md.fields = [3, 5]
            .map(|type_index| crate::metadata::FieldDef {
                name: "item".into(),
                type_index,
                token: 0,
            })
            .to_vec();
        m.md.generic_containers = [0, 1]
            .map(|i| GenericContainer {
                owner: 0,
                is_method: i == 0,
                parameter_start: i,
                parameter_count: 1,
            })
            .to_vec();
        m.md.generic_parameters = [0, 1]
            .map(|owner| GenericParameter {
                owner,
                name: "T".into(),
                constraint_start: 0,
                constraint_count: 0,
                number: 0,
                flags: 0,
            })
            .to_vec();
        let f = &mut m.md.methods[0];
        f.declaring_type = 1;
        f.generic_container = 0;
        f.flags = 16;
        f.parameters[0].type_index = 4;
        f.return_type = 4;
        let mut caller = f.clone();
        caller.generic_container = -1;
        caller.parameters[0].type_index = 1;
        caller.return_type = 1;
        m.md.methods.push(caller);
        m
    }

    // A class-only MethodSpec for Marker<U>.Create(U[]). No receiver is
    // available to infer U and the caller's first input is just the array.
    fn static_fixture() -> Inputs {
        let mut input = pair_fixture();
        let mut put = |p: usize, v: u64| input.elf[p..p + 8].copy_from_slice(&v.to_le_bytes());
        put(0x640, 0);
        put(0x648, 0xffff_ffff);
        put(0x790, 0x750); // Marker<U> uses VAR, not MVAR
        put(0x530, 8);
        put(0x830, 0x840);
        put(0x838, 0x850);
        put(0x840, 0x750); // 6: U[]
        put(0x848, 0x1d0000);
        put(0x850, 0x6b0); // 7: long[]
        put(0x858, 0x1d0000);
        input
    }

    fn static_model(input: &Inputs) -> Model<'_> {
        let mut m = pair_model(input);
        let f = &mut m.md.methods[0];
        f.generic_container = -1;
        f.declaring_type = 0;
        f.parameters[0].type_index = 6;
        m.md.methods[1].parameters[0].type_index = 7;
        m
    }

    #[test]
    fn conversion_operator_uses_the_closed_owner_and_a_static_array_argument() {
        let input = static_fixture();
        let mut m = static_model(&input);
        m.md.methods[0].flags = 0x896; // public static hidebysig specialname
        m.md.methods[0].name = "op_Implicit".into();
        let code = [0xf9400061u32, 0x9400003f, 0xd65f03c0]
            .into_iter()
            .flat_map(u32::to_le_bytes)
            .collect::<Vec<_>>();
        let mut g = Graph::build(0x4000, &code, |pc| m.call_mask(pc), 3).unwrap();
        let mut facts = Facts::default();
        facts.specs.insert(g.steps[0].outputs[0].1, 0);
        let mut a = Analysis::new(&g, &m, 1, &facts);
        a.direct_pairs(&mut g, &m, 1, &facts);
        let text = crate::emit::render(&m, &g, 1, facts, a).unwrap().0;
        let ty = m.ty(1);
        assert!(
            text.contains(&format!("{ty} __result_4004;"))
                && text.contains(&format!("(({ty})(long[])("))
                && !text.contains("op_Implicit"),
            "{text}"
        );
    }

    #[test]
    fn static_class_spec_closes_registered_array_and_pair_return() {
        let check = |m: &Model<'_>, info, branch| {
            // ldr x1,[x3] ; bl/b 0x4100 ; ret
            let bytes = [info, branch, 0xd65f03c0u32]
                .into_iter()
                .flat_map(u32::to_le_bytes)
                .collect::<Vec<_>>();
            let mut g = Graph::build(0x4000, &bytes, |pc| m.call_mask(pc), 3).unwrap();
            let mut facts = Facts::default();
            facts.specs.insert(g.steps[0].outputs[0].1, 0);
            let mut a = Analysis {
                tags: vec![Tag::Unknown; g.uses.len()],
                ..Default::default()
            };
            a.track(&g);
            let inputs = g.steps[1].inputs.clone();
            a.direct_pairs(&mut g, m, 1, &facts);
            assert_eq!(g.steps[1].inputs, inputs);
            a.specialized.get(&0x4004).map(|(s, _)| {
                assert_eq!(a.static_owners.get(&0x4004), Some(&1));
                (
                    s.parameters[0].type_index,
                    s.return_type,
                    m.param_mask(s),
                    m.result_mask(s),
                )
            })
        };
        let input = static_fixture();
        let mut m = static_model(&input);
        for branch in [0x9400003f, 0x1400003f] {
            assert_eq!(check(&m, 0xf9400061, branch), Some((7, 1, 1, 3)));
            assert_eq!(check(&m, 0xf9400062, branch), None); // wrong hidden register
        }
        m.md.methods[0].flags = 0;
        assert_eq!(check(&m, 0xf9400062, 0x9400003f), None); // instance requires a receiver
        for (off, value) in [
            (0x648, 0u64),  // independent method instantiation
            (0x840, 0x6a0), // MVAR under a class container
            (0x850, 0x750), // missing closed array
            (0x730, 0x750), // missing closed owner
        ] {
            let mut bad = static_fixture();
            bad.elf[off..off + 8].copy_from_slice(&value.to_le_bytes());
            assert_eq!(check(&static_model(&bad), 0xf9400061, 0x9400003f), None);
        }
    }

    #[test]
    fn static_conversion_can_take_and_return_a_pair() {
        let input = static_fixture();
        let mut m = static_model(&input);
        m.md.methods[0].parameters[0].type_index = 4; // Marker<U>
        m.md.methods[1].parameters[0].type_index = 1; // Marker<long>
        for (transfer, expected) in [(0xaa0103e1u32, true), (0xaa0303e1, false)] {
            // mov x1,x1 (or unrelated x3) ; ldr x2,[x3] ; bl 0x4100 ; ret
            let bytes = [transfer, 0xf9400062, 0x9400003e, 0xd65f03c0]
                .into_iter()
                .flat_map(u32::to_le_bytes)
                .collect::<Vec<_>>();
            let mut g = Graph::build(0x4000, &bytes, |pc| m.call_mask(pc), 3).unwrap();
            let mut facts = Facts::default();
            facts.specs.insert(g.steps[1].written(2).unwrap(), 0);
            let mut a = Analysis::default();
            a.track(&g);
            a.direct_pairs(&mut g, &m, 1, &facts);
            assert_eq!(a.specialized.contains_key(&0x4008), expected);
            assert_eq!(
                g.steps[2].read(1),
                expected.then(|| g.steps[0].written(1).unwrap())
            );
        }
        m.md.methods[0].return_type = 5; // U = long does not return a pair
        assert!(crate::specialize::static_pair(&m, 0).is_none());
    }

    #[test]
    fn forwarded_pair_needs_exact_hidden_spec_and_both_words() {
        let input = pair_fixture();
        let mut m = pair_model(&input);
        assert_eq!(m.pair_size(1), Some(16));
        assert_eq!(m.call_mask(0x4100), 1);
        let check = |m: &Model<'_>, transfer, branch, spec| {
            // mov x1,x1 ; ldr x2,[x3] ; bl/b 0x4100 ; ret
            let bytes = [transfer, 0xf9400062u32, branch, 0xd65f03c0]
                .into_iter()
                .flat_map(u32::to_le_bytes)
                .collect::<Vec<_>>();
            let mut g = Graph::build(0x4000, &bytes, |a| m.call_mask(a), 3).unwrap();
            let hi = g.steps[0].written(1).unwrap();
            let mut facts = Facts::default();
            facts.specs.insert(g.steps[1].written(2).unwrap(), spec);
            let mut a = Analysis::default();
            a.track(&g);
            a.direct_pairs(&mut g, m, 1, &facts);
            let Some((sig, _)) = a.specialized.get(&0x4008) else {
                assert_eq!(g.steps[2].read(1), None);
                assert_eq!(g.uses[hi as usize], 0);
                return false;
            };
            assert_eq!(sig.return_type, 1);
            assert_eq!(sig.parameters[0].type_index, 1);
            g.refine_arguments(3, |_| Some((m.param_mask(sig), m.result_mask(sig))));
            assert_eq!(g.steps[2].read(1), Some(hi));
            assert_eq!(g.uses[hi as usize], 1);
            true
        };
        for branch in [0x9400003e, 0x1400003e] {
            assert!(check(&m, 0xaa0103e1, branch, 0));
            assert!(!check(&m, 0xaa0303e1, branch, 0)); // unrelated x3
            assert!(!check(&m, 0xaa0103e1, branch, 1)); // unknown spec
        }
        m.md.methods[1].return_type = 3;
        assert!(!check(&m, 0xaa0103e1, 0x1400003e, 0)); // wrong tail return

        // Resolve just the return of Map<T>(long), keeping the sole
        // argument and the original hidden-register position intact.
        m.md.methods[0].parameters[0].type_index = 3;
        m.md.methods[1].return_type = 1;
        for (info, valid) in [(0xf9400061u32, true), (0xf9400062, false)] {
            let bytes = [info, 0x1400003f]
                .into_iter()
                .flat_map(u32::to_le_bytes)
                .collect::<Vec<_>>();
            let mut g = Graph::build(0x4000, &bytes, |a| m.call_mask(a), 3).unwrap();
            let mut facts = Facts::default();
            facts.specs.insert(g.steps[0].outputs[0].1, 0);
            let mut a = Analysis::default();
            a.track(&g);
            let inputs = g.steps[1].inputs.clone();
            a.direct_pairs(&mut g, &m, 1, &facts);
            assert_eq!(a.specialized.contains_key(&0x4004), valid);
            assert_eq!(g.steps[1].inputs, inputs);
        }
        m.md.generic_parameters[0].owner = 1;
        assert!(!check(&m, 0xaa0103e1, 0x9400003e, 0)); // wrong MVAR owner
    }

    fn constructed_input() -> Inputs {
        // Make the pair fixture a reference type. The registered types are
        // Marker<long> (1), !!0 (2), long (3), Marker<!!0> (4), !!0[] (6)
        // and long[] (7). Both wrappers have the same element but distinct
        // runtime identities, and the MethodSpec itself binds !!0 to long.
        let mut input = pair_fixture();
        let mut put = |off: usize, value: u64| {
            input.elf[off..off + 8].copy_from_slice(&value.to_le_bytes());
        };
        put(0x688, 0x120000);
        put(0x698, 0x150000);
        put(0x748, 0x150000);
        put(0x530, 8);
        put(0x830, 0x840);
        put(0x838, 0x850);
        put(0x840, 0x6a0);
        put(0x848, 0x1d0000);
        put(0x850, 0x6b0);
        put(0x858, 0x1d0000);
        put(0x860, 0xc000_0001); // MethodSpec 0
        put(0x870, 0x860); // mutable pointer to the same usage slot
        input
    }

    fn constructed_model(input: &Inputs) -> Model<'_> {
        let mut m = pair_model(input);
        m.md.types[0].bitfield = 0;
        m.image_of_type.push(0);
        m.md.methods[0].parameters[0].type_index = 2;
        m.md.methods[1] = m.md.methods[0].clone();
        m.address_map
            .insert(0x4110, crate::model::AddressMethods::Single(1));
        m
    }

    #[test]
    fn copied_fixed_spec_resolves_with_or_without_a_cached_definition() {
        let input = constructed_input();
        let m = constructed_model(&input);
        // adr x3,slot ; ldr x2,[x3] ; mov x1,x2 ; bl 0x4100 ; ret
        let addr = 0x1000_0003 | ((0x860u32.wrapping_sub(0x4000) & 0x1f_fffc) << 3);
        let bytes = [addr, 0xf9400062, 0xaa0203e1, 0x9400003d, 0xd65f03c0]
            .into_iter()
            .flat_map(u32::to_le_bytes)
            .collect::<Vec<_>>();
        let g = Graph::build(0x4000, &bytes, |pc| m.call_mask(pc), 1).unwrap();
        let mut facts = crate::usage::analyze(&g, &m);
        let root = g.steps[1].written(2).unwrap();
        assert_eq!(facts.methods.get(&root), Some(&0));
        for cached in [true, false] {
            if !cached {
                facts.methods.clear();
            }
            let mut a = Analysis::default();
            a.track(&g);
            a.constructed_results(&g, &m, &facts);
            assert_eq!(a.specialized[&0x400c].0.return_type, 1);
        }
    }

    #[test]
    fn constructed_results_require_the_local_fixed_spec_at_the_matching_call() {
        let input = constructed_input();
        let mut m = constructed_model(&input);
        let run = |m: &Model<'_>, fixed: bool, between: u32, call: u32, live: bool| {
            // adr x3,slot ; nop/ldr x3,[x3] ; ldr x1,[x3] ; ... ; bl ; ret
            let slot: u32 = if fixed { 0x860 } else { 0x870 };
            let addr = 0x1000_0003 | ((slot.wrapping_sub(0x4000) & 0x1f_fffc) << 3);
            let bytes = [
                addr,
                if fixed { 0xd503201f } else { 0xf9400063 },
                0xf9400061,
                between,
                call,
                0xd65f03c0,
            ]
            .into_iter()
            .flat_map(u32::to_le_bytes)
            .collect::<Vec<_>>();
            let g = Graph::build(0x4000, &bytes, |pc| m.call_mask(pc), u128::from(live)).unwrap();
            let facts = crate::usage::analyze(&g, m);
            let info = g.steps[2].written(1).unwrap();
            assert_eq!(facts.specs.get(&info), Some(&0));
            assert_eq!(facts.fixed_specs.contains(&info), fixed);
            let mut a = Analysis::default();
            a.track(&g);
            a.constructed_results(&g, m, &facts);
            assert!(a.specialized.keys().all(|&pc| pc == 0x4010));
            a.specialized.remove(&0x4010).map(|(sig, suffix)| {
                assert_eq!(sig.parameters[0].type_index, 3);
                assert_eq!(sig.generic_container, -1);
                assert_eq!(suffix, "<long>");
                sig.return_type
            })
        };
        let nop = 0xd503201f;
        let call = 0x9400003c; // 0x4100
        for (open, closed) in [(4, 1), (6, 7)] {
            m.md.methods[0].return_type = open;
            m.md.methods[1].return_type = open;
            assert_eq!(run(&m, true, nop, call, true), Some(closed));
            assert_eq!(run(&m, false, nop, call, true), None);
            assert_eq!(run(&m, true, 0xaa1f03e1, call, true), None); // overwrite x1
            assert_eq!(run(&m, true, 0x94000020, call, true), None); // call clobber
            assert_eq!(run(&m, true, 0x14000001, call, true), None); // new block
            assert_eq!(run(&m, true, nop, 0x94000040, true), None); // different definition
            assert_eq!(run(&m, true, nop, call, false), None);
        }
        // An array of long cannot supply Marker<long>, and vice versa.
        // Leave each competing registration present while changing the
        // requested wrapper's argument to an unresolved class variable.
        for (open, offset) in [(4, 0x730), (6, 0x850)] {
            let mut input = constructed_input();
            input.elf[offset..offset + 8].copy_from_slice(&0x750u64.to_le_bytes());
            let mut m = constructed_model(&input);
            m.md.methods[0].return_type = open;
            assert_eq!(run(&m, true, nop, call, true), None);
        }
    }

    #[test]
    fn stripped_reference_array_uses_the_actual_spec_but_not_an_array_identity() {
        let setup = |class: bool, wrong_owner: bool, byref: bool, fixed: bool, call: u32| {
            let mut input = constructed_input();
            let mut put = |p: usize, v: u64| input.elf[p..p + 8].copy_from_slice(&v.to_le_bytes());
            put(0x530, 7); // no closed SZARRAY in the registration
            put(0x6b8, 0x1c0000); // object
            if class {
                put(0x640, 0);
                put(0x648, 0xffff_ffff);
                put(0x840, 0x750); // !0[]
            }
            if byref {
                put(0x848, 0x201d0000); // fixture has no value-type rows, byref bit 29
            }
            let mut m = constructed_model(&input);
            assert_eq!(m.info(6).unwrap().by_ref, byref);
            let f = &mut m.md.methods[0];
            f.return_type = 6;
            if class {
                f.generic_container = -1;
                f.declaring_type = 0;
                f.flags = 6;
                f.parameters.clear();
            }
            if wrong_owner {
                m.md.generic_parameters[usize::from(class)].owner = 9;
            }
            m.md.methods[1].parameters[0].type_index = if class { 1 } else { 3 };
            let slot: u32 = if fixed { 0x860 } else { 0x870 };
            let adr = 0x10000003 | ((slot.wrapping_sub(0x4000) & 0x1f_fffc) << 3);
            let bytes = [
                adr,
                if fixed { 0xd503201f } else { 0xf9400063 },
                0xf9400061,
                call,
                0xf9401000,
                0xd65f03c0,
            ]
            .into_iter()
            .flat_map(u32::to_le_bytes)
            .collect::<Vec<_>>();
            let g = Graph::build(0x4000, &bytes, |pc| m.call_mask(pc), 1).unwrap();
            let facts = crate::usage::analyze(&g, &m);
            let a = Analysis::new(&g, &m, 1, &facts);
            let out = g.steps[3].written(0).unwrap();
            if !a.inferred_vector(out) {
                return false;
            }
            assert_eq!(a.ty(out), None);
            assert_eq!(a.array_element_address(&m, out), Some(0x6b0));
            assert!(matches!(
                a.access(&m, &g.steps[4], 0, 8),
                Some(Access::Index {
                    element: Some(3),
                    delta: 0,
                    ..
                })
            ));
            assert!(a.access(&m, &g.steps[4], 0, 4).is_none());
            if !class {
                assert_eq!(a.specialized[&0x400c].1, "<object>");
                assert!(crate::specialize::resolve_with(&m, 0, true).is_none());
            }
            true
        };
        for class in [false, true] {
            let bl = 0x9400003d;
            assert!(setup(class, false, false, true, bl), "class={class}");
            assert!(!setup(class, true, false, true, bl));
            assert!(!setup(class, false, true, true, bl));
            assert!(!setup(class, false, false, false, bl));
            assert!(!setup(class, false, false, true, bl + 4));
        }
    }

    fn stripped_input() -> Inputs {
        let mut input = constructed_input();
        input.metadata = crate::metadata::tests::fixture_with_value_type();
        // The closed Marker<T> is registered, but I<T> only has an open
        // registration. T comes from the fixed method descriptor.
        for (at, value) in [
            (0x550, 2),
            (0x560, 2),
            (0x840, 0x880u64),
            (0x848, 0x150000),
            (0x880, 0x8a0),
            (0x888, 0x780),
            (0x8a0, 1),
            (0x8a8, 0x120000),
        ] {
            input.elf[at..at + 8].copy_from_slice(&value.to_le_bytes());
        }
        input
    }

    fn stripped_model(input: &Inputs) -> Model<'_> {
        let mut m = constructed_model(input);
        let mut d = m.md.types[0].clone();
        d.flags = 0x20;
        d.generic_container = 2;
        m.md.types[1] = d;
        m.md.methods[0].declaring_type = 2;
        m.md.generic_containers.push(GenericContainer {
            owner: 1,
            is_method: false,
            parameter_start: 2,
            parameter_count: 1,
        });
        m.md.generic_parameters.push(GenericParameter {
            owner: 2,
            name: "U".into(),
            constraint_start: 0,
            constraint_count: 0,
            number: 0,
            flags: 0,
        });
        m.md.methods[0].parameters[0].type_index = 6;
        m
    }

    #[test]
    fn stripped_interface_variable_only_accepts_registered_reference_arguments() {
        let mut input = stripped_input();
        input.elf[0x6b8..0x6c0].copy_from_slice(&0xe0000u64.to_le_bytes());
        let mut m = stripped_model(&input);
        m.md.methods[0].return_type = 2;
        let check = |m: &Model<'_>| {
            crate::specialize::reference_projection(m, 0)
                .map(|(_, f, _)| (f.return_type, f.parameters.last().unwrap().type_index))
        };
        assert_eq!(check(&m), Some((3, 6)));
        let mut arg = m.md.methods[0].parameters[0].clone();
        arg.type_index = 4;
        m.md.methods[0].parameters.push(arg);
        assert_eq!(check(&m), Some((3, 1)));
        m.md.methods[0].parameters[1].type_index = 6;
        assert_eq!(check(&m), None);
        m.md.methods[0].parameters[1].type_index = 3;
        assert_eq!(check(&m), None);
        m.md.methods[0].parameters[1].type_index = 4;
        m.md.methods[0].flags = 0;
        assert_eq!(check(&m), None);
        m.md.methods[0].flags = 16;
        m.md.generic_parameters[0].owner = 1;
        assert_eq!(check(&m), None);
    }
    #[test]
    fn stripped_interface_needs_one_shared_variable_and_a_closed_result() {
        let input = stripped_input();
        let mut m = stripped_model(&input);
        let check = |m: &Model<'_>| {
            crate::specialize::reference_projection(m, 0)
                .map(|(id, f, s)| (id, f.parameters[0].type_index, f.return_type, s))
        };
        assert!(crate::specialize::resolve_with(&m, 0, true).is_none());
        assert_eq!(check(&m), Some((0, 6, 1, "<long>".to_owned())));
        m.md.types[1].flags = 0;
        assert!(check(&m).is_none());
        m.md.types[1].flags = 0x20;
        m.md.methods[0].flags = 0;
        assert!(check(&m).is_none());
        m.md.methods[0].flags = 16;
        m.md.methods[0].return_type = 6;
        assert!(check(&m).is_none());
        m.md.methods[0].return_type = 4;
        m.md.generic_parameters[0].owner = 1;
        assert!(check(&m).is_none());
    }

    #[test]
    fn variable_return_with_reference_wrapper_requires_an_exact_call() {
        // F<T>(Marker<T>) -> T with Marker<string> and Marker<!!0> registered.
        let mut input = constructed_input();
        input.elf[0x6b8..0x6c0].copy_from_slice(&0x0e0000u64.to_le_bytes());
        let mut m = constructed_model(&input);
        for method in &mut m.md.methods[..2] {
            method.parameters[0].type_index = 4;
            method.return_type = 2;
        }
        let run = |m: &Model<'_>, fixed: bool, between: u32, target: u32, live: bool| {
            let addr = 0x1000_0003 | ((0x860u32.wrapping_sub(0x4000) & 0x1f_fffc) << 3);
            let bytes = [addr, 0xf9400061, between, target, 0xd65f03c0]
                .into_iter()
                .flat_map(u32::to_le_bytes)
                .collect::<Vec<_>>();
            let g = Graph::build(0x4000, &bytes, |pc| m.call_mask(pc), u128::from(live)).unwrap();
            let mut facts = crate::usage::analyze(&g, m);
            let id = g.steps[1].written(1).unwrap();
            assert!(facts.fixed_specs.contains(&id));
            if !fixed {
                facts.fixed_specs.clear();
            }
            let mut a = Analysis::default();
            a.track(&g);
            a.direct_results(&g, m, &facts);
            a.specialized
                .remove(&0x400c)
                .map(|(f, _)| (f.parameters[0].type_index, f.return_type))
        };
        let nop = 0xd503201f;
        let call = 0x9400003d;
        assert_eq!(run(&m, true, nop, call, true), Some((1, 3)));
        assert_eq!(run(&m, false, nop, call, true), None);
        assert_eq!(run(&m, true, nop, call, false), None);
        assert_eq!(run(&m, true, nop, call + 4, true), None);
        for op in [0xaa1f03e1, 0x94000020, 0x14000001] {
            assert_eq!(run(&m, true, op, call, true), None);
        }
        m.md.generic_parameters[0].owner = 1;
        assert_eq!(run(&m, true, nop, call, true), None);
    }
}
