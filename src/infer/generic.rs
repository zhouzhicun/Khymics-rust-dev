//! A generic interface slot can be selected by loading MethodInfo.klass
//! and MethodInfo.slot. Resolve the method type arguments only after
//! corroborating the receiver, the lookup and the final hidden argument.
use super::*;

#[derive(Clone, Copy, Debug)]
pub(crate) struct Indirect {
    pub reg: u8,
    pub offset: i64,
    pub bytes: u8,
}

mod aggregate;

#[derive(Clone, Copy)]
struct Lookup {
    object: Id,
    spec: Id,
    slot: Id,
    interface: Id,
}

// A target reused as a managed argument must remain visible. SSA input
// edges are unique by register and cannot distinguish these two uses.
pub(super) fn private_target(s: &Step, hidden: u8) -> bool {
    matches!(s.ins.mnemonic.as_str(), "blr" | "br")
        && s.ins.operands.len() == 1
        && reg(&s.ins.operands[0]).is_some_and(|r| r > hidden)
}

/// Pending BR is only a candidate. The caller's result type, input
/// availability and balanced epilogue must still be checked by bind_tails.
pub(super) struct Tail {
    pub method: usize,
    pub signature: crate::metadata::MethodDef<'static>,
    pub suffix: String,
}

impl Analysis {
    // A generic resolver returns a MethodInfo. The target and hidden
    // argument have different shapes: LDR [result,#8] and result itself.
    // Verify both sides of that resolver in this block, at the original
    // memory versions. Do not accept a stale pointer after a write or call.
    fn local_resolution(
        &self,
        prior: &[Step],
        exit: &Step,
        result: Id,
        interface: bool,
        memory: Option<Id>,
    ) -> bool {
        use crate::graph::MEM;
        let Some(target) = op_id(exit, 0) else {
            return false;
        };
        let Some(mem) = memory else {
            return false;
        };
        let Some(i) = prior.iter().rposition(|s| s.written(0) == Some(result)) else {
            return false;
        };
        let resolver = &prior[i];
        let Some(input) = resolver.read(0) else {
            return false;
        };
        let read = |s: &Step, id, version| {
            matches!(s.ins.mnemonic.as_str(), "ldr" | "ldur")
                && stack::layout(&s.ins) == Some((8, 1))
                && s.read(MEM) == version
                && s.ins
                    .memory
                    .as_ref()
                    .is_some_and(|m| !m.writeback && m.index.is_none() && m.offset == 8)
                && s.ins
                    .operands
                    .first()
                    .and_then(|r| reg(r))
                    .and_then(|r| s.written(r))
                    == Some(id)
        };
        resolver.written(MEM) == Some(mem)
            && self.root(target) == target
            && (!interface
                || prior[..i]
                    .iter()
                    .any(|s| read(s, input, resolver.read(MEM))))
            && prior[i + 1..].iter().any(|s| read(s, target, Some(mem)))
    }

    /// An ordinary class uses klass->vtable[method->slot].method, without
    /// the interface-offset search. The slot must come from the exact
    /// MethodSpec passed to the resolver and the receiver type must
    /// independently map that slot back to the same virtual declaration.
    fn class_resolver(
        &self,
        m: &Model<'_>,
        f: &Facts,
        prior: &[Step],
        get: &Step,
        spec: Id,
    ) -> Option<Id> {
        use crate::graph::MEM;
        if !matches!(m.md.version, 29 | 31 | 39) {
            return None;
        }
        let v = self.root(get.read(0)?);
        let src = self.loads.get(&v)?;
        let (slot, 4, None) = src.index? else {
            return None;
        };
        if src.offset != layout(m.md.version)?.vtable + 8 {
            return None;
        }
        let klass = self.loads.get(&src.root)?;
        if klass.offset != 0 || klass.index.is_some() {
            return None;
        }
        let ty = self.ty(klass.root)?;
        let t = m.info(ty as u32)?;
        let d = m.md.types.get(t.definition? as usize)?;
        if t.kind != 0x12
            || t.by_ref
            || d.flags & 0x20 != 0
            || d.bitfield & 1 != 0
            || d.generic_container != -1
        {
            return None;
        }
        let &mid = f.methods.get(&spec)?;
        let method = m.md.methods.get(mid)?;
        if method.slot == u16::MAX
            || method.generic_container < 0
            || m.typedef(method.declaring_type).flags & 0x20 != 0
            || Self::virtual_method(m, ty, u32::from(method.slot)) != Some(mid)
            || m.native.method_spec(*f.specs.get(&spec)?)? as usize != mid
        {
            return None;
        }
        let mem = get.read(MEM)?;
        let find = |id, bytes| {
            prior.iter().rev().find(|p| {
                p.read(MEM) == Some(mem)
                    && stack::layout(&p.ins) == Some((bytes, 1))
                    && p.ins
                        .memory
                        .as_ref()
                        .is_some_and(|x| !x.writeback && !x.post_index)
                    && p.ins
                        .operands
                        .first()
                        .and_then(|r| reg(r))
                        .and_then(|r| p.written(r))
                        == Some(id)
            })
        };
        let pos = find(slot, 2)?;
        let a = self.memory(pos, 0, 2)?;
        if !matches!(pos.ins.mnemonic.as_str(), "ldrh" | "ldurh")
            || a.offset != 80
            || a.index.is_some()
            || a.root != spec
            || !matches!(find(src.root, 8)?.ins.mnemonic.as_str(), "ldr" | "ldur")
            || !matches!(find(v, 8)?.ins.mnemonic.as_str(), "ldr" | "ldur")
        {
            return None;
        }
        Some(klass.root)
    }

    fn generic_lookups(&self, g: &Graph, m: &Model<'_>, f: &Facts) -> HashMap<Id, Lookup> {
        let mut lookups = HashMap::new();
        // These MethodInfo layouts have virtualMethodPointer at +8, klass
        // at +32 and slot at +80. Earlier profiles use different offsets.
        if !matches!(m.md.version, 29 | 31 | 39) || f.specs.is_empty() {
            return lookups;
        }
        let mut slots = HashMap::new();
        for s in &g.steps {
            let ops = &s.ins.operands;
            if matches!(s.ins.mnemonic.as_str(), "ldrh" | "ldurh")
                && let Some(a) = self.memory(s, 0, 2)
                && a.index.is_none()
                && a.offset == 80
                && f.specs.contains_key(&a.root)
                && let Some(id) = ops.first().and_then(|r| reg(r)).and_then(|r| s.written(r))
            {
                slots.insert(id, a.root);
            }
            if let Flow::Call(pc) = s.ins.flow
                && m.helpers.get(&pc).is_some_and(|h| {
                    h.name == "il2cpp_codegen_get_interface_invoke_data" && h.args == 3 && h.returns
                })
                && let (Some(rx), Some(klass), Some(slot), Some(out)) =
                    (s.read(0), s.read(1), s.read(2), s.written(0))
                && let Some(&spec) = slots.get(&slot)
                && let Some(a) = self.loads.get(&self.root(klass))
                && a.root == spec
                && a.offset == 32
                && a.index.is_none()
                && let Some(&mid) = f.methods.get(&spec)
                && let Some(method) = m.md.methods.get(mid)
                && method.flags & 0x50 == 0x40
                && method.slot != u16::MAX
                && m.typedef(method.declaring_type).flags & 0x20 != 0
            {
                lookups.insert(
                    out,
                    Lookup {
                        object: self.root(rx),
                        spec,
                        slot,
                        interface: self.root(klass),
                    },
                );
            }
        }
        let Some(layout) = layout(m.md.version) else {
            return HashMap::new();
        };
        for phi in g.blocks.iter().flat_map(|b| &b.phis) {
            let [(lp, a), (rp, b)] = phi.args[..] else {
                continue;
            };
            for (slow, fast, from) in [(a, b, rp), (b, a, lp)] {
                let Some(&p) = lookups.get(&self.root(slow)) else {
                    continue;
                };
                let addr = self.origin(fast);
                if let Some((subscript, 4, Some(true))) = addr.index
                    && addr.offset == layout.vtable
                    && let Some(base) = self.loads.get(&addr.root)
                    && base.offset == 0
                    && base.index.is_none()
                    && base.root == p.object
                    && from.is_some_and(|b| {
                        self.indexed_slot(
                            g,
                            b,
                            subscript,
                            indirect::Slot::Loaded(p.slot),
                            p.interface,
                            addr.root,
                        )
                        .is_some()
                    })
                {
                    lookups.insert(phi.id, p);
                    break;
                }
            }
        }
        lookups
    }
    pub(super) fn generic_calls(
        &mut self,
        g: &Graph,
        m: &Model<'_>,
        f: &Facts,
    ) -> HashMap<u64, Tail> {
        let mut tails = HashMap::new();
        if f.specs.is_empty()
            || !g
                .steps
                .iter()
                .any(|s| matches!(s.ins.flow, Flow::CallIndirect | Flow::JumpIndirect))
        {
            return tails;
        }
        let lookups = self.generic_lookups(g, m, f);
        let mut resolved = HashMap::new();
        let frames = std::sync::OnceLock::new();
        for block in &g.blocks {
            for i in block.ops.clone() {
                let s = &g.steps[i];
                if let Flow::Call(pc) = s.ins.flow
                    && m.helpers.get(&pc).is_some_and(|h| {
                        h.name == "il2cpp_codegen_get_generic_virtual_method"
                            && h.args == 2
                            && h.returns
                    })
                    && let (Some(v), Some(info), Some(out)) = (s.read(0), s.read(1), s.written(0))
                    && let Some(src) = self.loads.get(&self.root(v))
                {
                    let spec = self.root(info);
                    if src.index.is_none()
                        && src.offset == 8
                        && let Some(lookup) = lookups.get(&src.root)
                        && lookup.spec == spec
                    {
                        resolved.insert(out, (lookup.object, spec, false));
                    } else if src.index.is_some()
                        && let Some(rx) = self.class_resolver(
                            m,
                            f,
                            &g.steps[block.ops.start.max(i.saturating_sub(32))..i],
                            s,
                            spec,
                        )
                    {
                        resolved.insert(out, (rx, spec, true));
                    }
                }
                if !matches!(s.ins.flow, Flow::CallIndirect | Flow::JumpIndirect) {
                    continue;
                }
                let Some(a) = op_id(s, 0).and_then(|v| self.loads.get(&self.root(v))) else {
                    continue;
                };
                if a.index.is_some() {
                    continue;
                }
                let (spec, class) = match a.offset {
                    0 if s.ins.flow == Flow::CallIndirect => (a.root, false),
                    8 if let Some(&(object, spec, class)) = resolved.get(&a.root)
                        && (!class || s.ins.flow == Flow::CallIndirect)
                        && s.read(0).map(|v| self.root(v)) == Some(object) =>
                    {
                        (spec, class)
                    }
                    _ => continue,
                };
                let Some(&idx) = f.specs.get(&spec) else {
                    continue;
                };
                // Only a virtual lookup supplies the additional evidence
                // needed here. A direct MethodInfo keeps its existing rules.
                let ordinary = crate::specialize::resolve(m, idx);
                let wrapped = ordinary.is_none();
                let Some((mid, signature, suffix)) = ordinary.or_else(|| {
                    if a.offset != 8 {
                        return None;
                    }
                    crate::specialize::resolve_with(m, idx, true)
                }) else {
                    if a.offset == 8
                        && !class
                        && s.ins.flow == Flow::CallIndirect
                        // Both forms return no value in X0. A live
                        // scalar result contradicts this binding.
                        && s.written(0).is_some_and(|v|g.uses[v as usize]==0)
                        && let Some((mid, sig, suffix, reg, bytes)) =
                            crate::specialize::indirect(m, idx)
                        && f.methods.get(&spec) == Some(&mid)
                        && Self::virtual_method(
                            m,
                            m.typedef(sig.declaring_type).byval_type,
                            u32::from(sig.slot),
                        ) == Some(mid)
                        && let Some(&frame) = frames
                            .get_or_init(|| stack::indirect_frames(g))
                            .get(&s.ins.pc)
                        && let Some(value) = self.aggregate(
                            &g.steps[block.ops.start.max(i.saturating_sub(32))..i],
                            s,
                            a.root,
                            sig.parameters.len() as u8 + 1,
                            frame,
                            (reg, bytes),
                        )
                    {
                        self.calls.insert(s.ins.pc, mid);
                        self.specialized.insert(s.ins.pc, (sig, suffix));
                        self.indirect_values.insert(s.ins.pc, value);
                    }
                    continue;
                };
                let hidden = (m.param_mask(&signature) & 255).count_ones() as u8;
                if hidden >= 8
                    || !private_target(s, hidden)
                    || s.read(hidden).map(|v| self.root(v)) != Some(a.root)
                {
                    continue;
                }
                let tail = s.ins.flow == Flow::JumpIndirect;
                if tail || class || wrapped {
                    let prior = &g.steps[block.ops.start.max(i.saturating_sub(32))..i];
                    // A wider parameter needs independent provenance for all
                    // aggregate lanes. Do not promote an unverified register bank.
                    let owner = m.typedef(signature.declaring_type);
                    if !self.local_resolution(prior, s, a.root, !class, s.read(crate::graph::MEM))
                        || (!class
                            && Self::virtual_method(m, owner.byval_type, u32::from(signature.slot))
                                != Some(mid))
                        || signature.parameters.iter().any(|p| {
                            m.pair_size(p.type_index).is_some() || m.hfa(p.type_index).is_some()
                        })
                        || f.methods.get(&spec) != Some(&mid)
                    {
                        continue;
                    }
                }
                if tail {
                    tails.insert(
                        s.ins.pc,
                        Tail {
                            method: mid,
                            signature,
                            suffix,
                        },
                    );
                    continue;
                }
                self.calls.insert(s.ins.pc, mid);
                self.specialized.insert(s.ins.pc, (signature, suffix));
            }
        }
        tails
    }
}

#[cfg(test)]
mod tests;
