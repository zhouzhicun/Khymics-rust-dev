//! An inlined generic instance method can dispatch to another instance
//! method through the declaring class's RGCTX. Verify the closed receiver
//! independently. Never reinterpret a method context as a class context.
use super::*;
mod direct;
use crate::{graph::MEM, metadata::MethodDef};

/// Follow only direct pointer-sized loads in one memory version and block.
/// Keep the reads in the output, even when binding succeeds.
fn source(prior: &[Step], call: &Step) -> Option<(Id, u32, Id)> {
    let mem = call.read(MEM)?;
    let load = |id| {
        let s = prior
            .iter()
            .rev()
            .find(|s| s.outputs.iter().any(|&(_, v)| v == id))?;
        let addr = s.ins.memory.as_ref()?;
        let dst = s.ins.operands.first()?;
        if !matches!(s.ins.mnemonic.as_str(), "ldr" | "ldur")
            || !dst.starts_with('x')
            || s.written(reg(dst)?)? != id
            || addr.writeback
            || addr.post_index
            || addr.index.is_some()
            || s.read(MEM)? != mem
        {
            return None;
        }
        Some((s.read(reg(&addr.base)?)?, addr.offset))
    };
    let (method, 8) = load(op_id(call, 0)?)? else {
        return None;
    };
    let (table, offset) = load(method)?;
    let (class, 192) = load(table)? else {
        return None;
    };
    let (owner, 32) = load(class)? else {
        return None;
    };
    let bytes = u32::try_from(offset).ok()?;
    bytes
        .is_multiple_of(8)
        .then_some((owner, bytes / 8, method))
}

fn signature(
    m: &Model<'_>,
    receiver: i32,
    owner: usize,
    spec: u32,
    slot: u32,
) -> Option<(usize, MethodDef<'static>)> {
    let from = m.md.methods.get(owner)?;
    let class = from.declaring_type;
    let d = m.md.types.get(class as usize)?;
    let ty = m.info(receiver as u32)?;
    let container = u32::try_from(d.generic_container).ok()?;
    let c = m.md.generic_containers.get(container as usize)?;
    if m.native.method_spec(spec)? as usize != owner
        || from.generic_container != -1
        || ty.definition != Some(class)
        || ty.kind != 0x15
        || !reference(m, ty)
        || d.flags & 0x20 != 0
        || c.is_method
        || c.owner != class
        || !(1..=32).contains(&c.parameter_count)
        || m.native.owner_arguments(spec, c.parameter_count)?
            != m.native.class_arguments(ty, c.parameter_count)?
    {
        return None;
    }
    let target = m.native.context_method(m.image(owner), d.token, slot)?;
    let mid = m.native.method_spec(target)? as usize;
    let callee = m.md.methods.get(mid)?;
    if callee.declaring_type != class
        || callee.flags & 0x450 != 0
        || callee.slot != u16::MAX
        || callee.generic_container != -1
        || callee.parameters.len() > 6
        || callee
            .parameters
            .iter()
            .any(|p| m.info(p.type_index as u32).is_none_or(|t| t.by_ref))
        || matches!(callee.name.as_ref(), ".ctor" | ".cctor")
    {
        return None;
    }
    // Only C<T, U> -> C<T, U>. A constant, missing or reordered argument
    // in the slot's MethodSpec would describe a different instantiation.
    let args = m.native.owner_arguments(target, c.parameter_count)?;
    let ids = m.type_ids.get_or_init(|| m.native.type_indices());
    for (n, ptr) in args.iter().enumerate() {
        let arg = m.info(*ids.get(ptr)? as u32)?;
        let index = c.parameter_start.checked_add(n as u32)?;
        let param = m.md.generic_parameters.get(index as usize)?;
        if arg.kind != 0x13
            || arg.by_ref
            || arg.data != u64::from(index)
            || param.owner != container
            || usize::from(param.number) != n
        {
            return None;
        }
    }
    let closed = crate::specialize::class_signature(m, receiver, mid)?;
    // The indirect path separately requires an all-integer register mask.
    // A direct call can also prove a final floating-point argument.
    if m.result_mask(&closed) != 0
        || closed.parameters.iter().any(|p| {
            m.pair_size(p.type_index).is_some()
                || m.info(p.type_index as u32).is_none_or(|t| t.by_ref)
        })
    {
        return None;
    }
    Some((mid, closed))
}

impl Analysis {
    pub(in crate::infer) fn bind_context_methods(&mut self, g: &Graph, m: &Model<'_>, f: &Facts) {
        if !matches!(m.md.version, 29 | 31 | 39) || f.specs.is_empty() {
            return;
        }
        for block in &g.blocks {
            for i in block.ops.clone() {
                let s = &g.steps[i];
                if s.ins.flow != Flow::CallIndirect
                    || self.calls.contains_key(&s.ins.pc)
                    || s.written(0).is_some_and(|id| g.uses[id as usize] != 0)
                {
                    continue;
                }
                let prior = &g.steps[block.ops.start.max(i.saturating_sub(32))..i];
                if let Some((base, slot, method)) = source(prior, s)
                    && let Some(&spec) = f.specs.get(&self.root(base))
                    && let Some(&owner) = f.methods.get(&self.root(base))
                    && let Some(receiver) = s.read(0).and_then(|rx| self.ty(self.root(rx)))
                    && let Some((mid, closed)) = signature(m, receiver, owner, spec, slot)
                    && let hidden = (closed.parameters.len() + 1) as u8
                    && hidden < 8
                    && m.param_mask(&closed) == (1u128 << hidden) - 1
                    && generic::private_target(s, hidden)
                    && s.read(hidden) == Some(method)
                    && let Some(target) = op_id(s, 0)
                    && (0..hidden).all(|r| {
                        s.read(r)
                            .is_some_and(|v| ![method, target].contains(&self.root(v)))
                    })
                {
                    self.calls.insert(s.ins.pc, mid);
                    self.specialized.insert(s.ins.pc, (closed, String::new()));
                }
            }
        }
    }
}

#[cfg(test)]
mod tests;
