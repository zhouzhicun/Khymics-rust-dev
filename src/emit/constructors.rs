//! A managed initializer requires an exact owner and an unconditional
//! call on the original receiver. A derived allocation is stronger evidence
//! only if its own constructor is a verified forwarding thunk.
use super::*;
use crate::metadata::MethodDef;
use crate::stack::Action;

fn instance(m: &Model<'_>, f: &MethodDef) -> bool {
    f.name == ".ctor"
        && f.flags & 0x450 == 0
        && f.generic_container == -1
        && m.info(f.return_type as u32)
            .is_some_and(|t| !t.by_ref && t.kind == 1)
}

fn direct_base(m: &Model<'_>, child: u32, target: &MethodDef) -> Option<()> {
    if child == target.declaring_type || !instance(m, target) || !target.parameters.is_empty() {
        return None;
    }
    let derived = m.md.types.get(child as usize)?;
    let owner = target.declaring_type as usize;
    let base = m.md.types.get(owner)?;
    let parent = m.info(derived.parent_type as u32)?;
    let declared = m.info(base.byval_type as u32)?;
    // ELEMENT_TYPE_OBJECT has no definition on the TypeInfo; compare
    // its registered identity against the declaring type's byval_type.
    if derived.bitfield & 1 != 0
        || derived.flags & 0x20 != 0
        || base.flags & 0x120 != 0
        || base.generic_container != -1
        || parent.by_ref
        || declared.by_ref
        || !matches!(parent.kind, 0x12 | 0x1c)
        || parent.kind != declared.kind
        || parent.data != declared.data
        || (parent.kind == 0x12 && parent.definition != Some(target.declaring_type))
        || (parent.kind == 0x1c && parent.data != u64::from(target.declaring_type))
    {
        return None;
    }
    match target.flags & 7 {
        4..=6 => Some(()),
        2 | 3 if m.image_of_type.get(owner)? == m.image_of_type.get(child as usize)? => Some(()),
        _ => None,
    }
}

fn null_context(word: u32) -> bool {
    matches!(word, 0xaa1f03e1 | 0x2a1f03e1 | 0xd2800001 | 0x52800001)
}
fn copy(word: u32) -> bool {
    word == 0xd503201f || word & 0x7fe0_ffe0 == 0x2a00_03e0 || null_context(word)
}

impl Writer<'_> {
    pub(super) fn base_initializer(&self) -> Option<usize> {
        let m = self.model;
        let caller = m.md.methods.get(self.id)?;
        let entry = self.g.blocks.first()?;
        if !instance(m, caller) || !entry.preds.is_empty() {
            return None;
        }
        let mut context = false;
        for i in entry.ops.clone().take(24) {
            let s = &self.g.steps[i];
            match s.ins.flow {
                Flow::Jump(addr) | Flow::Call(addr) => {
                    if !context
                        || s.read(0).map(|id| self.analysis.root(id)) != Some(0)
                        || self.g.index.contains_key(&addr)
                        || s.outputs
                            .iter()
                            .any(|&(r, id)| r != MEM && self.g.uses[id as usize] != 0)
                    {
                        return None;
                    }
                    let target = m.md.methods.get(m.unique(addr)?)?;
                    direct_base(m, caller.declaring_type, target)?;
                    return Some(i);
                }
                Flow::Next => {}
                _ => return None,
            }
            if s.written(1).is_some() {
                context = null_context(s.ins.word);
            }
            // Copies, NOP, or sub sp,sp,#imm.
            if copy(s.ins.word) || s.ins.word & 0xff80_03ff == 0xd100_03ff {
                continue;
            }
            // Only compiler saves proven private and dead by the stack
            // planner may precede the initializer. Field stores must stay put.
            if !matches!(s.ins.mnemonic.as_str(), "stp" | "str")
                || s.ins.memory.as_ref()?.base != "sp"
                || (0..crate::stack::layout(&s.ins)?.1)
                    .any(|n| self.stack.action(s.ins.pc, n) != Action::Drop)
            {
                return None;
            }
        }
        None
    }

    pub(super) fn forwarding_constructor(
        &self,
        s: &Step,
        allocated: Id,
        ty: i32,
        target_id: usize,
    ) -> Option<()> {
        let Flow::Call(addr) = s.ins.flow else {
            return None;
        };
        let m = self.model;
        let info = m.info(ty as u32)?;
        let owner = info.definition?;
        let d = m.md.types.get(owner as usize)?;
        if m.unique(addr) != Some(target_id)
            || info.kind != 0x12
            || info.by_ref
            || d.generic_container != -1
            || d.flags & 0x80 != 0
            || d.method_count > 512
        {
            return None;
        }
        direct_base(m, owner, m.md.methods.get(target_id)?)?;
        // The original sequence must pass a null hidden argument just as
        // the thunk does. No intervening effects, escaping stores or calls.
        let mut allocated_here = false;
        let mut context = None;
        for step in self.g.steps[..self.at].iter().rev().take(12) {
            if step.written(0) == Some(allocated) {
                allocated_here = true;
                break;
            }
            if !copy(step.ins.word) {
                return None;
            }
            if context.is_none() && step.written(1).is_some() {
                context = Some(null_context(step.ins.word));
            }
        }
        if !allocated_here || context != Some(true) {
            return None;
        }
        let start = d.method_start as usize;
        let end = d.method_start.checked_add(d.method_count)? as usize;
        let mut ctors =
            m.md.methods
                .get(start..end)?
                .iter()
                .enumerate()
                .filter(|(_, f)| f.name == ".ctor" && f.parameters.is_empty());
        let (index, ctor) = ctors.next()?;
        let id = start + index;
        if ctors.next().is_some()
            || ctor.declaring_type != owner
            || !instance(m, ctor)
            || (ctor.flags & 7 != 6 && m.md.methods[self.id].declaring_type != owner)
        {
            return None;
        }
        let (pc, body) = m.body(id, 2).ok()?;
        if m.unique(pc) != Some(id)
            || body.len() != 8
            || !null_context(u32::from_le_bytes(body[..4].try_into().ok()?))
        {
            return None;
        }
        let tail = u32::from_le_bytes(body[4..].try_into().ok()?);
        (crate::arm64::decode(tail, pc + 4).flow == Flow::Jump(addr)).then_some(())
    }
}

#[cfg(test)]
mod tests;
