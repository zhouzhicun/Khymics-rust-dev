//! An inlined constructor can copy the complete parent body, including
//! writes. A bare transfer to a distant ancestor is not sufficient evidence.
use super::*;

fn constant_writes_to_receiver(prefix: &[Step]) -> bool {
    // Apart from the original receiver, permit only constants in scratch
    // registers. No memory read, PC-relative materialization, frame, or
    // use of an incoming MethodInfo may depend on the entry address.
    let mut defined = 0u32;
    let mut cleared = false;
    let mut stored = false;
    for step in prefix {
        let w = step.ins.word;
        let r = w & 31;
        if null_context(w) {
            cleared = true;
        } else if (8..=17).contains(&r)
            && matches!(w & 0x7f800000, 0x12800000 | 0x52800000)
            && step.ins.mnemonic != ".word"
        {
            defined |= 1 << r;
        } else if matches!(
            w & 0xffc003e0,
            0x39000000 | 0x79000000 | 0xb9000000 | 0xf9000000
        ) && defined & (1 << r) != 0
            && ((w >> 10) & 4095) << (w >> 30) >= 16
        {
            stored = true;
        } else {
            return false;
        }
    }
    stored && cleared
}

impl Writer<'_> {
    pub(in crate::emit) fn copied_parent(&self) -> Option<()> {
        let m = self.model;
        let caller = m.md.methods.get(self.id)?;
        let steps = &self.g.steps;
        if !(4..=16).contains(&steps.len())
            || !instance(m, caller)
            || !caller.parameters.is_empty()
            || self.g.blocks.len() != 1
            || !self.g.blocks[0].preds.is_empty()
            || m.addresses[self.id] != Some(steps[0].ins.pc)
        {
            return None;
        }
        let (jump, prefix) = steps.split_last()?;
        let Flow::Jump(to) = jump.ins.flow else {
            return None;
        };
        if jump.read(0) != Some(0)
            || self.g.index.contains_key(&to)
            || !constant_writes_to_receiver(prefix)
        {
            return None;
        }
        let child = caller.declaring_type;
        let derived = m.md.types.get(child as usize)?;
        let owner = m.info(derived.parent_type as u32)?.definition?;
        let d = m.md.types.get(owner as usize)?;
        if derived.generic_container != -1 || d.method_count > 512 {
            return None;
        }
        let start = d.method_start as usize;
        let end = d.method_start.checked_add(d.method_count)? as usize;
        let mut candidates =
            m.md.methods
                .get(start..end)?
                .iter()
                .enumerate()
                .filter(|(_, f)| f.name == ".ctor" && f.parameters.is_empty());
        let (index, ctor) = candidates.next()?;
        if candidates.next().is_some() || ctor.declaring_type != owner {
            return None;
        }
        direct_base(m, child, ctor)?;
        let id = start + index;
        let (pc, body) = m.body(id, steps.len()).ok()?;
        if m.unique(pc) != Some(id) || body.len() != steps.len() * 4 {
            return None;
        }
        let (last, words) = body.as_chunks::<4>().0.split_last()?;
        if !words
            .iter()
            .zip(prefix)
            .all(|(w, s)| u32::from_le_bytes(*w) == s.ins.word)
            || crate::helpers::destination(
                pc.checked_add((words.len() * 4) as u64)?,
                u32::from_le_bytes(*last),
                false,
            ) != Some(to)
        {
            return None;
        }
        // Both copies end in the very same ancestor call. Invoke the
        // immediate parent once so its stores and that call stay ordered.
        let target = m.unique(to)?;
        let ancestor = m.md.methods.get(target)?;
        if m.addresses[target] != Some(to)
            || !ancestor.parameters.is_empty()
            || !instance(m, ancestor)
            || ancestor.declaring_type == child
            || ancestor.declaring_type == owner
        {
            return None;
        }
        let mut at = owner;
        for _ in 0..8 {
            if direct_base(m, at, ancestor).is_some() {
                return Some(());
            }
            let t = m.info(m.md.types.get(at as usize)?.parent_type as u32)?;
            if t.kind != 0x12 || t.by_ref {
                return None;
            }
            at = t.definition?;
            if at == child || at == owner {
                return None;
            }
        }
        None
    }
}
