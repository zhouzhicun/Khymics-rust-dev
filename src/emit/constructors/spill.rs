//! A direct constructor can take a literal saved for reuse by its
//! caller. Keep the spill before the constructor, including on throws.
//! Only a private, unobservable local may precede allocation this way.
use super::*;

impl Writer<'_> {
    pub(in crate::emit) fn literal_spill(
        &self,
        call: &Step,
        id: usize,
        allocated: Id,
        ty: i32,
        line: &str,
    ) -> Option<String> {
        let Flow::Call(target) = call.ins.flow else {
            return None;
        };
        let m = self.model;
        let ctor = &m.md.methods[id];
        let owner = ctor.declaring_type;
        let info = m.info(ty as u32)?;
        let d = m.typedef(owner);
        let [param] = ctor.parameters.as_slice() else {
            return None;
        };
        let arg = m.info(param.type_index as u32)?;
        let (load, store, bits) = match arg.kind {
            12 => (0xbd40_0000, 0xbd00_03e0, 32),
            13 => (0xfd40_0000, 0xfd00_03e0, 64),
            _ => return None,
        };
        let caller = m.md.methods[self.id].declaring_type;
        inline::visible(m, owner, caller)?;
        if arg.by_ref
            || info.by_ref
            || info.kind != 0x12
            || info.definition != Some(owner)
            || d.flags & 0xa0 != 0
            || d.bitfield & 1 != 0
            || d.generic_container != -1
            || !instance(m, ctor)
            || ctor.flags & 7 != 6 && caller != owner
            || m.unique(target) != Some(id)
            || m.addresses.get(id)? != &Some(target)
            || call.read(0)? != allocated
            || call
                .outputs
                .iter()
                .any(|&(r, v)| r != MEM && self.g.uses[v as usize] != 0)
        {
            return None;
        }
        let spill = self.g.steps.get(self.at.checked_sub(1)?)?;
        let Action::Save(k) = self.stack.action(spill.ins.pc, 0) else {
            return None;
        };
        let value = call.read(V0)?;
        let literal = self.constants.scalar_float(value, bits)?;
        if self.stack.typed.contains_key(&k)
            || self.stack.get(&spill.ins.pc).is_none()
            || spill.ins.word & 0xffc0_03ff != store
            || spill.read(V0)? != value
            || spill.written(MEM)? != call.read(MEM)?
            || line != format!("__stack{k} = {literal};")
        {
            return None;
        }
        // Save only proves privacy on ordinary paths. If allocation
        // fails, a local handler could still observe the earlier write.
        // Both calls and all intervening instructions must lie in one
        // exact function frame with no language-specific exception data.
        let entry = m.addresses.get(self.id).copied().flatten()?;
        let frame = m.native.function_frame(entry)?;
        if frame.start != entry
            || frame.has_lsda()
            || self.g.steps.first()?.ins.pc != entry
            || call.ins.pc.checked_add(4)? > frame.end
            || spill.ins.pc.checked_add(4)? != call.ins.pc
        {
            return None;
        }
        // A pool LDR is a literal only with fixed read-only provenance
        // (usage::literal_bits). No intervening stores, escapes or calls.
        let mut pool = false;
        let mut next = spill.ins.pc;
        for op in self.g.steps[..self.at - 1].iter().rev().take(8) {
            if op.ins.pc < entry || op.ins.pc.checked_add(4)? != next {
                return None;
            }
            next = op.ins.pc;
            if op.written(0) == Some(allocated) {
                return (pool && op.written(MEM)? == spill.read(MEM)?).then_some(literal);
            }
            let word = op.ins.word;
            if word & 0xffc0_001f == load
                && op.written(V0)? == value
                && self.facts.derefs.get(&value)? == &literal
                && !pool
            {
                pool = true;
            } else if word & 0x9f00_0000 != 0x9000_0000 && !copy(word) {
                return None;
            }
        }
        None
    }
}
