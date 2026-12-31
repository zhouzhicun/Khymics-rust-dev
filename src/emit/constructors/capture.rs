//! A delegate constructor transports a metadata method and an object.
//! Recover a method group only for an exact closed signature and a known
//! receiver. Do not turn an open delegate into a closed one.
use super::*;
mod singleton;

fn target(m: &Model<'_>, caller: u32, id: usize) -> Option<String> {
    let f = m.md.methods.get(id)?;
    let owner = f.declaring_type;
    let d = m.md.types.get(owner as usize)?;
    // No virtual dispatch, boxing, generic substitution or special members.
    if f.flags & 0xc40 != 0
        || f.generic_container != -1
        || d.generic_container != -1
        || d.bitfield & 1 != 0
        || d.flags & 0x20 != 0
        || f.name.is_empty()
    {
        return None;
    }
    if owner != caller {
        let same = m.image_of_type.get(owner as usize)? == m.image_of_type.get(caller as usize)?;
        match f.flags & 7 {
            6 => (),
            3 | 5 if same => (),
            _ => return None,
        }
    }
    // C# normalization can merge distinct compiler-generated names.
    m.unique_callback_name(id)
}

impl Writer<'_> {
    // A capture read from a field can become a bound method group
    // after the same exact SSA value passed a full-width null check.
    // Never repeat the read or substitute a different closure instance.
    fn checked_capture(&self, rx: Id, ty: i32, receiver: &str) -> Option<()> {
        let m = self.model;
        let actual = m.info(ty as u32)?;
        let owner = actual.definition?;
        let declaring = m.md.methods.get(self.id)?.declaring_type;
        let class = m.md.types.get(owner as usize)?;
        let caller = m.md.types.get(declaring as usize)?;
        if class.flags & 7 != 1
            && declaring != owner
            && !(class.declaring_type >= 0
                && (caller.declaring_type == class.declaring_type
                    || m.info(class.declaring_type as u32)?.definition == Some(declaring)))
        {
            return None;
        }
        let (step, r) = self.g.steps[self.at.saturating_sub(64)..self.at]
            .iter()
            .rev()
            .find_map(|s| {
                s.outputs
                    .iter()
                    .find(|(_, id)| *id == rx)
                    .map(|&(r, _)| (s, r))
            })?;
        if step.ins.mnemonic != "ldr"
            || !step.ins.operands.first()?.starts_with('x')
            || step.ins.memory.as_ref()?.writeback
            || receiver != ident_of(r, rx)
        {
            return None;
        }
        let crate::infer::Access::Member(_, field) = self.analysis.access(m, step, 0, 8)? else {
            return None;
        };
        if field.ty != ty || field.width != 8 || self.managed_access(step, 0, 8).is_none() {
            return None;
        }
        let block = self.g.blocks.partition_point(|b| b.ops.end <= self.at);
        self.analysis
            .checked_receiver(self.g, block, rx)
            .then_some(())
    }

    pub(in crate::emit) fn delegate_group(
        &self,
        s: &Step,
        ty: i32,
        ctor: &MethodDef,
        args: &[String],
    ) -> Option<String> {
        let m = self.model;
        let [object, pointer] = ctor.parameters.as_slice() else {
            return None;
        };
        let [receiver, label] = args else { return None };
        let plain = |index: i32, kind| {
            m.info(index as u32)
                .is_some_and(|v| !v.by_ref && v.kind == kind)
        };
        if !instance(m, ctor)
            || m.info(ty as u32)?.definition != Some(ctor.declaring_type)
            || !plain(object.type_index, 0x1c)
            || !plain(pointer.type_index, 0x18)
        {
            return None;
        }
        let source = self.analysis.root(s.read(2)?);
        if !self.facts.fixed_methods.contains(&source)
            || self.g.uses[source as usize] != 1
            || self.facts.derefs.get(&source)? != label
        {
            return None;
        }
        let id = *self.facts.methods.get(&source)?;
        let callback = m.md.methods.get(id)?;
        let (invoke, _) = crate::infer::delegate_declaration(m, ty)?;
        crate::specialize::callback(m, ty, m.md.methods.get(invoke)?, callback)?;
        let caller = &m.md.methods[self.id];
        let name = target(m, caller.declaring_type, id)?;
        let owner = callback.declaring_type;
        let base = if callback.flags & 16 != 0 {
            // A closed static delegate would bind its first argument.
            if !matches!(receiver.as_str(), "0" | "(object)null") {
                return None;
            }
            bare(&m.typedef(owner).name)
        } else {
            let rx = self.analysis.root(s.read(1)?);
            let ty = self.analysis.ty(rx)?;
            let t = m.info(ty as u32)?;
            if t.kind != 0x12 || t.by_ref || t.definition != Some(owner) {
                return None;
            }
            if rx == 0
                && caller.flags & 16 == 0
                && caller.declaring_type == owner
                && receiver == "this"
            {
                "this".to_string()
            } else if self.values.get(rx as usize)? == receiver
                && (self.constructed.contains(&rx)
                    || self.readonly_receiver(rx, owner).is_some()
                    || self.checked_capture(rx, ty, receiver).is_some())
            {
                // Bind statically even when the SSA temporary is dynamic.
                format!("(({})(object)({receiver}))", m.ty(ty))
            } else {
                return None;
            }
        };
        Some(format!("{base}.{name}"))
    }
}
