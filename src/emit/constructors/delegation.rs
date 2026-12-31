//! Restore a tail transfer to a longer overload on the same receiver.
//! Requiring strictly increasing arity excludes cycles between reconstructed
//! initializers. Only register copies and typed immediate arguments qualify.
use super::*;

fn scalar(m: &Model<'_>, idx: i32) -> Option<crate::native::TypeInfo> {
    let ty = m.info(idx as u32)?;
    if ty.by_ref
        || !matches!(ty.kind, 2..=11 | 14 | 0x12 | 0x1c | 0x1d)
        || !crate::layout::closed_element(m, ty)
    {
        return None;
    }
    Some(ty)
}

fn immediate(m: &Model<'_>, idx: i32, w: u32) -> Option<String> {
    let kind = scalar(m, idx)?.kind;
    let value = if null_context((w & !31) | 1) {
        0
    } else if w & 0xffe00000 == 0x52800000 {
        ((w >> 5) & 0xffff) as i32
    } else if w & 0xffe00000 == 0x12800000 {
        !(((w >> 5) & 0xffff) as i32)
    } else {
        return None;
    };
    match kind {
        2 if matches!(value, 0 | 1) => Some((value == 1).to_string()),
        8 => Some(value.to_string()),
        9 if value == -1 => Some("uint.MaxValue".into()),
        9 => Some(format!("{}U", value as u32)),
        14 | 0x12 | 0x1c | 0x1d if value == 0 => Some(format!("({})null", m.ty(idx))),
        _ => None,
    }
}

impl Writer<'_> {
    pub(super) fn delegating_tail(&self) -> Option<(usize, String)> {
        let m = self.model;
        let caller = m.md.methods.get(self.id)?;
        let [block] = self.g.blocks.as_slice() else {
            return None;
        };
        if !(2..=12).contains(&block.ops.len()) {
            return None;
        }
        let last = block.ops.clone().next_back()?;
        let call = &self.g.steps[last];
        let Flow::Jump(addr) = call.ins.flow else {
            return None;
        };
        let id = m.unique(addr)?;
        let target = m.md.methods.get(id)?;
        let owner = m.md.types.get(caller.declaring_type as usize)?;
        let n = target.parameters.len();
        if caller.declaring_type != target.declaring_type
            || self.id == id
            || !instance(m, target)
            || owner.bitfield & 1 != 0
            || owner.flags & 0x20 != 0
            || owner.generic_container != -1
            || owner.method_count > 512
            || n <= caller.parameters.len()
            || n > 6
            || self.g.index.contains_key(&addr)
            || m.addresses.get(id)? != &Some(addr)
            || call.read(0) != Some(0)
            || !caller
                .parameters
                .iter()
                .all(|p| scalar(m, p.type_index).is_some())
            || call
                .outputs
                .iter()
                .any(|&(r, id)| r != MEM && self.g.uses[id as usize] != 0)
        {
            return None;
        }
        let start = owner.method_start as usize;
        let end = owner.method_start.checked_add(owner.method_count)? as usize;
        let methods = m.md.methods.get(start..end)?;
        if !(start..end).contains(&self.id)
            || !(start..end).contains(&id)
            || methods
                .iter()
                .filter(|f| f.name == ".ctor" && same_signature(m, f, target))
                .count()
                != 1
        {
            return None;
        }
        let prefix = &self.g.steps[block.ops.start..last];
        let mut cleared = false;
        for step in prefix {
            let w = step.ins.word;
            let reg = (w & 31) as usize;
            if reg == 0 || reg > n + 1 || step.ins.flow != Flow::Next {
                return None;
            }
            if reg == n + 1 {
                if cleared || !null_context((w & !31) | 1) {
                    return None;
                }
                cleared = true;
            } else if w & 0xffe0ffe0 != 0xaa0003e0
                && immediate(m, target.parameters[reg - 1].type_index, w).is_none()
            {
                return None;
            }
        }
        if !cleared && !Graph::unused_context(m, addr, (n + 1) as Reg) {
            return None;
        }
        let mut args = Vec::with_capacity(n);
        for (i, p) in target.parameters.iter().enumerate() {
            let reg = (i + 1) as Reg;
            let value = call.read(reg)?;
            let src = self.analysis.root(value) as usize;
            let ty = scalar(m, p.type_index)?;
            if (1..=caller.parameters.len()).contains(&src) {
                let input = scalar(m, self.argument_types[src]?)?;
                if (input.kind, input.data, input.definition) != (ty.kind, ty.data, ty.definition) {
                    return None;
                }
                args.push(self.values[src].clone());
            } else {
                let step = prefix.iter().find(|op| op.written(reg) == Some(value))?;
                args.push(immediate(m, p.type_index, step.ins.word)?);
            }
        }
        Some((last, format!(" : this({})", args.join(", "))))
    }
}
