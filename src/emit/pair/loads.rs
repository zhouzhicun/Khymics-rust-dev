//! Two adjacent LDR/LDURs may supply the same aggregate as an LDP.
//! The managed read must execute at the first load. A later call,
//! branch, or store cannot be crossed by either source read.
use super::*;

impl Writer<'_> {
    pub(super) fn split_load(&mut self, a: &Step, rest: &[Step], c: &mut Code) -> Option<()> {
        let (b, after) = rest.split_first()?;
        let part = |s: &Step| {
            let mem = s.ins.memory.as_ref()?;
            if s.ins.op != Op::Load
                || !matches!(s.ins.mnemonic.as_str(), "ldr" | "ldur")
                || mem.index.is_some()
                || mem.writeback
                || mem.post_index
                || self.stack.get(&s.ins.pc).is_some()
            {
                return None;
            }
            let operand = s.ins.operands.first()?;
            let r = reg(operand)?;
            let value = s.written(r)?;
            if !operand.starts_with(['x', 'w'])
                || r >= 8
                || self.g.uses[value as usize] != 1
                || self.stack.silent(value)
                || self.consumed.contains(&value)
                || self.facts.slots.contains_key(&value)
                || self.facts.derefs.contains_key(&value)
            {
                return None;
            }
            Some((
                r,
                value,
                self.analysis.root(s.read(reg(&mem.base)?)?),
                mem.offset,
                crate::stack::layout(&s.ins)?.0,
            ))
        };
        let x = part(a)?;
        let y = part(b)?;
        let (lo, hi, low) = if x.0 < y.0 { (x, y, a) } else { (y, x, b) };
        if hi.0 != lo.0 + 1
            || lo.2 != hi.2
            || lo.3.checked_add(8)? != hi.3
            || lo.4 != 8
            || a.read(MEM)? != b.read(MEM)?
        {
            return None;
        }
        let next = after.iter().take(12).find(|s| s.ins.flow != Flow::Next)?;
        if next.read(lo.0) != Some(lo.1) || next.read(hi.0) != Some(hi.1) {
            return None;
        }
        let m = self.model;
        let ty = match next.ins.flow {
            Flow::Return if lo.0 == 0 => m.md.methods.get(self.id)?.return_type,
            Flow::Call(addr) | Flow::Jump(addr) => {
                let mid = m.unique(addr)?;
                if m.helpers.contains_key(&addr)
                    || self.analysis.specialized.contains_key(&next.ins.pc)
                    || matches!(next.ins.flow, Flow::Jump(_))
                        && (self.g.index.contains_key(&addr)
                            || m.return_reg(self.id).is_some() && !self.tail_result(next, mid))
                {
                    return None;
                }
                m.params(m.md.methods.get(mid)?)
                    .into_iter()
                    .find(|(r, name, _)| *r == lo.0 && name != "this")?
                    .2
            }
            _ => return None,
        };
        let size = i64::from(m.pair_size(ty)?);
        if size != 8 + hi.4 {
            return None;
        }
        let crate::infer::Access::Member(root, field) = self.analysis.access(m, low, 0, size)?
        else {
            return None;
        };
        let t = m.info(ty as u32)?;
        let f = m.info(field.ty as u32)?;
        if t.by_ref || f.by_ref || t.kind != f.kind || t.data != f.data {
            return None;
        }
        let owner = m.info(self.analysis.ty(root)? as u32)?.definition?;
        let class = m.md.types.get(owner as usize)?;
        let index = u32::try_from(field.number).ok()?;
        if index < class.field_start || index >= class.field_start.checked_add(class.field_count)? {
            return None;
        }
        let caller = m.md.methods.get(self.id)?.declaring_type;
        let flags = m
            .info(m.md.fields.get(field.number)?.type_index as u32)?
            .attributes
            & 7;
        if flags != 6
            && owner != caller
            && !(matches!(flags, 3 | 5)
                && m.image_of_type.get(owner as usize)? == m.image_of_type.get(caller as usize)?)
        {
            return None;
        }
        let receiver = self.values.get(root as usize)?;
        if receiver.is_empty() {
            return None;
        }
        let text = format!(
            "{}.{}",
            guarded(receiver),
            ident(&m.md.fields.get(field.number)?.name)
        );
        self.assign(a, x.0, text, true, c);
        let value = self.values[x.1 as usize].clone();
        self.aggregates.insert(lo.1, (ty, value.clone()));
        for (lane, word_id) in [lo.1, hi.1].into_iter().enumerate() {
            self.parts.insert(word_id, (lo.1, lane as u8));
            self.values[word_id as usize] = word(m, self.id, ty, &value, lane as u8);
        }
        self.consumed.insert(y.1);
        Some(())
    }
}
