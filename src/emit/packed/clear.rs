//! Fold a run of ordinary zero stores only if it covers one entire
//! record, including padding. Stop at any intervening instruction.
use super::*;

fn zero_store(s: &Step) -> Option<i64> {
    let ins = &s.ins;
    let mem = ins.memory.as_ref()?;
    if !matches!(ins.mnemonic.as_str(), "str" | "stur" | "stp")
        || mem.index.is_some()
        || mem.post_index
        || mem.writeback
    {
        return None;
    }
    let (bytes, count) = crate::stack::layout(ins)?;
    let zero = match bytes {
        4 => "wzr",
        8 => "xzr",
        _ => return None,
    };
    ins.operands
        .get(..count)?
        .iter()
        .all(|op| op == zero)
        .then_some(bytes * count as i64)
}

// The compiler can schedule independent stores in any order. Reject a
// gap, repeated byte or write beyond the field even if the sizes add up.
fn cover(mask: u64, start: i64, bytes: i64, width: i64) -> Option<u64> {
    if start < 0
        || !(1..=16).contains(&bytes)
        || !(1..=64).contains(&width)
        || start.checked_add(bytes)? > width
    {
        return None;
    }
    let bits = ((1u64 << bytes) - 1) << start;
    (mask & bits == 0).then_some(mask | bits)
}

impl Writer<'_> {
    fn clear_out_value(&self, ops: &[Step]) -> Option<(usize, String)> {
        let first = ops.first()?;
        let base = first.read(reg(&first.ins.memory.as_ref()?.base)?)?;
        let input = self.analysis.root(base);
        if input > 7 || self.constants.stored_bits(first, 0)? != 0 {
            return None;
        }
        let m = self.model;
        let (_, name, ty) = m
            .params(&m.md.methods[self.id])
            .into_iter()
            .find(|(r, _, _)| u32::from(*r) == input)?;
        let param = m.info(ty as u32)?;
        if param.attributes & 3 != 2 || param.kind != 0x11 {
            return None;
        }
        let t = m.info(crate::layout::referenced_struct(m, param)? as u32)?;
        let width = crate::layout::width(m, t)?;
        if !crate::layout::complete_value(m, t, width) {
            return None;
        }
        let count = crate::semantic::aggregate::zero_fill(ops, base, width, |s, n| {
            self.constants.stored_bits(s, n) == Some(0)
        })?;
        if count < 2
            || ops[..count].iter().enumerate().any(|(i, s)| {
                self.stack.get(&s.ins.pc).is_some()
                    || self
                        .constructor_steps
                        .is_some_and(|steps| steps.contains(&(self.at + i)))
            })
        {
            return None;
        }
        Some((count, format!("{name} = default;")))
    }
    pub(in crate::emit) fn clear_record(&self, ops: &[Step]) -> Option<(usize, String)> {
        let first = ops.first()?;
        if let Some(stmt) = self.clear_out_value(ops) {
            return Some(stmt);
        }
        let len = zero_store(first)?;
        zero_store(ops.get(1)?)?;
        let m = self.model;
        let span = self.analysis.span(m, first, 0, len)?;
        let [field] = span.fields.as_slice() else {
            return None;
        };
        if span.root != 0 || field.width <= len || field.width > 64 {
            return None;
        }
        // A second field overlapping a later byte would make the
        // managed assignment ambiguous even with a unique first piece.
        let owner = m.typedef(m.md.methods[self.id].declaring_type);
        if crate::infer::container(
            crate::layout::fields(m, owner.byval_type)?,
            field.offset,
            field.width,
        )?
        .number
            != field.number
        {
            return None;
        }
        let mut mask = 0;
        for (i, s) in ops.iter().take(8).enumerate() {
            let size = zero_store(s)?;
            if self.stack.get(&s.ins.pc).is_some()
                || self
                    .constructor_steps
                    .is_some_and(|steps| steps.contains(&(self.at + i)))
            {
                return None;
            }
            let part = self.analysis.span(m, s, 0, size)?;
            if part.root != 0 || !matches!(part.fields.as_slice(),[f] if f.number==field.number) {
                return None;
            }
            mask = cover(mask, part.delta, size, field.width)?;
            if i64::from(mask.count_ones()) == field.width {
                let (name, _) = self.record_member(field, true)?;
                return Some((i + 1, format!("this.{name} = default;")));
            }
        }
        None
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn zero_store_never_hides_other_writes_or_updates() {
        let check = |word: u32| {
            let code = [word, 0xd65f03c0]
                .into_iter()
                .flat_map(u32::to_le_bytes)
                .collect::<Vec<_>>();
            let g = Graph::build(0x4000, &code, |_| 0, 3).unwrap();
            zero_store(&g.steps[0])
        };
        assert_eq!(check(0xa9017c1f), Some(16));
        assert_eq!(check(0xf900081f), Some(8));
        assert_eq!(check(0xb900101f), Some(4));
        for other in [
            0xa9017c01, 0xa901001f, 0xa9817c1f, 0xf840841f, 0xf940081f, 0xf9000801,
        ] {
            assert_eq!(check(other), None);
        }
    }
    #[test]
    fn zero_fill_needs_a_partition_even_for_tail_padding() {
        let mask = cover(0, 12, 8, 20).unwrap();
        assert!(cover(mask, 8, 8, 20).is_none());
        assert!(cover(mask, 16, 8, 20).is_none());
        assert!(cover(mask, -4, 4, 20).is_none());
        let mask = cover(mask, 0, 8, 20).unwrap();
        assert_eq!(mask.count_ones(), 16);
        assert_eq!(cover(mask, 8, 4, 20).unwrap().count_ones(), 20);
        assert_eq!(cover(0, 48, 16, 64).unwrap().count_ones(), 16);
        assert!(cover(0, i64::MAX, 8, 16).is_none());
    }
}
