//! An AAPCS64 homogeneous floating-point aggregate uses one scalar
//! register per component, regardless of LDP/STP grouping.
use super::*;

fn lane_map(ops: &[Step], bits: u8, lanes: u8, store: bool) -> Option<i64> {
    if !(1..=4).contains(&lanes) || !matches!(bits, 32 | 64) {
        return None;
    }
    let size = i64::from(bits / 8);
    let mut next = 0;
    let mut start = None;
    for s in ops {
        let ins = &s.ins;
        let mem = ins.memory.as_ref()?;
        let (bytes, count) = crate::stack::layout(ins)?;
        if mem.base != "x0"
            || mem.index.is_some()
            || mem.writeback
            || mem.post_index
            || bytes != size
            || !matches!(
                (store, ins.mnemonic.as_str()),
                (false, "ldr" | "ldur" | "ldp") | (true, "str" | "stur" | "stp")
            )
            || mem.offset != *start.get_or_insert(mem.offset) + i64::from(next) * size
        {
            return None;
        }
        for op in ins.operands.get(..count)? {
            if next >= lanes
                || !op.starts_with(if bits == 32 { 's' } else { 'd' })
                || reg(op)? != V0 + next
            {
                return None;
            }
            next += 1;
        }
    }
    (next == lanes).then_some(start?)
}

impl Writer<'_> {
    pub(super) fn float_transfer(&self, ops: &[Step], owner: i32) -> Option<Code> {
        let m = self.model;
        let f = &m.md.methods[self.id];
        let result = m.info(f.return_type as u32)?;
        let (ty, store) = match f.parameters.as_slice() {
            [] => (f.return_type, false),
            [p] if result.kind == 1 && !result.by_ref => (p.type_index, true),
            _ => return None,
        };
        let (bits, lanes) = m.hfa(ty)?;
        let off = lane_map(ops, bits, lanes, store)?;
        let width = i64::from(bits / 8) * i64::from(lanes);
        if off < 16 || off.checked_add(width)? > i64::from(m.boxed_size(f.declaring_type)?) {
            return None;
        }
        let target = path(m, owner, off, Leaf::Exact(ty), width, store).or_else(|| {
            let place = crate::semantic::memory::Address::plain(0)
                .plus(off)?
                .lane(width, 0)?;
            let (parent, field) =
                crate::semantic::aggregate::inherited_record(m, owner, place, store)?;
            if field.offset != off || field.width != width {
                return None;
            }
            path(m, parent, off, Leaf::Exact(ty), width, store)
        })?;
        let mut c = Code::default();
        c.exit = Some(if store {
            let (V0, label, _) = m.params(f).pop()? else {
                return None;
            };
            c.body.push(format!("{target} = {label};"));
            "return;".into()
        } else {
            format!("return {target};")
        });
        Some(c)
    }
}

impl Writer<'_> {
    // Preserve each access in place for a partial transfer, or when
    // separate scalar arguments initialize adjacent nested components.
    pub(in crate::emit::packed) fn float_leaf(
        &mut self,
        s: &Step,
        n: usize,
        bytes: i64,
        span: &Span,
        c: &mut Code,
    ) -> Option<()> {
        let m = self.model;
        let f = &m.md.methods[self.id];
        let owner = m.typedef(f.declaring_type);
        let offset = span.fields.first()?.offset.checked_add(span.delta)?;
        if f.flags & 16 != 0
            || owner.bitfield & 1 != 0
            || self.analysis.ty(0)? != owner.byval_type
            || offset.checked_add(bytes)? > i64::from(m.boxed_size(f.declaring_type)?)
        {
            return None;
        }
        let r = reg(s.ins.operands.get(n)?)?;
        let bits = u8::try_from(bytes * 8).ok()?;
        let store = s.ins.op == Op::Store;
        let text = path(m, owner.byval_type, offset, Leaf::Float, bytes, store)?;
        if store {
            let value = self.stored_scalar(s, r, bits)?;
            let ty = if bits == 32 { "float" } else { "double" };
            c.body.push(format!("{text} = ({ty})({value});"));
        } else {
            if *self
                .scalar_views
                .get_or_init(|| scalar::scalar_views(self.g, m, self.id))
                .get(&s.written(r)?)?
                != bits
            {
                return None;
            }
            self.assign(s, r, text, true, c);
        }
        Some(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    fn check(words: &[u32], bits: u8, n: u8, store: bool) -> Option<i64> {
        let code = words
            .iter()
            .copied()
            .chain([0xd65f03c0])
            .flat_map(u32::to_le_bytes)
            .collect::<Vec<_>>();
        let g = Graph::build(0x4000, &code, |_| 0, 3).unwrap();
        lane_map(&g.steps[..words.len()], bits, n, store)
    }
    #[test]
    fn hfa_needs_all_consecutive_fields_in_register_order() {
        let loads = [0xbd410400, 0xbd410801, 0xbd410c02, 0xbd411003];
        assert_eq!(check(&loads, 32, 4, false), Some(260));
        assert_eq!(check(&[0x2d0e0400, 0x2d0f0c02], 32, 4, true), Some(112));
        assert_eq!(check(&[0x6d410400], 64, 2, false), Some(16));
        for (i, bad) in [
            (0, 0xbd410420),
            (1, 0xbd410802),
            (2, 0xbd010c02),
            (3, 0xbd410c03),
            (3, 0xfd411003),
        ] {
            let mut alt = loads;
            alt[i] = bad;
            assert_eq!(check(&alt, 32, 4, false), None);
        }
        assert_eq!(check(&loads[..3], 32, 4, false), None);
        assert_eq!(check(&loads, 32, 3, false), None);
        assert_eq!(check(&[0x2d0e0400, 0x2d0f0803], 32, 4, true), None);
        assert_eq!(check(&[0x2d8e0400], 32, 2, true), None);
    }
}
