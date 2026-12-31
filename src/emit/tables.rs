//! Data tables have no branch targets. Require both a bounded index and
//! immutable data, and never read past the proved range of possible rows.
use super::*;

fn table<'a>(
    native: &crate::native::Native<'a>,
    va: u64,
    bytes: usize,
    count: usize,
) -> Option<&'a [u8]> {
    if !(2..=32).contains(&count) || !matches!(bytes, 4 | 8) || !va.is_multiple_of(bytes as u64) {
        return None;
    }
    native.readonly(va, bytes.checked_mul(count)?)
}

fn word_type(m: &Model<'_>, ty: i32) -> Option<(bool, bool)> {
    let t = m.info(ty as u32)?;
    if t.by_ref {
        return None;
    }
    let kind = if t.kind == 0x11 {
        m.info(crate::infer::enum_storage(m, ty)? as u32)?.kind
    } else {
        t.kind
    };
    matches!(kind, 8 | 9).then_some((kind == 9, t.kind == 0x11))
}

impl Writer<'_> {
    pub(super) fn two_way_scalar(&self, s: &Step) -> Option<(Reg, String)> {
        // LDR S/D,[Xn,Wm,UXTW #scale]. The predicate is attached to
        // the exact 0/1 SSA definition, not to a register name.
        let bytes = match s.ins.word & 0xffe0_fc00 {
            0xbc60_5800 => 4,
            0xfc60_5800 => 8,
            _ => return None,
        };
        let dst = reg(s.ins.operands.first()?)?;
        let id = s.written(dst)?;
        let &va = self.facts.indexed_data.get(&id)?;
        let index = reg(s.ins.memory.as_ref()?.index.as_deref()?)?;
        let predicate = self.bool_masks.get(&s.read(index)?)?;
        let data = table(&self.model.native, va, bytes, 2)?;
        let literal = |chunk: &[u8]| {
            let mut value = [0u8; 8];
            value[..bytes].copy_from_slice(chunk);
            crate::fold::Constants::float_literal(u64::from_le_bytes(value).into(), bytes as i64)
        };
        let zero = literal(&data[..bytes])?;
        let one = literal(&data[bytes..])?;
        if self
            .scalar_views
            .get_or_init(|| scalar::scalar_views(self.g, self.model, self.id))
            .get(&id)
            .copied()
            != Some((bytes * 8) as u8)
        {
            return None;
        }
        Some((dst, format!("({predicate} ? {one} : {zero})")))
    }

    pub(super) fn guarded_word_table(&self) -> Option<String> {
        let g = self.g;
        let [head, hit, miss] = g.blocks.as_slice() else {
            return None;
        };
        if !head.preds.is_empty()
            || hit.preds != [0]
            || head.edges != [miss.start, hit.start]
            || !miss.edges.is_empty()
        {
            return None;
        }
        let [prefix @ .., cmp, branch] = &g.steps[head.ops.clone()] else {
            return None;
        };
        let [page, add, load, exit @ ..] = &g.steps[hit.ops.clone()] else {
            return None;
        };
        if branch.ins.mnemonic!="b.hi" || branch.read(FLAGS)!=cmp.written(FLAGS)
           || cmp.ins.word & 0xffc0_001f != 0x7100_001f // CMP Wn,#imm12
           || page.ins.mnemonic!="adrp" || add.ins.word & 0xffc0_0000 != 0x9100_0000
           || load.ins.word & 0xffe0_fc1f != 0xb860_5800
        // LDR W0,[Xn,Wm,UXTW #2]
        {
            return None;
        }
        let base = reg(&load.ins.memory.as_ref()?.base)?;
        let page_reg = reg(page.ins.operands.first()?)?;
        if page_reg >= 31
            || base >= 31
            || add.read(page_reg)? != page.written(page_reg)?
            || load.read(base)? != add.written(base)?
        {
            return None;
        }
        let index = ((load.ins.word >> 16) & 31) as Reg;
        let key = load.read(index)?;
        if cmp.read(index)? != key {
            return None;
        }
        let (input, bias) = match prefix {
            [] => (key, 0),
            [sub]
                if sub.ins.word & 0xffc0_0000 == 0x5100_0000 && sub.written(index) == Some(key) =>
            {
                (
                    sub.read(((sub.ins.word >> 5) & 31) as Reg)?,
                    (sub.ins.word >> 10) & 4095,
                )
            }
            _ => return None,
        };
        let input = usize::try_from(input).ok()?;
        let source = (*self.argument_types.get(input)?)?;
        word_type(self.model, source)?;
        let arg = self.values.get(input)?;
        if arg.is_empty() {
            return None;
        }
        let ty = self.model.md.methods[self.id].return_type;
        let (unsigned, is_enum) = word_type(self.model, ty)?;
        let render = |raw: u32| {
            if !is_enum
                && let Some(name) =
                    crate::named::exact(if unsigned { 9 } else { 8 }, u64::from(raw))
            {
                return name.to_owned();
            }
            let number = if unsigned {
                format!("{raw}U")
            } else {
                (raw as i32).to_string()
            };
            if is_enum {
                format!("({})({number})", self.model.ty(ty))
            } else {
                number
            }
        };
        let result = load.written(0)?;
        let default = match (exit, &g.steps[miss.ops.clone()]) {
            ([ret], [fallback, end])
                if ret.ins.word == 0xd65f03c0
                    && ret.read(0) == Some(result)
                    && end.ins.word == 0xd65f03c0
                    && end.read(0)? == fallback.written(0)?
                    && hit.edges.is_empty()
                    && miss.preds == [0] =>
            {
                let w = fallback.ins.word;
                let imm = ((w >> 5) & 0xffff) << ((w >> 17) & 16);
                render(match w & 0xff80_001f {
                    0x5280_0000 => imm,
                    0x1280_0000 => !imm,
                    _ => return None,
                })
            }
            ([], [end])
                if end.ins.word == 0xd65f03c0
                    && hit.edges == [miss.start]
                    && miss.preds == [0, 1]
                    && source == ty =>
            {
                let p = miss
                    .phis
                    .iter()
                    .find(|p| p.reg == 0 && Some(p.id) == end.read(0))?;
                if p.args != [(Some(0), input as Id), (Some(1), result)] {
                    return None;
                }
                arg.clone()
            }
            _ => return None,
        };
        let &addr = self.facts.indexed_data.get(&result)?;
        let count = ((cmp.ins.word >> 10) & 4095) as usize + 1;
        let data = table(&self.model.native, addr, 4, count)?;
        let bias = if bias == 0 {
            String::new()
        } else {
            format!(" - {bias}U")
        };
        let mut text = format!(
            "{}\n{{\n    return unchecked((uint){arg}{bias}) switch\n    {{\n",
            self.model.signature(self.id)
        );
        for (i, row) in data.as_chunks::<4>().0.iter().enumerate() {
            let value = render(u32::from_le_bytes(*row));
            writeln!(text, "        {i}U => {value},").ok()?;
        }
        writeln!(text, "        _ => {default}\n    }};\n}}").ok()?;
        Some(text)
    }
}

#[cfg(test)]
mod tests;
