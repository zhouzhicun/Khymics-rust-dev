//! Only a private, same-width FMOV to an integer has a single-lane
//! contract. BSL and vector spills must retain the complete mask.
use super::*;
use crate::arm64::FloatMask;

fn transfer(g: &Graph, i: usize) -> Option<FloatMask> {
    let ins = g.steps.get(i)?;
    let mask = FloatMask::decode(ins.ins.word)?;
    let next = g.steps.get(i + 1)?;
    if !matches!(ins.ins.mnemonic.as_str(), "fcmgt" | "fcmge" | "fcmeq")
        || next.ins.mnemonic != "fmov"
    {
        return None;
    }
    let expected = if mask.width == 32 {
        0x1e26_0000
    } else {
        0x9e66_0000
    };
    let r = V0 + mask.result;
    let id = ins.written(r)?;
    if next.ins.word & !31 != expected | (u32::from(mask.result) << 5)
        || g.index.contains_key(&next.ins.pc)
        || next.ins.pc != ins.ins.pc.checked_add(4)?
        || next.read(r)? != id
        || g.uses[id as usize] != 1
        || next.ins.word & 31 == 31
    {
        return None;
    }
    Some(mask)
}

impl Writer<'_> {
    fn mask_lane(&self, s: &Step, r: Reg, width: u8) -> String {
        let kind = if width == 32 { "s" } else { "d" };
        let ty = if width == 32 { "float" } else { "double" };
        let v = self.get(s, r);
        if let Some(x) = self.raw_lane(s, r, kind, 0) {
            return x;
        }
        if let Some(id) = s.read(r) {
            if self.float_pairs.contains(&id) && width == 32 {
                return format!("{v}.X");
            }
            if id == Id::from(r)
                && self
                    .model
                    .abi_inputs(&self.model.md.methods[self.id])
                    .any(|(reg, rx, t)| {
                        !rx && reg == r
                            && self.model.info(t as u32).is_some_and(|x| {
                                !x.by_ref && x.kind == if width == 32 { 12 } else { 13 }
                            })
                    })
            {
                return v;
            }
            if let Some((group, n)) = self.parts.get(&id)
                && let Some((t, _)) = self.aggregates.get(group)
                && self
                    .model
                    .hfa(*t)
                    .is_some_and(|(bits, count)| bits == width && *n < count)
            {
                return v;
            }
        }
        format!("({ty})Native.Lane_{kind}({v}, 0)")
    }

    pub(super) fn mask_transfer(&mut self, s: &Step, c: &mut Code) -> Option<()> {
        if s.ins.mnemonic == "fmov" {
            let mask = transfer(self.g, self.at.checked_sub(1)?)?;
            let r = (s.ins.word & 31) as Reg;
            let id = s.written(r)?;
            self.arithmetic_types
                .insert(id, if mask.width == 32 { 8 } else { 10 });
            self.assign(s, r, self.get(s, V0 + mask.result), false, c);
        } else {
            let mask = transfer(self.g, self.at)?;
            let a = self.mask_lane(s, V0 + mask.left, mask.width);
            let b = self.mask_lane(s, V0 + mask.right, mask.width);
            let (ty, pattern) = if mask.width == 32 {
                ("int", "-1 : 0")
            } else {
                ("long", "-1L : 0L")
            };
            let expr = format!("(({a}) {} ({b}) ? {pattern})", mask.relation);
            self.assign_value(s, V0 + mask.result, expr, Some(ty), c);
        }
        Some(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn integer_projection_requires_a_private_exact_width_mask() {
        let probe = |w, m, extra| {
            let bytes = [w, m, extra, 0xd65f03c0]
                .into_iter()
                .flat_map(u32::to_le_bytes)
                .collect::<Vec<_>>();
            let g = Graph::build(0x1000, &bytes, |_| 0, bit(0) | bit(1)).unwrap();
            transfer(&g, 0).is_some()
        };
        let nop = 0xd503201f;
        assert!(probe(0x2ea1e400, 0x1e260000, nop));
        assert!(probe(0x6ee1e400, 0x9e660000, nop));
        assert!(!probe(0x2ea1e400, 0x9e660000, nop));
        assert!(!probe(0x6ee1e400, 0x1e260000, nop));
        assert!(!probe(0x2ea1e400, 0x1e260000, 0x1e260001));
        assert!(!probe(0x2ea1e400, 0x1e260020, nop));
        assert!(!probe(0x2ea1e400, 0x1e26001f, nop));
    }
}
