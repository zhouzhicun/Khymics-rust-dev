//! A one-byte boolean field requires proof that the other seven bits
//! are zero. Track known-zero bits through masks, shifts and local joins.
use super::*;
struct Piece {
    mask: u64,
    shift: u32,
    expr: String,
}

impl Writer<'_> {
    fn flag_def(&self, id: Id) -> Option<&Step> {
        self.g.steps[..self.at]
            .iter()
            .rev()
            .take(48)
            .find(|s| s.outputs.iter().any(|&(_, v)| v == id))
    }
    fn scalar_mask(&self, id: Id) -> Option<u64> {
        let value = self.values.get(id as usize)?;
        if value.is_empty() || value.starts_with("Native.") {
            return None;
        }
        if let Some(v) = imm(value) {
            return u64::try_from(v).ok();
        }
        let def = self.flag_def(id)?;
        let ops = &def.ins.operands;
        if def.ins.flow != Flow::Next
            || ops.len() != 3
            || def.written(reg(ops.first()?)?) != Some(id)
        {
            return None;
        }
        let width = if ops[0].starts_with('w') {
            u32::MAX as u64
        } else if ops[0].starts_with('x') {
            u64::MAX
        } else {
            return None;
        };
        let imm = imm(&ops[2])? as u64;
        match def.ins.mnemonic.as_str() {
            "and" => Some(width & imm),
            "lsr" if imm < 64 => Some(width >> imm),
            "lsl" if (32..64).contains(&imm) && width == u64::MAX => Some(width << imm),
            _ => None,
        }
    }
    fn joined_mask(&self, id: Id) -> Option<(u64, bool)> {
        // The phi can dominate the use from a preceding block. Bound
        // the lookup independently of the number of blocks in a method.
        let end = self.g.blocks.partition_point(|b| b.ops.start <= self.at);
        let (block, phi) = self.g.blocks[..end]
            .iter()
            .rev()
            .take(16)
            .find_map(|b| b.phis.iter().find(|p| p.id == id).map(|p| (b, p)))?;
        if phi.args.len() > 8 || phi.args.is_empty() {
            return None;
        }
        let mut mask = 0;
        let mut nullable = false;
        let mut narrow = false;
        for &(pred, arg) in &phi.args {
            let b = self.g.blocks.get(pred?)?;
            if b.ops.end > block.ops.start {
                return None;
            }
            if let Some(m) = self.scalar_mask(arg) {
                // W writes clear the high word. A signed dynamic value
                // may sign-extend if widened after a mixed W/X join.
                narrow |= m != 0 && m <= u32::MAX as u64;
                mask |= m;
                continue;
            }
            // A null pointer on the taken edge of CBZ has zero bits.
            let end = self.g.steps.get(b.ops.end.checked_sub(1)?)?;
            if end.ins.mnemonic != "cbz"
                || end.ins.flow != Flow::Conditional(block.start)
                || end.ins.pc + 4 == block.start
                || !end.ins.operands.first()?.starts_with('x')
                || end.read(reg(&end.ins.operands[0])?) != Some(arg)
                || !self
                    .analysis
                    .ty(arg)
                    .and_then(|t| self.model.info(t as u32))
                    .is_some_and(|t| crate::infer::reference(self.model, t))
            {
                return None;
            }
            nullable = true;
        }
        (!(narrow && mask > u32::MAX as u64)).then_some((mask, nullable))
    }
    fn word_pieces(&self, id: Id, shift: u32, out: &mut Vec<Piece>, budget: &mut u8) -> Option<()> {
        *budget = budget.checked_sub(1)?;
        let value = self.values.get(id as usize)?;
        if value.is_empty() || value.len() > 192 || value.starts_with("Native.") {
            return None;
        }
        if shift == 0
            && let Some(step) = self.flag_def(id).filter(|s| s.ins.mnemonic == "orr")
        {
            let ops = &step.ins.operands;
            if !ops.first()?.starts_with('x') || !(3..=4).contains(&ops.len()) {
                return None;
            }
            let rhs = if let Some(op) = ops.get(3) {
                u32::try_from(imm(op.strip_prefix("lsl ")?)?).ok()?
            } else {
                0
            };
            if rhs != 0 && rhs != 32 {
                return None;
            }
            self.word_pieces(step.read(reg(&ops[1])?)?, 0, out, budget)?;
            return self.word_pieces(step.read(reg(&ops[2])?)?, rhs, out, budget);
        }
        let (mask, nullable) = if shift == 32 {
            let src = self.flag_def(id)?;
            let Flow::Call(addr) = src.ins.flow else {
                return None;
            };
            let ty = self.model.md.methods[self.model.unique(addr)?].return_type;
            if src.written(0) != Some(id)
                || !self
                    .model
                    .info(ty as u32)
                    .is_some_and(|t| !t.by_ref && matches!(t.kind, 8..=11))
            {
                return None;
            }
            (u32::MAX as u64, false)
        } else if let Some(mask) = self.scalar_mask(id) {
            (mask, false)
        } else {
            self.joined_mask(id)?
        };
        let expr = if nullable {
            format!("({value} ?? 0UL)")
        } else {
            value.clone()
        };
        out.push(Piece {
            mask: mask << shift,
            shift,
            expr,
        });
        Some(())
    }
    pub(super) fn flag_record(&self, s: &Step, first: Reg, ty: i32) -> Option<String> {
        let t = self.model.info(ty as u32)?;
        if t.kind != 0x11 {
            return None;
        }
        let members = crate::layout::fields(self.model, ty)?;
        if members.len() > 16 || !members.iter().any(|f| !f.is_static && f.width == 1) {
            return None;
        }
        let mut words = [vec![], vec![]];
        for (n, word) in words.iter_mut().enumerate() {
            self.word_pieces(s.read(first + n as Reg)?, 0, word, &mut 12)?;
        }
        let mut args = vec![];
        for f in members.iter().filter(|f| !f.is_static) {
            let offset = usize::try_from(f.offset - 16).ok()?;
            let start = (offset % 8) as u32 * 8;
            let word = words.get(offset / 8)?;
            let info = self.model.info(f.ty as u32)?;
            let boolean = match (info.kind, f.width) {
                (2, 1) => true,
                (8 | 9, 4) => false,
                _ => return None,
            };
            let field_mask = if boolean { 255u64 } else { u32::MAX as u64 };
            if start + f.width as u32 * 8 > 64 {
                return None;
            }
            let mut active = word.iter().filter(|p| (p.mask >> start) & field_mask != 0);
            let value = if let Some(p) = active.next() {
                if active.next().is_some()
                    || start < p.shift
                    || (boolean && (p.mask >> start) & 255 > 1)
                {
                    return None;
                }
                let shift = start - p.shift;
                if boolean {
                    args.push((
                        f.number,
                        format!(
                            "((unchecked((ulong)({})) & {:#x}UL) != 0)",
                            p.expr,
                            1u64 << shift
                        ),
                    ));
                    continue;
                }
                let bits = if shift == 0 {
                    p.expr.clone()
                } else {
                    format!("(unchecked((ulong)({})) >> {shift})", p.expr)
                };
                format!("unchecked(({})({bits}))", self.model.ty(f.ty))
            } else if boolean {
                "false".into()
            } else {
                format!("default({})", self.model.ty(f.ty))
            };
            args.push((f.number, value));
        }
        self.field_constructor(ty, &args)
    }
}
