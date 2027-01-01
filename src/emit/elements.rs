use super::*;
use crate::infer::ScalarPath;
impl Writer<'_> {
    pub(super) fn scalar_path(
        &mut self,
        s: &Step,
        n: usize,
        bytes: i64,
        c: &mut Code,
    ) -> Option<()> {
        let text = if let Some(text) = self.scaled_fields.remove(&(s.ins.pc, n)) {
            text
        } else {
            self.scalar_text(s, n, bytes, None)?
        };
        if s.ins.op == Op::Load {
            self.assign(s, reg(s.ins.operands.get(n)?)?, text, true, c);
        } else {
            c.body.push(text);
        }
        Some(())
    }

    fn scalar_text(
        &self,
        s: &Step,
        n: usize,
        bytes: i64,
        product: Option<(Id, Id, bool, i64)>,
    ) -> Option<String> {
        let value = |id: Id| {
            self.values
                .get(id as usize)
                .filter(|v| !v.is_empty())
                .map(|v| guarded(v))
        };
        let operand = s.ins.operands.get(n)?;
        let text = match self
            .analysis
            .scalar_path(self.model, s, n, bytes, product)?
        {
            ScalarPath::StringLength(id) => format!("((string)(object){}).Length", value(id)?),
            ScalarPath::Array {
                base,
                ty,
                field,
                index,
                delta,
            } => {
                let m = self.model;
                let d = m.md.types.get(m.info(ty as u32)?.definition? as usize)?;
                let mut name = String::from("global::");
                if !d.namespace.is_empty() {
                    name.push_str(&crate::model::namespace(&d.namespace));
                    name.push('.');
                }
                name.push_str(&m.ty(ty));
                let subscript = if let Some((id, ext)) = index {
                    let expr = value(id)?;
                    let cast = match ext {
                        Some(true) => format!("(int)({expr})"),
                        Some(false) => format!("(uint)({expr})"),
                        None => format!("(long)({expr})"),
                    };
                    if delta == 0 {
                        format!("unchecked({cast})")
                    } else {
                        format!("unchecked((long){cast} + {delta})")
                    }
                } else {
                    delta.to_string()
                };
                // Both the array and the index must be statically typed. A
                // dynamic index can box the element and lose a field write.
                let field_name = &m.md.fields.get(field.number)?.name;
                format!(
                    "(({name}[])(object){})[{subscript}].{field_name}",
                    value(base)?
                )
            }
        };
        if s.ins.op == Op::Load {
            Some(text)
        } else {
            // A general-purpose store writes the IEEE bit pattern. Only
            // fold a proven literal, including architectural zero. An
            // unknown integer or NaN payload must retain the raw store.
            if operand.starts_with(['w', 'x']) {
                let literal = self.constants.stored_float(s, n, bytes)?;
                return Some(format!("{text} = {literal};"));
            }
            let width = if bytes == 4 { 32 } else { 64 };
            let v = self.stored_scalar(s, reg(operand)?, width)?;
            let ty = if bytes == 4 { "float" } else { "double" };
            Some(format!("{text} = ({ty})({v});"))
        }
    }

    // STP Sx,Sy observes only the low 32 bits. A double, integer or
    // untyped register is not a float conversion. Require a matching
    // scalar producer or an exact constant and otherwise keep the raw store.
    pub(super) fn stored_scalar(&self, s: &Step, r: Reg, width: u8) -> Option<String> {
        let id = s.read(r)?;
        if let Some(v) = self.constants.scalar_float(id, width) {
            return Some(v);
        }
        let value = self.get(s, r);
        if value.contains("Native.") || self.vector_defs.contains(&id) {
            return None;
        }
        if width == 32 && self.place_types.get(&id).is_some_and(|ty| ty == "float") {
            return Some(value);
        }
        if let Some((group, _)) = self.parts.get(&id) {
            let (ty, _) = self.aggregates.get(group)?;
            return (self.model.hfa(*ty)?.0 == width).then_some(value);
        }
        let kind = if width == 32 { 12 } else { 13 };
        if id == Id::from(r) {
            let (_, _, ty) = self
                .model
                .params(&self.model.md.methods[self.id])
                .into_iter()
                .find(|a| a.0 == r)?;
            let info = self.model.info(ty as u32)?;
            return (!info.by_ref && info.kind == kind).then_some(value);
        }
        let d = self.g.steps[..self.at]
            .iter()
            .rev()
            .take(128)
            .find(|op| op.written(r) == Some(id))?;
        let ins = &d.ins;
        // BL/BLR defines a whole volatile register bank. Only a resolved
        // ABI result in V0 certifies a scalar, never another clobber or
        // the low bits of a wider result.
        if r == V0 && matches!(ins.flow, Flow::Call(_) | Flow::CallIndirect) {
            let mid = match ins.flow {
                Flow::Call(addr) if !self.model.helpers.contains_key(&addr) => {
                    self.model.unique(addr)?
                }
                Flow::CallIndirect => *self.analysis.calls.get(&ins.pc)?,
                _ => return None,
            };
            let f = self
                .analysis
                .specialized
                .get(&ins.pc)
                .map_or(&self.model.md.methods[mid], |v| &v.0);
            let result = self.model.info(f.return_type as u32)?;
            return (matches!(width, 32 | 64)
                && !result.by_ref
                && result.kind == kind
                && self.model.result_mask(f) == bit(V0)
                && self.analysis.special_result(self.model, ins.pc, f) == bit(V0)
                && !self.analysis.buffered_delegates.contains_key(&ins.pc)
                && !value.is_empty())
            .then_some(value);
        }
        let lane = if width == 32 { 's' } else { 'd' };
        if ins.op == Op::Load {
            let (size, count) = crate::stack::layout(ins)?;
            return (size * 8 == i64::from(width)
                && ins
                    .operands
                    .get(..count)?
                    .iter()
                    .any(|arg| arg.starts_with(lane) && reg(arg) == Some(r)))
            .then_some(value);
        }
        if ins.operands.first()?.starts_with(lane)
            && matches!(
                ins.mnemonic.as_str(),
                "fadd"
                    | "fsub"
                    | "fmul"
                    | "fdiv"
                    | "fneg"
                    | "fabs"
                    | "fcvt"
                    | "scvtf"
                    | "ucvtf"
                    | "fsqrt"
                    | "fcsel"
                    | "fmax"
                    | "fmin"
                    | "fmadd"
                    | "fmsub"
                    | "fmov"
            )
        {
            return Some(value);
        }
        None
    }

    /// A scaled ADD may feed several managed array operations. Keeping
    /// its raw expression would evaluate array + integer even though the
    /// index is already explicit at every memory access.
    pub(super) fn indexed_address(&self, op: &Step, rest: &[Step]) -> Option<()> {
        let r = reg(op.ins.operands.first()?)?;
        let id = op.written(r)?;
        let mut remaining = self.g.uses[id as usize];
        if !(1..=48).contains(&remaining) {
            return None;
        }
        for s in rest.iter().take(48) {
            if s.read(r) != Some(id) {
                continue;
            }
            let mem = s.ins.memory.as_ref()?;
            let (bytes, count) = crate::stack::layout(&s.ins)?;
            if !matches!(s.ins.op, Op::Load | Op::Store)
                || count != 1
                || mem.index.is_some()
                || mem.writeback
                || mem.post_index
                || reg(&mem.base) != Some(r)
                || self.stack.get(&s.ins.pc).is_some()
                || (s.ins.op == Op::Store && reg(s.ins.operands.first()?) == Some(r))
            {
                return None;
            }
            let access = self.analysis.access(self.model, s, 0, bytes)?;
            if !matches!(
                access,
                crate::infer::Access::Index {
                    subscript: Some(_),
                    ..
                }
            ) {
                return None;
            }
            self.render_access(access, bytes)?;
            remaining -= 1;
            if remaining == 0 {
                return Some(());
            }
        }
        None
    }

    /// Fold a signed/unsigned 32-bit index times an exact element stride
    /// only if every use of the address can be rendered at its original PC.
    pub(super) fn scaled_array(&mut self, op: &Step, rest: &[Step]) -> Option<()> {
        let narrow = match op.ins.word & 0xffe08000 {
            0x9b200000 => Some(true),
            0x9ba00000 => Some(false),
            0x9b000000 => None,
            _ => return None,
        };
        let r = reg(op.ins.operands.first()?)?;
        let dst = op.written(r)?;
        let remaining = self.g.uses[dst as usize];
        if !(1..=8).contains(&remaining) {
            return None;
        }
        let source = |n: usize| op.read(reg(op.ins.operands.get(n)?)?);
        let base = self.analysis.root(source(3)?);
        let info = self.model.info(self.analysis.ty(base)? as u32)?;
        if info.kind != 0x1d || info.by_ref {
            return None;
        }
        let stride = crate::layout::width(self.model, self.model.native.type_at(info.data)?)?;
        let constant = |id| {
            self.g.steps[..self.at]
                .iter()
                .rev()
                .take(128)
                .find(|step| step.outputs.iter().any(|&(_, out)| out == id))
                .is_some_and(|s| {
                    s.ins.word & 0x7fe00000 == 0x52800000
                        && i64::from((s.ins.word >> 5) & 65535) == stride
                })
        };
        let (x, y) = (source(1)?, source(2)?);
        let idx = if constant(y) {
            x
        } else if constant(x) {
            y
        } else {
            return None;
        };
        // MADD X consumes the high word too. Require the actual defining
        // instruction to prove the W->X extension, even across blocks.
        let (idx, signed) = if let Some(sign) = narrow {
            (idx, sign)
        } else {
            let def = self.g.steps[..self.at]
                .iter()
                .rev()
                .take(128)
                .find(|s| s.outputs.iter().any(|&(_, out)| out == idx))?;
            let extended = extended_index(def, idx)?;
            // Extension proves the register width, not that a managed
            // boolean, reference, or floating value can be cast to an index.
            let src = self.analysis.root(extended.0);
            if let Some(ty) = self
                .argument_types
                .get(src as usize)
                .copied()
                .flatten()
                .or_else(|| self.analysis.ty(src))
            {
                let source = self.model.info(ty as u32)?;
                if source.by_ref || !matches!(source.kind, 3..=11) {
                    return None;
                }
            }
            extended
        };
        let product = Some((base, idx, signed, stride));
        let mut plan = Vec::new();
        let mut seen = 0;
        for s in rest.iter().take(48) {
            if s.read(r) != Some(dst) {
                continue;
            }
            let mem = s.ins.memory.as_ref()?;
            if !matches!(s.ins.op, Op::Load | Op::Store)
                || mem.writeback
                || mem.index.is_some()
                || reg(&mem.base) != Some(r)
                || self.stack.get(&s.ins.pc).is_some()
            {
                return None;
            }
            let (bytes, count) = crate::stack::layout(&s.ins)?;
            for n in 0..count {
                let text = self.scalar_text(s, n, bytes, product)?;
                plan.push(((s.ins.pc, n), text));
            }
            seen += 1;
            if seen == remaining {
                self.scaled_fields.extend(plan);
                return Some(());
            }
        }
        None
    }
}

// SXTW and MOV Wd,Wn are the signed and zero-extended variants of a
// 32-bit subscript. A shift, a 64-bit move, or another definition fails.
fn extended_index(def: &Step, dst: Id) -> Option<(Id, bool)> {
    let w = def.ins.word;
    let r = (w & 31) as Reg;
    if r == 31 || def.written(r)? != dst {
        return None;
    }
    let (src, signed) = if w & 0xffff_fc00 == 0x9340_7c00 {
        ((w >> 5) & 31, true)
    } else if w & 0xffe0_ffe0 == 0x2a00_03e0 {
        ((w >> 16) & 31, false)
    } else {
        return None;
    };
    if src == 31 {
        return None;
    }
    Some((def.read(src as Reg)?, signed))
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn full_register_index_needs_exact_extension_and_ssa_definition() {
        for (word, expected) in [
            (0x93407d4au32, Some((10, true))),
            (0x2a1403e8, Some((20, false))),
            (0xaa1403e8, None), // unproven upper word
            (0x2a1407e8, None), // shifted
            (0x9340794a, None), // 31-bit extraction
            (0x2a1f03e8, None),
        ] {
            let bytes = [word, 0xd65f03c0]
                .into_iter()
                .flat_map(u32::to_le_bytes)
                .collect::<Vec<_>>();
            let g = Graph::build(0x1000, &bytes, |_| 0, 0).unwrap();
            let d = &g.steps[0];
            let id = d.written((word & 31) as Reg).unwrap();
            assert_eq!(extended_index(d, id), expected);
            assert_eq!(extended_index(d, id + 1), None);
        }
    }
}
