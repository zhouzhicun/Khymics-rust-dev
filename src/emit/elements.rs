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
        let value = |id: Id| {
            self.values
                .get(id as usize)
                .filter(|v| !v.is_empty())
                .map(|v| guarded(v))
        };
        let r = reg(s.ins.operands.get(n)?)?;
        let text = match self.analysis.scalar_path(self.model, s, n, bytes)? {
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
            self.assign(s, r, text, true, c);
        } else {
            let width = if bytes == 4 { 32 } else { 64 };
            let v = self.stored_scalar(s, r, width)?;
            let ty = if bytes == 4 { "float" } else { "double" };
            c.body.push(format!("{text} = ({ty})({v});"));
        }
        Some(())
    }

    // STP Sx,Sy observes only the low 32 bits. A double, integer or
    // untyped register is not a float conversion. Require a matching
    // scalar producer or an exact constant and otherwise keep the raw store.
    fn stored_scalar(&self, s: &Step, r: Reg, width: u8) -> Option<String> {
        let id = s.read(r)?;
        if let Some(v) = self.constants.scalar_float(id, width) {
            return Some(v);
        }
        let value = self.get(s, r);
        if value.contains("Native.") || self.vector_defs.contains(&id) {
            return None;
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
}
