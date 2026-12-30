//! Distinguish the physical word width used by the CPU from the declared
//! C# type. In particular, dynamic operators are not ordinary integer casts.
use super::*;

pub(super) fn logical_right(value: &str, count: &str, wide: bool) -> String {
    let ty = if wide { "ulong" } else { "uint" };
    // C# masks shift counts by the width of the left operand. Variable
    // counts must have type int even when the count register is 64 bits.
    let count = if imm(count).is_some() {
        count.to_string()
    } else {
        format!("unchecked((int)({count}))")
    };
    format!("(unchecked(({ty})({value})) >> {count})")
}

impl Writer<'_> {
    pub(super) fn compare_value(&self, s: &Step, n: usize, value: String) -> String {
        let Some(r) = s.ins.operands.get(n).and_then(|v| reg(v)) else {
            return value;
        };
        // These are register values, not addresses of boxed objects. Keep
        // the entry type separate from pointer/field propagation.
        let Some(ty) = s.read(r).and_then(|v| {
            self.analysis.ty(v).or_else(|| {
                self.argument_types
                    .get(self.analysis.root(v) as usize)
                    .copied()
                    .flatten()
            })
        }) else {
            return value;
        };
        let Some(t) = self.model.info(ty as u32).filter(|t| !t.by_ref) else {
            return value;
        };
        let wide = s.ins.word >> 31 != 0;
        let cast = if wide { "long" } else { "int" };
        match t.kind {
            0x0f | 0x18 if wide => format!("unchecked((long)(nint)({value}))"),
            0x19 if wide => format!("unchecked((long)(nuint)({value}))"),
            0x11 if crate::infer::enum_storage(self.model, ty).is_some() => {
                format!("unchecked(({cast})({value}))")
            }
            _ => value,
        }
    }

    // C# does not allow explicit calls to operator methods. Only recover
    // equality when metadata fixes both operand types and the result type.
    pub(super) fn equality(&self, id: usize, args: &[String]) -> Option<String> {
        let m = &self.model.md.methods[id];
        let symbol = match m.name.as_str() {
            "op_Equality" => "==",
            "op_Inequality" => "!=",
            _ => return None,
        };
        let [a, b] = args else { return None };
        let [x, y] = m.parameters.as_slice() else {
            return None;
        };
        let owner = self.model.typedef(m.declaring_type);
        if m.flags & 0x810 != 0x810
            || m.generic_container != -1
            || !self
                .model
                .info(m.return_type as u32)
                .is_some_and(|t| t.kind == 2 && !t.by_ref)
        {
            return None;
        }
        let render = |p: &crate::metadata::Parameter, v: &str| {
            let ty = self.model.info(p.type_index as u32)?;
            if ty.by_ref
                || !((ty.kind == 14 && owner.namespace == "System" && owner.name == "String")
                    || (matches!(ty.kind, 0x11 | 0x12)
                        && ty.definition == Some(m.declaring_type)
                        && owner.generic_container == -1
                        && owner.flags & 0x20 == 0))
            {
                return None;
            }
            let v = if v == "0" && crate::infer::reference(self.model, ty) {
                "null"
            } else {
                v
            };
            Some(format!("({})({v})", self.model.ty(p.type_index)))
        };
        Some(format!("({} {symbol} {})", render(x, a)?, render(y, b)?))
    }
}

/// Extend each W operand *before* multiplication. The optional addend is
/// already an X value. Subtract forms compute accumulator minus product.
pub(super) fn long_product(op: &str, a: &str, b: &str, acc: impl FnOnce() -> String) -> String {
    let (wide, narrow) = if op.starts_with('s') {
        ("long", "int")
    } else {
        ("ulong", "uint")
    };
    let product = format!("({wide})({narrow})({a}) * ({wide})({narrow})({b})");
    match op {
        "smull" | "umull" => format!("unchecked({product})"),
        "smnegl" | "umnegl" => format!("unchecked(({wide})0 - {product})"),
        _ => {
            let sign = if matches!(op, "smaddl" | "umaddl") {
                "+"
            } else {
                "-"
            };
            format!("unchecked(({wide})({}) {sign} {product})", acc())
        }
    }
}
