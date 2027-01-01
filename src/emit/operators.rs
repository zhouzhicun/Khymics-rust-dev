//! Spell an already bound static operator with its declared operand types.
//! A single owner may define several overloads with different HFA layouts.
use super::*;
use crate::metadata::MethodDef;

fn binary_hfa(m: &Model<'_>, f: &MethodDef<'_>, args: &[String]) -> Option<String> {
    let op = crate::infer::arithmetic_symbol(&f.name)?;
    let [a, b] = f.parameters.as_slice() else {
        return None;
    };
    let [left, right] = args else { return None };
    let operand = |ty: i32| {
        let t = m.info(ty as u32)?;
        let owner = t.definition?;
        let d = m.md.types.get(owner as usize)?;
        let (_, lanes) = m.hfa(ty)?;
        if t.kind != 0x11 || t.by_ref || d.bitfield & 3 != 1 || !(1..=4).contains(&lanes) {
            return None;
        }
        Some((owner, exact::public_type(d)?, lanes))
    };
    let (a, x, n) = operand(a.type_index)?;
    let (b, y, p) = operand(b.type_index)?;
    let (_, _, q) = operand(f.return_type)?;
    if ![a, b].contains(&f.declaring_type)
        || m.param_mask(f) != (bit(n + p) - 1) << V0
        || m.result_mask(f) != (bit(q) - 1) << V0
    {
        return None;
    }
    // Both operand types participate in overload lookup. Even two exact
    // signatures on different owners cannot be disambiguated by casts.
    let mut count = 0;
    for owner in [a, b] {
        let d = m.typedef(owner);
        if d.method_count > 1024 {
            return None;
        }
        let methods = m
            .md
            .methods
            .get(d.method_start as usize..d.method_start.checked_add(d.method_count)? as usize)?;
        for g in methods {
            if g.name == f.name
                && g.parameters.len() == 2
                && g.parameters.iter().zip([a, b]).all(|(p, id)| {
                    m.info(p.type_index as u32)
                        .is_some_and(|t| !t.by_ref && t.definition == Some(id))
                })
            {
                count += 1;
            }
        }
        if a == b {
            break;
        }
    }
    (count == 1).then(|| format!("unchecked((({x})({left})) {op} (({y})({right})))"))
}

fn reference_operator(m: &Model<'_>, f: &MethodDef<'_>, args: &[String]) -> Option<String> {
    let d = m.md.types.get(f.declaring_type as usize)?;
    if d.flags & 0x20 != 0 || d.bitfield & 1 != 0 {
        return None;
    }
    let owner = exact::public_type(d)?;
    let kind = |ty: i32| {
        let t = m.info(ty as u32)?;
        if t.by_ref || (t.kind == 0x12 && t.definition != Some(f.declaring_type)) {
            return None;
        }
        Some(t.kind)
    };
    match (f.name.as_ref(), f.parameters.as_slice(), args) {
        ("op_Equality" | "op_Inequality", [a, b], [left, right])
            if kind(f.return_type)? == 2
                && matches!(
                    (kind(a.type_index)?, kind(b.type_index)?),
                    (0x12, 0x1c) | (0x1c, 0x12)
                ) =>
        {
            let cast = |ty: i32, value: &str| {
                let name = if kind(ty)? == 0x12 { &owner } else { "object" };
                Some(if matches!(value, "0" | "null" | "(object)null") {
                    format!("({name})null")
                } else if name == "object" {
                    format!("(object)({value})")
                } else {
                    format!("({name})(object)({value})")
                })
            };
            let op = if f.name == "op_Equality" { "==" } else { "!=" };
            Some(format!(
                "({} {op} {})",
                cast(a.type_index, left)?,
                cast(b.type_index, right)?
            ))
        }
        ("op_Implicit" | "op_Explicit", [p], [value])
            if kind(p.type_index)? == 14 && kind(f.return_type)? == 0x12 =>
        {
            let source = if value == "0" { "null" } else { value };
            Some(format!("unchecked(({owner})(string)(object)({source}))"))
        }
        _ => None,
    }
}

// AND X0, Xn, #0xffffffff preserves every bit of a four-byte value.
fn word_input(word: u32) -> Option<Reg> {
    let r = ((word >> 5) & 31) as Reg;
    (word & 0xfffffc1f == 0x92407c00 && r < 31).then_some(r)
}

impl Writer<'_> {
    // A single-word struct conversion can be an identity at the machine
    // level. Never cast a pointer or a raw register of unknown provenance
    // to a managed struct. Keep the actual C# operator even for a leaf RET.
    fn word_conversion(&self, s: &Step, f: &MethodDef<'_>, args: &[String]) -> Option<String> {
        if !matches!(f.name.as_ref(), "op_Implicit" | "op_Explicit") {
            return None;
        }
        let [p] = f.parameters.as_slice() else {
            return None;
        };
        let [arg] = args else {
            return None;
        };
        let m = self.model;
        let d = m.typedef(f.declaring_type);
        let input = m.info(p.type_index as u32)?;
        let output = m.info(f.return_type as u32)?;
        if input.by_ref
            || output.by_ref
            || d.bitfield & 3 != 1
            || m.boxed_size(f.declaring_type)? != 20
        {
            return None;
        }
        let owner = exact::public_type(d)?;
        let v = s.read(0)?;
        if input.kind == 8
            && output.kind == 0x11
            && output.definition == Some(f.declaring_type)
            && let Ok(x) = arg.parse::<i32>()
            && self
                .constants
                .bits(v)
                .is_some_and(|bits| bits as u32 == x as u32)
        {
            return Some(format!("unchecked(({owner})({x}))"));
        }
        if input.kind != 0x11 || input.definition != Some(f.declaring_type) || output.kind != 8 {
            return None;
        }
        let prior = &self.g.steps[..self.at];
        let source = prior
            .iter()
            .rev()
            .take(24)
            .find(|p| p.written(0) == Some(v))?;
        let (reg, id) = if let Some(r) = word_input(source.ins.word) {
            (r, source.read(r)?)
        } else {
            (0, v)
        };
        let root = self.analysis.root(id);
        let value = self.values.get(root as usize)?;
        let ty = if let Some(ty) = self.argument_types.get(root as usize).copied().flatten() {
            ty
        } else {
            if root != id || value != &ident_of(reg, id) {
                return None;
            }
            let def = prior
                .iter()
                .rev()
                .take(32)
                .find(|p| p.written(reg) == Some(id))?;
            match def.ins.flow {
                Flow::Call(t) if reg == 0 => m.md.methods[m.unique(t)?].return_type,
                Flow::Next
                    if def.ins.op == Op::Load && crate::stack::layout(&def.ins)? == (4, 1) =>
                {
                    let crate::infer::Access::Member(_, field) =
                        self.analysis.access(m, def, 0, 4)?
                    else {
                        return None;
                    };
                    field.ty
                }
                _ => return None,
            }
        };
        let actual = m.info(ty as u32)?;
        (!actual.by_ref && actual.kind == 0x11 && actual.definition == Some(f.declaring_type))
            .then(|| format!("unchecked((int)({owner})(object)({value}))"))
    }

    pub(super) fn direct_operator(&self, s: &Step, id: usize, args: &[String]) -> Option<String> {
        let f = &self.model.md.methods[id];
        if f.flags & 0xc57 != 0x816
            || f.generic_container != -1
            || !f.name.starts_with("op_")
            || self.analysis.specialized.contains_key(&s.ins.pc)
            || !matches!(s.ins.flow,Flow::Call(t)|Flow::Jump(t) if self.model.unique(t)==Some(id))
        {
            return None;
        }
        let expr = self
            .record_operator(s, id, args)
            .or_else(|| binary_hfa(self.model, f, args))
            .or_else(|| reference_operator(self.model, f, args))
            .or_else(|| self.word_conversion(s, f, args))?;
        if matches!(s.ins.flow, Flow::Jump(_)) && self.model.return_mask(self.id) == 0 {
            return Some(format!("_ = {expr}"));
        }
        Some(expr)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn conversion_mask_retains_exactly_the_low_word_of_a_live_register() {
        assert_eq!(word_input(0x92407e60), Some(19));
        assert_eq!(word_input(0x92407c00), Some(0));
        assert_eq!(word_input(0x92407fe0), None); // XZR
        assert_eq!(word_input(0x92407e61), None); // result in X1
        assert_eq!(word_input(0x92403e60), None); // 16 bits
        assert_eq!(word_input(0x92607e60), None); // high word
    }

    #[test]
    fn aggregate_operator_requires_exact_layout_and_unique_overload() {
        let mut elf = crate::native::tests::example();
        elf[0x480..0x48b].copy_from_slice(b"Example.dll");
        let mut put = |at: usize, x: u64| elf[at..at + 8].copy_from_slice(&x.to_le_bytes());
        put(0x688, 0x8011_0000);
        put(0x698, 0x000c_0006);
        put(0x690, 0);
        put(0x6f0, 16 | (20 << 32));
        put(0x6e0, 24);
        let input = crate::input::Inputs {
            elf,
            metadata: crate::metadata::tests::fixture(31, 4),
        };
        let mut m = Model::load(&input).unwrap();
        let d = &mut m.md.types[0];
        d.flags = 9;
        d.bitfield = 1;
        d.name = "Vec".into();
        d.namespace = "Example".into();
        d.declaring_type = -1;
        d.generic_container = -1;
        d.byval_type = 0;
        d.field_start = 0;
        d.field_count = 2;
        d.method_start = 0;
        d.method_count = 1;
        m.md.fields = vec![
            crate::metadata::FieldDef {
                name: "v".into(),
                type_index: 1,
                token: 0
            };
            2
        ];
        let f = &mut m.md.methods[0];
        f.name = "op_Subtraction".into();
        f.flags = 0x896;
        f.declaring_type = 0;
        f.return_type = 0;
        f.generic_container = -1;
        f.parameters = vec![
            crate::metadata::Parameter {
                name: "v".into(),
                type_index: 0,
                token: 0
            };
            2
        ];
        let render =
            |m: &Model<'_>| binary_hfa(m, &m.md.methods[0], &["ReadA()".into(), "ReadB()".into()]);
        assert_eq!(
            render(&m).as_deref(),
            Some("unchecked(((global::Example.Vec)(ReadA())) - ((global::Example.Vec)(ReadB())))")
        );
        m.md.methods.resize(2, m.md.methods[0].clone());
        m.md.types[0].method_count = 2;
        assert_eq!(render(&m), None);
        m.md.methods[1].parameters[1].type_index = 1;
        assert!(render(&m).is_some());
        m.md.methods[0].parameters[1].type_index = 1;
        assert_eq!(render(&m), None);
    }
}
