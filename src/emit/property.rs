//! C# does not permit calling a property accessor as an ordinary
//! method. Require the CLR property row in addition to the method name.
use super::*;
use crate::infer::Field;
use crate::metadata::{MethodDef, PropertyDef, TypeDef};

fn properties<'a>(model: &'a Model<'_>, d: &TypeDef) -> Option<&'a [PropertyDef]> {
    let start = d.property_start as usize;
    model
        .md
        .properties
        .get(start..start + d.property_count as usize)
}

fn property(method: &MethodDef<'_>, index: usize, props: &[PropertyDef]) -> Option<(bool, String)> {
    if method.flags & 0x817 != 0x806 || method.generic_container != -1 {
        return None;
    }
    let (set, name) = if let Some(name) = method.name.strip_prefix("get_") {
        (false, name)
    } else {
        (true, method.name.strip_prefix("set_")?)
    };
    let index = i32::try_from(index).ok()?;
    if name.is_empty()
        || !props
            .iter()
            .any(|p| p.name == name && (if set { p.set } else { p.get }) == index)
    {
        return None;
    }
    Some((set, ident(name)))
}

fn collection(model: &Model<'_>, id: usize, d: &TypeDef) -> bool {
    matches!(
        model.image(id),
        "mscorlib.dll" | "System.Private.CoreLib.dll"
    ) && d.namespace == "System.Collections.Generic"
        && matches!(d.name.as_ref(), "List`1" | "Dictionary`2")
}

// These core types declare Chars as their default indexed property.
// A user-defined property with the same name need not be an indexer.
fn text_owner(model: &Model<'_>, id: usize, d: &TypeDef) -> bool {
    if d.flags & 0x130 != 0x100
        || d.generic_container != -1
        || !matches!(
            model.image(id),
            "mscorlib.dll" | "System.Private.CoreLib.dll"
        )
    {
        return false;
    }
    let m = &model.md.methods[id];
    let Some(ty) = model.info(d.byval_type as u32).filter(|ty| !ty.by_ref) else {
        return false;
    };
    match (d.namespace.as_str(), d.name.as_ref()) {
        ("System", "String") => ty.kind == 14 && ty.data == u64::from(m.declaring_type),
        ("System.Text", "StringBuilder") => {
            ty.kind == 0x12 && ty.definition == Some(m.declaring_type)
        }
        _ => false,
    }
}

fn text_access(
    (name, set): (&str, bool),
    builder: bool,
    ret: u8,
    args: &[String],
    kind: impl Fn(usize) -> Option<u8>,
    receiver: &str,
    discard: &str,
) -> Option<String> {
    Some(match (name, set, ret, args) {
        ("Length", false, 8, []) => format!("{discard}{receiver}.Length"),
        ("Length", true, 1, [value]) if builder && kind(0) == Some(8) => {
            format!("{receiver}.Length = {value}")
        }
        ("Chars", false, 3, [i]) if kind(0) == Some(8) => format!("{discard}{receiver}[{i}]"),
        ("Chars", true, 1, [i, value]) if builder && kind(0) == Some(8) && kind(1) == Some(3) => {
            format!("{receiver}[{i}] = {value}")
        }
        _ => return None,
    })
}

fn size_leaf(bytes: &[u8], offset: i64) -> bool {
    if bytes.len() != 8 || offset % 4 != 0 || !(0..16384).contains(&offset) {
        return false;
    }
    let ldr = 0xb9400000u32 | ((offset as u32 / 4) << 10);
    bytes[..4] == ldr.to_le_bytes() && bytes[4..] == 0xd65f03c0u32.to_le_bytes()
}

// Interface dispatch is already bound to an exact declaration and a
// closed signature. Preserve static interface dispatch even if the SSA
// temporary is dynamic or its runtime class implements Item explicitly.
fn item_shape(owner: &str, set: bool, slot: u16) -> Option<usize> {
    if slot != u16::from(set) {
        return None;
    }
    match owner {
        "IList`1" => Some(1),
        "IReadOnlyList`1" if !set => Some(1),
        "IDictionary`2" => Some(2),
        "IReadOnlyDictionary`2" if !set => Some(2),
        _ => None,
    }
}

impl Writer<'_> {
    fn interface_item(
        &self,
        s: &Step,
        id: usize,
        receiver: &str,
        args: &[String],
        set: bool,
        discard: &str,
    ) -> Option<String> {
        let model = self.model;
        let f = model.md.methods.get(id)?;
        let d = model.typedef(f.declaring_type);
        let pc = s.ins.pc;
        let arity = item_shape(&d.name, set, f.slot)?;
        if !matches!(s.ins.flow, Flow::CallIndirect | Flow::JumpIndirect)
            || self.analysis.calls.get(&pc) != Some(&id)
            || d.flags & 0xa0 != 0xa0
            || d.bitfield & 1 != 0
            || f.flags & 0x440 != 0x440
            || d.namespace != "System.Collections.Generic"
            || !matches!(
                model.image(id),
                "mscorlib.dll" | "System.Private.CoreLib.dll"
            )
            || args.len() != 1 + usize::from(set)
            || s.read(1).is_none()
        {
            return None;
        }
        let ty = self.analysis.ty(s.read(0)?)?;
        let t = model.info(ty as u32)?;
        if t.by_ref
            || t.kind != 0x15
            || t.definition != Some(f.declaring_type)
            || !crate::layout::closed_element(model, t)
        {
            return None;
        }
        let types = crate::layout::arguments(model, t, d)?;
        let (sig, suffix) = self.analysis.specialized.get(&pc)?;
        let c = model
            .md
            .generic_containers
            .get(d.generic_container as usize)?;
        if types.len() != arity
            || !suffix.is_empty()
            || sig.declaring_type != f.declaring_type
            || sig.parameters.len() != args.len()
        {
            return None;
        }
        let variable = |idx: i32, pos: usize| {
            let v = model.info(idx as u32)?;
            (v.kind == 0x13 && !v.by_ref && v.data == u64::from(c.parameter_start) + pos as u64)
                .then_some(())
        };
        let parameter = f.parameters[0].type_index;
        let key = if arity == 1 {
            let index = model.info(parameter as u32)?;
            if index.by_ref || index.kind != 8 {
                return None;
            }
            parameter
        } else {
            variable(parameter, 0)?;
            types[0]
        };
        if sig.parameters[0].type_index != key {
            return None;
        }
        let element = types[arity - 1];
        if set {
            variable(f.parameters[1].type_index, arity - 1)?;
            if sig.parameters[1].type_index != element || s.read(2).is_none() {
                return None;
            }
        } else {
            variable(f.return_type, arity - 1)?;
            if sig.return_type != element {
                return None;
            }
        }
        // Keep conversions in their original evaluation order and avoid
        // invoking a dynamic binder on an explicitly implemented interface.
        let convert = |ty: i32, expr: &str| {
            let t = model.info(ty as u32)?;
            let name = model.ty(ty);
            if t.by_ref || name == "dynamic" {
                return None;
            }
            if matches!(t.kind, 4..=11) {
                Some(format!("unchecked(({name})({expr}))"))
            } else if crate::infer::reference(model, t) {
                if expr == "0" {
                    return Some(format!("({name})null"));
                }
                Some(format!("({name})({expr})"))
            } else {
                None
            }
        };
        let index = convert(key, &args[0])?;
        let owner = model.ty(ty);
        let target = format!("((global::System.Collections.Generic.{owner})({receiver}))[{index}]");
        if set {
            let value = convert(element, &args[1])?;
            Some(format!("{target} = {value}"))
        } else {
            Some(format!("{discard}{target}"))
        }
    }
}

impl Writer<'_> {
    pub(super) fn accessor(
        &self,
        s: &Step,
        id: usize,
        receiver: &str,
        args: &[String],
    ) -> Option<String> {
        let m = &self.model.md.methods[id];
        let text = matches!(
            m.name.as_ref(),
            "get_Chars" | "set_Chars" | "get_Length" | "set_Length"
        ) && text_owner(self.model, id, self.model.typedef(m.declaring_type));
        let shared = self.analysis.current_tails.contains(&s.ins.pc);
        if !text
            && !shared
            && s.ins.flow != Flow::CallIndirect
            && !self.analysis.specialized.contains_key(&s.ins.pc)
        {
            return None;
        }
        if !self.analysis.current_tails.is_empty()
            && s.read(0).is_some_and(|id| self.analysis.root(id) == 0)
            && self.model.md.methods[self.id].flags & 16 == 0
            && matches!(m.flags & 0x817, 0x804 | 0x806)
            && m.generic_container == -1
            && m.parameters.len() == args.len()
        {
            let d = self.model.md.types.get(m.declaring_type as usize)?;
            let index = i32::try_from(id.checked_sub(d.method_start as usize)?).ok()?;
            let props = properties(self.model, d)?;
            if let Some(name) = m.name.strip_prefix("set_")
                && props.iter().any(|p| p.name == name && p.set == index)
            {
                match args {
                    [value] => {
                        let value = if value == "0"
                            && self.model.info(m.parameters[0].type_index as u32)?.kind == 0x13
                        {
                            "default"
                        } else {
                            value
                        };
                        return Some(format!("this.{} = {value}", ident(name)));
                    }
                    [key, value] if shared && name == "Item" => {
                        return Some(format!("this[{key}] = {value}"));
                    }
                    _ => (),
                }
            } else if let Some(name) = m.name.strip_prefix("get_")
                && args.is_empty()
                && props.iter().any(|p| p.name == name && p.get == index)
            {
                return Some(format!("this.{}", ident(name)));
            }
        }
        if m.flags & 0x817 != 0x806 || m.parameters.len() != args.len() {
            return None;
        }
        let d = self.model.md.types.get(m.declaring_type as usize)?;
        let index = id.checked_sub(d.method_start as usize)?;
        if index >= d.method_count as usize {
            return None;
        }
        let (set, name) = property(m, index, properties(self.model, d)?)?;
        let ret = self.model.info(m.return_type as u32)?;
        if ret.by_ref || (ret.kind == 1) != set {
            return None;
        }
        let discard = if !set
            && matches!(s.ins.flow, Flow::Jump(_) | Flow::JumpIndirect)
            && self.model.return_mask(self.id) == 0
        {
            "_ = "
        } else {
            ""
        };
        if name == "Item" && d.flags & 0x20 != 0 && !args.is_empty() {
            return self.interface_item(s, id, receiver, args, set, discard);
        }
        if text {
            let kind = |i: usize| {
                self.model
                    .info(m.parameters.get(i)?.type_index as u32)
                    .filter(|t| !t.by_ref)
                    .map(|t| t.kind)
            };
            return text_access(
                (&name, set),
                d.name == "StringBuilder",
                ret.kind,
                args,
                kind,
                receiver,
                discard,
            );
        }
        match (set, args) {
            (false, []) => Some(format!("{discard}{receiver}.{name}")),
            (true, [value])
                if self
                    .model
                    .info(m.parameters[0].type_index as u32)
                    .is_some_and(|t| !t.by_ref) =>
            {
                Some(format!("{receiver}.{name} = {value}"))
            }
            (false, [index])
                if name == "Item"
                    && (collection(self.model, id, d)
                        || self.analysis.shared_pair.is_some()
                            && !self.analysis.equality_tails.is_empty()
                            && self.model.md.methods[self.id].declaring_type
                                == m.declaring_type
                            && s.read(0).is_some_and(|id| self.analysis.root(id) == 0)) =>
            {
                Some(format!("{discard}{receiver}[{index}]"))
            }
            _ => None,
        }
    }

    // Only the read side of List<T>'s private size has this public
    // representation. Verify the entire property body against the field.
    pub(super) fn list_count(&self, root: Id, f: Field) -> Option<String> {
        let model = self.model;
        if f.width != 4 || f.is_static || model.md.fields.get(f.number)?.name != "_size" {
            return None;
        }
        let ty = model.info(self.analysis.ty(root)? as u32)?;
        let owner = ty.definition?;
        let d = model.md.types.get(owner as usize)?;
        if d.name != "List`1"
            || ty.kind != 0x15
            || ty.by_ref
            || !crate::layout::closed_element(model, ty)
            || f.number.checked_sub(d.field_start as usize)? >= d.field_count as usize
        {
            return None;
        }
        let p = properties(model, d)?.iter().find(|p| p.name == "Count")?;
        let index = u32::try_from(p.get).ok()?;
        if index >= d.method_count {
            return None;
        }
        let id = d.method_start.checked_add(index)? as usize;
        let method = model.md.methods.get(id)?;
        if method.declaring_type != owner
            || method.name != "get_Count"
            || method.flags & 0x817 != 0x806
            || !method.parameters.is_empty()
            || method.generic_container != -1
            || model.info(method.return_type as u32)?.kind != 8
            || model.info(method.return_type as u32)?.by_ref
            || !collection(model, id, d)
        {
            return None;
        }
        let (pc, bytes) = model.body(id, 2).ok()?;
        if model.unique(pc) != Some(id) || !size_leaf(bytes, f.offset) {
            return None;
        }
        let value = self.values.get(root as usize).filter(|v| !v.is_empty())?;
        Some(format!("{}.Count", guarded(value)))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn accessor_requires_owner_relative_row_and_public_special_name() {
        let mut method = MethodDef {
            name: "get_Value".into(),
            declaring_type: 1,
            token: 0,
            return_type: 1,
            flags: 0x806,
            impl_flags: 0,
            slot: 0,
            generic_container: -1,
            parameter_start: 0,
            parameters: vec![],
        };
        let props = [PropertyDef {
            name: "Value".into(),
            get: 2,
            set: 7,
            attributes: 0,
            token: 0,
        }];
        assert_eq!(
            property(&method, 2, &props),
            Some((false, "Value".to_owned()))
        );
        assert!(property(&method, 7, &props).is_none());
        method.name = "set_Value".into();
        assert!(property(&method, 2, &props).is_none());
        assert_eq!(
            property(&method, 7, &props),
            Some((true, "Value".to_owned()))
        );
        for f in [0x804, 0x816, 6] {
            method.flags = f;
            assert!(property(&method, 7, &props).is_none());
        }
        method.flags = 0x806;
        method.name = "set_Another".into();
        assert!(property(&method, 7, &props).is_none());
    }

    #[test]
    fn count_requires_the_complete_leaf_body_and_exact_field_offset() {
        let mut bytes = [0xb9401800u32, 0xd65f03c0]
            .into_iter()
            .flat_map(u32::to_le_bytes)
            .collect::<Vec<_>>();
        assert!(size_leaf(&bytes, 24));
        assert!(!size_leaf(&bytes, 28));
        assert!(!size_leaf(&bytes, 25));
        assert!(!size_leaf(&bytes, 16408));
        bytes.extend(0xd503201fu32.to_le_bytes());
        assert!(!size_leaf(&bytes, 24));
        bytes[0] = 1;
        assert!(!size_leaf(&bytes[..8], 24));
    }
}

#[cfg(test)]
mod text_tests {
    use super::text_access;
    #[test]
    fn core_text_properties_require_matching_types_and_mutability() {
        let render = |builder, set, ret, index, value| {
            let args = ["i".to_owned(), "v".to_owned()];
            text_access(
                ("Chars", set),
                builder,
                ret,
                &args[..if set { 2 } else { 1 }],
                |i| [index, value][i],
                "s",
                if set { "" } else { "_ = " },
            )
        };
        for builder in [false, true] {
            assert_eq!(
                render(builder, false, 3, Some(8), None).as_deref(),
                Some("_ = s[i]")
            );
            for index in [Some(9), Some(10), None] {
                assert_eq!(render(builder, false, 3, index, None), None);
            }
            assert_eq!(render(builder, false, 7, Some(8), None), None);
        }
        assert_eq!(
            render(true, true, 1, Some(8), Some(3)).as_deref(),
            Some("s[i] = v")
        );
        assert_eq!(render(false, true, 1, Some(8), Some(3)), None);
        assert_eq!(render(true, true, 1, Some(8), Some(7)), None);
        assert_eq!(render(true, true, 1, Some(8), None), None);
        assert_eq!(
            text_access(("Length", false), false, 8, &[], |_| None, "s", "").as_deref(),
            Some("s.Length")
        );
        assert_eq!(
            text_access(
                ("Length", true),
                false,
                1,
                &["n".into()],
                |_| Some(8),
                "s",
                ""
            ),
            None
        );
        assert_eq!(
            text_access(
                ("Length", true),
                true,
                1,
                &["n".into()],
                |_| Some(8),
                "s",
                ""
            )
            .as_deref(),
            Some("s.Length = n")
        );
    }
}

#[cfg(test)]
mod item_tests {
    use super::item_shape;
    #[test]
    fn item_slots_are_relative_and_read_only_interfaces_have_no_setter() {
        for (owner, arity) in [("IList`1", 1), ("IDictionary`2", 2)] {
            assert_eq!(item_shape(owner, false, 0), Some(arity));
            assert_eq!(item_shape(owner, true, 1), Some(arity));
            assert_eq!(item_shape(owner, true, 0), None);
            assert_eq!(item_shape(owner, false, 1), None);
        }
        for name in ["IReadOnlyList`1", "IReadOnlyDictionary`2"] {
            assert!(item_shape(name, false, 0).is_some());
            assert_eq!(item_shape(name, true, 1), None);
        }
        assert_eq!(item_shape("Collection`1", false, 0), None);
    }
}
