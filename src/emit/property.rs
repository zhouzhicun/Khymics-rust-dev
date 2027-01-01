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
    property_row(method, index, props)
}

fn property_row(
    method: &MethodDef<'_>,
    index: usize,
    props: &[PropertyDef],
) -> Option<(bool, String)> {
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

// A final virtual method (e.g. an implicit interface implementation)
// cannot dispatch to an override. Ordinary virtual calls need slot proof.
// The setter/getter token, arity and signature must all describe the
// same non-indexed property. Never infer a property from its name alone.
fn direct_property(
    m: &MethodDef<'_>,
    index: usize,
    props: &[PropertyDef],
    returns_void: bool,
) -> Option<(bool, String)> {
    if !matches!(m.flags & 0xc47, 0x801 | 0x804 | 0x806) && m.flags & 0xd77 != 0x966
        || m.generic_container != -1
    {
        return None;
    }
    let (set, name) = property_row(m, index, props)?;
    (set == returns_void && m.parameters.len() == usize::from(set)).then_some((set, name))
}

// Keep writable HFA fields separate. An otherwise inaccessible lane
// may be read through a public property if its entire getter is precisely
// the load of that lane followed by RET. Metadata order is immaterial.
pub(super) fn readable_lanes(m: &Model<'_>, ty: i32) -> Option<Vec<String>> {
    if let Some(names) = m.hfa_members(ty) {
        return Some(names);
    }
    property_lanes(m, ty, false)
}

pub(super) fn writable_lanes(m: &Model<'_>, ty: i32, scalar_lanes: bool) -> Option<Vec<String>> {
    m.writable_hfa_members(ty, scalar_lanes).or_else(|| {
        if !scalar_lanes {
            return None;
        }
        property_lanes(m, ty, true)
    })
}

pub(super) fn property_lanes(m: &Model<'_>, ty: i32, write: bool) -> Option<Vec<String>> {
    let (bits, count) = m.hfa(ty)?;
    let t = m.info(ty as u32)?;
    let owner = t.definition?;
    let d = m.md.types.get(owner as usize)?;
    let bytes = bits / 8;
    if t.kind != 0x11
        || d.flags & 0x1f != 9
        || d.generic_container != -1
        || d.property_count < u32::from(count)
        || d.property_count > 128
        || d.field_count > 128
        || m.boxed_size(owner)? != 16 + u32::from(bytes * count)
    {
        return None;
    }
    // Neither a getter nor a setter should trigger strict type
    // initialization. An initializer must additionally bypass user code.
    let methods =
        m.md.methods
            .get(d.method_start as usize..d.method_start.checked_add(d.method_count)? as usize)?;
    if methods.iter().any(|f| match f.name.as_ref() {
        ".ctor" => write && f.parameters.is_empty(),
        ".cctor" => d.flags & 0x0010_0000 == 0 || f.flags & 16 == 0 || !f.parameters.is_empty(),
        _ => false,
    }) {
        return None;
    }
    let kind = if bits == 32 { 12 } else { 13 };
    let mut n = 0u8;
    for i in 0..d.field_count {
        let f = m.md.fields.get(d.field_start.checked_add(i)? as usize)?;
        let ft = m.info(f.type_index as u32)?;
        if ft.attributes & 0x50 != 0 {
            continue;
        }
        if ft.by_ref
            || ft.kind != kind
            || write && ft.attributes & 0x20 != 0
            || n >= count
            || m.native.field_offset(owner, i)? != 16 + i32::from(bytes * n)
        {
            return None;
        }
        n += 1;
    }
    if n != count {
        return None;
    }
    let props = properties(m, d)?;
    let mut lanes = vec![None; usize::from(count)];
    for p in props {
        let Ok(g) = u32::try_from(p.get) else {
            continue;
        };
        if g >= d.method_count {
            continue;
        }
        let id = d.method_start.checked_add(g)? as usize;
        let f = m.md.methods.get(id)?;
        if f.declaring_type != owner
            || f.flags & 0x440 != 0
            || f.impl_flags & 0x20 != 0
            || !f.parameters.is_empty()
        {
            continue;
        }
        let Some((false, name)) = property(f, g as usize, props) else {
            continue;
        };
        if name != p.name || props.iter().filter(|q| q.name == p.name).count() != 1 {
            continue;
        }
        let ret = m.info(f.return_type as u32)?;
        if ret.by_ref || ret.kind != kind {
            continue;
        }
        let Some(pc) = m.addresses.get(id).copied().flatten() else {
            continue;
        };
        let Some(code) = m.native.bytes_at(pc, 8) else {
            continue;
        };
        let load = u32::from_le_bytes(code.get(..4)?.try_into().ok()?);
        let expected = if bits == 32 { 0xbd40_0000 } else { 0xfd40_0000 };
        if load & !0x003f_fc00 != expected || code[4..] != 0xd65f_03c0u32.to_le_bytes() {
            continue;
        }
        if write {
            let Ok(set) = u32::try_from(p.set) else {
                continue;
            };
            if set >= d.method_count {
                continue;
            }
            let setter = d.method_start.checked_add(set)? as usize;
            let method = m.md.methods.get(setter)?;
            let [param] = method.parameters.as_slice() else {
                continue;
            };
            let arg = m.info(param.type_index as u32)?;
            let ret = m.info(method.return_type as u32)?;
            if method.declaring_type != owner
                || method.flags & 0x440 != 0
                || method.impl_flags & 0x20 != 0
                || arg.by_ref
                || arg.kind != kind
                || ret.kind != 1
                || ret.by_ref
                || property(method, set as usize, props) != Some((true, name.clone()))
            {
                continue;
            }
            let Some(pc) = m.addresses.get(setter).copied().flatten() else {
                continue;
            };
            // Same base, offset, precision and lane register as the
            // getter, differing only in the direction of the transfer.
            let store = load & !(1 << 22);
            let body = (u64::from(store) | 0xd65f_03c0_0000_0000).to_le_bytes();
            if m.native.bytes_at(pc, 8) != Some(&body[..]) {
                continue;
            }
        }
        if let Some(slot) = lanes.get_mut(((load >> 10) & 4095) as usize) {
            slot.get_or_insert(name);
            if lanes.iter().all(Option::is_some) {
                break;
            }
        }
    }
    lanes.into_iter().collect()
}

pub(super) fn collection(model: &Model<'_>, id: usize, d: &TypeDef) -> bool {
    matches!(
        model.image(id),
        "mscorlib.dll" | "System.Private.CoreLib.dll"
    ) && d.namespace == "System.Collections.Generic"
        && matches!(d.name.as_ref(), "List`1" | "Dictionary`2")
}

// Non-generic framework collections expose object-valued indexers.
// Check the real property row and both sides of the ABI before spelling
// its accessor as an indexer. User members named Item are not evidence.
pub(super) fn object_indexer(model: &Model<'_>, id: usize) -> bool {
    let m = &model.md.methods[id];
    let d = model.typedef(m.declaring_type);
    if d.namespace != "System.Collections"
        || d.flags & 0x20 != 0
        || !matches!(
            model.image(id),
            "mscorlib.dll" | "System.Private.CoreLib.dll"
        )
        || d.generic_container != -1
        || m.flags & 0x40 == 0
    {
        return false;
    }
    let Some(index) = id.checked_sub(d.method_start as usize) else {
        return false;
    };
    if index >= d.method_count as usize {
        return false;
    }
    let Some((set, name)) = properties(model, d).and_then(|props| property(m, index, props)) else {
        return false;
    };
    let exact = |i: i32, k: u8| {
        model
            .info(i as u32)
            .is_some_and(|t| !t.by_ref && t.kind == k)
    };
    let key = match d.name.as_ref() {
        "Hashtable" | "SortedList" => 0x1c,
        "ArrayList" => 8,
        _ => return false,
    };
    name == "Item"
        && m.parameters.len() == 1 + usize::from(set)
        && exact(m.parameters[0].type_index, key)
        && (!set || exact(m.parameters[1].type_index, 0x1c))
        && exact(m.return_type, if set { 1 } else { 0x1c })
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

// Use the caller's declaration, not a downstream constraint inferred from
// the same call. An in parameter or a copied value may require a defensive
// copy and cannot be used as an alias of the original mutable struct.
fn ref_place(t: crate::native::TypeInfo, owner: u32) -> bool {
    t.kind == 0x11 && t.by_ref && t.attributes & 1 == 0 && t.definition == Some(owner)
}

impl Writer<'_> {
    fn original_receiver(&self, s: &Step, receiver: &str) -> Option<crate::native::TypeInfo> {
        let root = self.analysis.root(s.read(0)?) as usize;
        let declared = (*self.argument_types.get(root)?)?;
        if receiver.is_empty() || self.values.get(root)? != receiver {
            return None;
        }
        self.model.info(declared as u32)
    }

    fn direct_accessor(
        &self,
        s: &Step,
        id: usize,
        receiver: &str,
        args: &[String],
    ) -> Option<String> {
        let (Flow::Call(target) | Flow::Jump(target)) = s.ins.flow else {
            return None;
        };
        let model = self.model;
        let m = &model.md.methods[id];
        if m.flags & 0x800 == 0
            || m.parameters.len() != args.len()
            || model.unique(target) != Some(id)
        {
            return None;
        }
        let d = model.md.types.get(m.declaring_type as usize)?;
        let index = id.checked_sub(d.method_start as usize)?;
        let ret = model.info(m.return_type as u32)?;
        if index >= d.method_count as usize || d.flags & 0x20 != 0 || ret.by_ref {
            return None;
        }
        let props = properties(model, d)?;
        if d.generic_container != -1 {
            // An exact input declaration fixes the closed collection type.
            // The open setter's T may be a pointer to a struct copy; do not
            // treat that address as the value being assigned.
            let declared = self.original_receiver(s, receiver)?;
            if !collection(model, id, d)
                || d.name != "List`1"
                || declared.by_ref
                || declared.kind != 0x15
                || declared.definition != Some(m.declaring_type)
                || !crate::layout::closed_element(model, declared)
                || crate::layout::arguments(model, declared, d)?.len() != 1
            {
                return None;
            }
            let (set, name) = property(m, index, props)?;
            let discard = if matches!(s.ins.flow, Flow::Jump(_)) && model.return_mask(self.id) == 0
            {
                "_ = "
            } else {
                ""
            };
            let int_arg = m
                .parameters
                .first()
                .and_then(|p| model.info(p.type_index as u32))
                .is_some_and(|v| !v.by_ref && v.kind == 8)
                && s.read(1).is_some();
            return match (name.as_str(), set, args) {
                ("Item", false, [key])
                    if m.flags & 0xd77 == 0x966
                        && int_arg
                        && ret.kind == 0x13
                        && ret.data
                            == u64::from(
                                model
                                    .md
                                    .generic_containers
                                    .get(d.generic_container as usize)?
                                    .parameter_start,
                            ) =>
                {
                    Some(format!("{discard}{receiver}[unchecked((int)({key}))]"))
                }
                ("Item", true, [key, value])
                    if m.flags & 0xd77 == 0x966
                        && int_arg
                        && ret.kind == 1
                        && self.record_operand(s.ins.pc, 2).is_some() =>
                {
                    Some(format!("{receiver}[unchecked((int)({key}))] = {value}"))
                }
                ("Capacity", false, []) if m.flags & 0xc47 == 0x806 && ret.kind == 8 => {
                    Some(format!("{discard}{receiver}.Capacity"))
                }
                ("Capacity", true, [value])
                    if m.flags & 0xc47 == 0x806 && ret.kind == 1 && int_arg =>
                {
                    Some(format!("{receiver}.Capacity = unchecked((int)({value}))"))
                }
                _ => None,
            };
        }
        // A parameterized framework Item property on an exact mutable
        // stack receiver. Require its metadata getter and unambiguous int
        // signature. A method named get_Item alone is insufficient.
        if let [key] = args
            && let crate::stack::Action::Borrow(k) = self.stack.action(s.ins.pc, 0)
            && self.stack.typed.get(&k) == Some(&d.byval_type)
            && receiver == format!("__stack{k}")
            && model.info(d.byval_type as u32)?.kind == 0x11
            && d.bitfield & 3 == 1
            && d.flags & 7 == 1
            && m.flags & 0xc57 == 0x806
            && ret.kind != 1
            && d.method_count <= 1024
            && let Some((false, name)) = property(m, index, props)
            && name == "Item"
            && !crate::model::user_image(model.image(id))
            && model
                .info(m.parameters.first()?.type_index as u32)
                .is_some_and(|t| !t.by_ref && t.kind == 8)
        {
            let start = d.method_start as usize;
            let exact = model
                .md
                .methods
                .get(start..start + d.method_count as usize)?
                .iter()
                .filter(|f| {
                    f.name == m.name
                        && f.parameters.len() == 1
                        && model
                            .info(f.parameters[0].type_index as u32)
                            .is_some_and(|t| !t.by_ref && t.kind == 8)
                })
                .count();
            if exact == 1 {
                return Some(format!("{receiver}[unchecked((int)({key}))]"));
            }
        }
        let (set, name) = direct_property(m, index, props, ret.kind == 1)?;
        let image = model
            .md
            .images
            .get(*model.image_of_type.get(m.declaring_type as usize)?)?;
        if crate::model::user_image(&image.name) && model.projected_property(id).is_none() {
            return None;
        }
        let caller = &model.md.methods[self.id];
        let same = caller.declaring_type == m.declaring_type;
        let info = model.info(d.byval_type as u32)?;
        let target = if m.flags & 7 == 4 && !same {
            // A cast to the base type is illegal for a protected member.
            // Use base only on the original this and the immediate parent.
            let child = model.typedef(caller.declaring_type);
            let parent = model.info(child.parent_type as u32)?;
            if m.flags & 16 != 0
                || caller.flags & 16 != 0
                || receiver != "this"
                || self.analysis.root(s.read(0)?) != 0
                || parent.by_ref
                || parent.kind != 0x12
                || parent.definition != Some(m.declaring_type)
                || info.kind != 0x12
                || exact::public_type(d).is_none()
            {
                return None;
            }
            "base".to_owned()
        } else if m.flags & 7 != 6 {
            if !same || info.kind != 0x12 || d.name.is_empty() || ident(&d.name) != d.name {
                return None;
            }
            if m.flags & 16 != 0 {
                exact::public_type(d).unwrap_or_else(|| d.name.clone())
            } else if receiver == "this"
                && caller.flags & 16 == 0
                && self.analysis.root(s.read(0)?) == 0
            {
                "this".to_owned()
            } else if !receiver.is_empty() && receiver != "0" {
                format!("(({})(object)({receiver}))", d.name)
            } else {
                return None;
            }
        } else if m.flags & 16 != 0 {
            exact::public_type(d)?
        } else if info.kind == 0x11
            && (matches!(
                self.stack.action(s.ins.pc, 0),
                crate::stack::Action::Borrow(k) if self.stack.typed.get(&k) == Some(&d.byval_type)
            ) || self.original_receiver(s, receiver).is_some_and(|t| {
                ref_place(t, m.declaring_type)
                    || receiver != "this"
                        && t.kind == 0x11
                        && !t.by_ref
                        && t.definition == Some(m.declaring_type)
                        && crate::layout::indirect_size(model, t).is_some()
            }))
        {
            // Take the property on the place itself. A cast would copy
            // a mutable value type and silently lose writes by its getter.
            receiver.to_owned()
        } else {
            // A value-type receiver may be an interior address. An
            // object cast would box a copy and lose mutations.
            let owner = exact::public_type(d)?;
            if info.kind != 0x12
                || info.by_ref
                || info.definition != Some(m.declaring_type)
                || receiver.is_empty()
                || receiver == "0"
            {
                return None;
            }
            if receiver == "this" {
                format!("(({owner})this)")
            } else {
                format!("(({owner})(object)({receiver}))")
            }
        };
        if set {
            let value = model.info(m.parameters.first()?.type_index as u32)?;
            if value.by_ref || value.kind == 1 {
                return None;
            }
            Some(format!("{target}.{name} = {}", args[0]))
        } else {
            let discard = if matches!(s.ins.flow, Flow::Jump(_)) && model.return_mask(self.id) == 0
            {
                "_ = "
            } else {
                ""
            };
            Some(format!("{discard}{target}.{name}"))
        }
    }

    fn interface_tail(&self, s: &Step, mid: usize) -> bool {
        let m = self.model;
        let f = &m.md.methods[mid];
        f.flags & 0x400 != 0
            && self.analysis.calls.get(&s.ins.pc) == Some(&mid)
            && s.read(0)
                .and_then(|v| self.analysis.ty(self.analysis.root(v)))
                .and_then(|ty| m.info(ty as u32))
                .is_some_and(|t| {
                    !t.by_ref && t.kind == 0x12 && t.definition == Some(f.declaring_type)
                })
    }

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
            if s.ins.flow == Flow::JumpIndirect {
                // A virtual tail call must still dispatch using the declaring
                // slot, including an override hidden by a derived member.
                let d = self.model.typedef(m.declaring_type);
                if m.flags & 0x857 != 0x846
                    || m.generic_container != -1
                    // For an interface tail the binding also proves the
                    // slot lookup. Require an exact declared receiver to
                    // keep explicit implementations and hidden properties.
                    || d.flags & 0x20 != 0 && !self.interface_tail(s, id)
                    || m.slot == u16::MAX
                    || self.analysis.calls.get(&s.ins.pc) != Some(&id)
                    || self
                        .original_receiver(s, receiver)
                        .or_else(|| {
                            // A virtual tail can also consume a typed SSA local.
                            // Use only the exact receiver and declaring type.
                            let id = self.analysis.root(s.read(0)?);
                            let t = self.model.info(self.analysis.ty(id)? as u32)?;
                            (!t.by_ref
                                && t.definition == Some(m.declaring_type)
                                && !receiver.is_empty()
                                && self.values.get(id as usize)? == receiver)
                                .then_some(t)
                        })?
                        .kind
                        != 0x12
                    || self.model.info(d.byval_type as u32)?.kind != 0x12
                {
                    return None;
                }
                let owner = exact::public_type(d)?;
                let index = id.checked_sub(d.method_start as usize)?;
                if index >= d.method_count as usize || m.parameters.len() != args.len() {
                    return None;
                }
                let (set, name) = property(m, index, properties(self.model, d)?)?;
                let ret = self.model.info(m.return_type as u32)?;
                if ret.by_ref || (ret.kind == 1) != set {
                    return None;
                }
                let member = format!("(({owner})(object)({receiver})).{name}");
                return match (set, args) {
                    (false, []) if self.model.return_mask(self.id) == 0 => {
                        Some(format!("_ = {member}"))
                    }
                    (false, []) => Some(member),
                    (true, [value])
                        if !self.model.info(m.parameters[0].type_index as u32)?.by_ref =>
                    {
                        Some(format!("{member} = {value}"))
                    }
                    _ => None,
                };
            }
            return self
                .direct_accessor(s, id, receiver, args)
                .or_else(|| self.closed_accessor(s, id, receiver, args));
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
        if name == "Item"
            && object_indexer(self.model, id)
            && self.analysis.calls.get(&s.ins.pc) == Some(&id)
            && matches!(s.ins.flow, Flow::CallIndirect | Flow::JumpIndirect)
        {
            return match args {
                [key] => Some(format!("{discard}{receiver}[{key}]")),
                [key, value] => Some(format!("{receiver}[{key}] = {value}")),
                _ => None,
            };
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
        self.list_count_field(root, f)?;
        let value = self.values.get(root as usize).filter(|v| !v.is_empty())?;
        Some(format!("{}.Count", guarded(value)))
    }

    pub(super) fn list_count_field(&self, root: Id, f: Field) -> Option<()> {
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
        Some(())
    }
}

impl Writer<'_> {
    // Only the registered core collections below are known to expose
    // Item as the default property. A row alone proves a named property,
    // but does not prove that an arbitrary Item is an indexer.
    pub(super) fn closed_property(
        &self,
        id: usize,
        closed: &MethodDef<'_>,
    ) -> Option<(bool, String)> {
        let m = self.model;
        let f = m.md.methods.get(id)?;
        let d = m.md.types.get(f.declaring_type as usize)?;
        let offset = id.checked_sub(d.method_start as usize)?;
        if offset >= d.method_count as usize {
            return None;
        }
        let (set, name) = property(f, offset, properties(m, d)?)?;
        let ret = m.info(closed.return_type as u32)?;
        if ret.by_ref
            || (ret.kind == 1) != set
            || !closed
                .parameters
                .iter()
                .all(|p| m.info(p.type_index as u32).is_some_and(|t| !t.by_ref))
        {
            return None;
        }
        if closed.parameters.len() == usize::from(set) {
            return Some((set, name));
        }
        if name != "Item"
            || !collection(m, id, d)
            || closed.parameters.len() != 1 + usize::from(set)
        {
            return None;
        }
        let key = m.info(closed.parameters[0].type_index as u32)?;
        if !(key.kind == 8 || d.name == "Dictionary`2" && key.kind == 14) {
            return None;
        }
        let value = if set {
            m.info(closed.parameters[1].type_index as u32)?
        } else {
            ret
        };
        crate::infer::reference(m, value).then_some((set, name))
    }

    fn closed_accessor(
        &self,
        s: &Step,
        id: usize,
        receiver: &str,
        args: &[String],
    ) -> Option<String> {
        if self.model.md.methods.get(id)?.flags & 0x800 == 0 {
            return None;
        }
        let (declared, closed) = self.closed_member(s, id)?;
        if self.result_name(declared).is_none()
            || args.len() != closed.parameters.len()
            || receiver.is_empty()
        {
            return None;
        }
        let (set, name) = self.closed_property(id, &closed)?;
        let discard = if !set
            && matches!(s.ins.flow, Flow::Jump(_))
            && self.model.return_mask(self.id) == 0
        {
            "_ = "
        } else {
            ""
        };
        if args.len() == usize::from(set) {
            return Some(if set {
                format!("{receiver}.{name} = {}", args[0])
            } else {
                format!("{discard}{receiver}.{name}")
            });
        }
        let key = if self
            .model
            .info(closed.parameters[0].type_index as u32)?
            .kind
            == 8
        {
            format!("unchecked((int)({}))", args[0])
        } else {
            format!("(string)({})", args[0])
        };
        Some(if set {
            format!("{receiver}[{key}] = {}", args[1])
        } else {
            format!("{discard}{receiver}[{key}]")
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn private_lanes_need_matching_registered_loads_and_public_properties() {
        let mut elf = crate::native::tests::example();
        elf[0x480..0x48b].copy_from_slice(b"Example.dll");
        let mut put = |at: usize, x: u64| elf[at..at + 8].copy_from_slice(&x.to_le_bytes());
        put(0x688, 0x8011_0000); // value type 0
        put(0x698, 0x000c_0001); // private float 1
        put(0x690, 0);
        put(0x6b8, 0x0001_0000); // void 3
        put(0x130, 0xd65f03c0_bd000400); // str s0,[x0,#4]; ret
        put(0x138, 0xd65f03c0_bd000000); // str s0,[x0]; ret
        put(0x140, 0xd65f03c0_bd000001); // wrong source
        put(0x148, 0xd503201f_bd000000); // successor unknown
        put(0x6f0, 16 | (20 << 32));
        put(0x6e0, 24);
        put(0x100, 0xd65f03c0_bd400400); // ldr s0,[x0,#4]; ret
        put(0x108, 0xd65f03c0_bd400000); // ldr s0,[x0]; ret
        put(0x110, 0xd65f03c0_fd400000); // wrong precision
        put(0x118, 0xd65f03c0_bd400020); // wrong receiver
        put(0x120, 0xd65f03c0_bd400001); // wrong output
        put(0x128, 0xd503201f_bd400000); // no immediate return
        let input = crate::input::Inputs {
            elf,
            metadata: crate::metadata::tests::fixture(31, 4),
        };
        let mut m = Model::load(&input).unwrap();
        let d = &mut m.md.types[0];
        d.flags = 9;
        d.bitfield = 1;
        d.generic_container = -1;
        d.byval_type = 0;
        d.field_start = 0;
        d.field_count = 2;
        d.property_start = 0;
        d.property_count = 2;
        d.method_count = 2;
        d.method_start = 0;
        m.md.fields.clear();
        m.md.properties.clear();
        m.md.methods.resize(2, m.md.methods[0].clone());
        for (i, name) in ["Back", "Front"].into_iter().enumerate() {
            m.md.fields.push(crate::metadata::FieldDef {
                name: format!("_{name}").into(),
                type_index: 1,
                token: 0,
            });
            m.md.properties.push(PropertyDef {
                name: name.into(),
                get: i as i32,
                set: -1,
                attributes: 0,
                token: 0,
            });
            let f = &mut m.md.methods[i];
            f.name = format!("get_{name}").into();
            f.parameters.clear();
            f.flags = 0x806;
            f.return_type = 1;
            f.generic_container = -1;
            f.declaring_type = 0;
        }
        m.addresses = vec![Some(0x4100), Some(0x4108)];
        assert_eq!(m.hfa(0), Some((32, 2)));
        assert!(m.hfa_members(0).is_none());
        assert_eq!(readable_lanes(&m, 0).unwrap(), ["Front", "Back"]);
        assert!(m.writable_hfa_members(0, true).is_none());
        for bad in [
            None,
            Some(0x4100),
            Some(0x4110),
            Some(0x4118),
            Some(0x4120),
            Some(0x4128),
        ] {
            m.addresses[1] = bad;
            assert!(readable_lanes(&m, 0).is_none());
        }
        m.addresses[1] = Some(0x4108);
        m.md.methods[1].flags = 0x804;
        assert!(readable_lanes(&m, 0).is_none());
        m.md.methods[1].flags = 0x806;
        assert!(writable_lanes(&m, 0, true).is_none());
        m.md.types[0].method_count = 4;
        m.md.methods.resize(4, m.md.methods[0].clone());
        for (i, p) in m.md.properties.iter_mut().enumerate() {
            p.set = (i + 2) as i32;
            let f = &mut m.md.methods[i + 2];
            f.name = format!("set_{}", p.name).into();
            f.return_type = 3;
            f.parameters.push(crate::metadata::Parameter {
                name: "value".into(),
                type_index: 1,
                token: 0,
            });
        }
        m.addresses.extend([Some(0x4130), Some(0x4138)]);
        assert_eq!(writable_lanes(&m, 0, true).unwrap(), ["Front", "Back"]);
        assert!(writable_lanes(&m, 0, false).is_none());
        for bad in [None, Some(0x4130), Some(0x4108), Some(0x4140), Some(0x4148)] {
            m.addresses[3] = bad;
            assert!(writable_lanes(&m, 0, true).is_none());
        }
        m.addresses[3] = Some(0x4138);
        m.md.types[0].method_count = 5;
        m.md.methods.push(m.md.methods[0].clone());
        m.md.methods[4].name = ".ctor".into();
        assert!(writable_lanes(&m, 0, true).is_none());
        m.md.methods[4].name = ".cctor".into();
        assert!(writable_lanes(&m, 0, true).is_none());
        assert!(readable_lanes(&m, 0).is_none());
        m.md.types[0].method_count = 4;
        m.md.methods[0].impl_flags = 0x20;
        assert!(readable_lanes(&m, 0).is_none());
        m.md.methods[0].impl_flags = 0;
        assert!(readable_lanes(&m, 0).is_some());
        m.md.properties[1].get = 0;
        assert!(readable_lanes(&m, 0).is_none());
    }

    #[test]
    fn framework_object_indexer_checks_signature_image_and_property_token() {
        let mut elf = crate::native::tests::example();
        elf[0x480..0x48b].copy_from_slice(b"Example.dll");
        elf[0x688..0x690].copy_from_slice(&0x1c0000u64.to_le_bytes());
        let input = crate::input::Inputs {
            elf,
            metadata: crate::metadata::tests::fixture(31, 4),
        };
        let mut m = Model::load(&input).unwrap();
        m.md.images[0].name = "mscorlib.dll".into();
        let d = &mut m.md.types[0];
        d.generic_container = -1;
        d.name = "Hashtable".into();
        d.namespace = "System.Collections".into();
        d.property_start = 0;
        d.property_count = 1;
        d.method_start = 0;
        d.method_count = 1;
        m.md.properties = vec![PropertyDef {
            name: "Item".into(),
            get: 0,
            set: -1,
            token: 0,
            attributes: 0,
        }];
        let f = &mut m.md.methods[0];
        f.name = "get_Item".into();
        f.flags = 0x846;
        f.generic_container = -1;
        f.return_type = 0;
        f.parameters[0].type_index = 0;
        assert!(object_indexer(&m, 0));
        m.md.types[0].name = "SortedList".into();
        assert!(object_indexer(&m, 0));
        m.md.types[0].name = "ArrayList".into();
        assert!(!object_indexer(&m, 0)); // object cannot bind an int index
        m.md.types[0].name = "Hashtable".into();
        m.md.properties[0].get = 1;
        assert!(!object_indexer(&m, 0));
        m.md.properties[0].get = 0;
        m.md.images[0].name = "Example.dll".into();
        assert!(!object_indexer(&m, 0));
        m.md.images[0].name = "mscorlib.dll".into();
        m.md.methods[0].parameters.clear();
        assert!(!object_indexer(&m, 0));
    }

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
        method.flags = 0x816;
        method.name = "get_Value".into();
        assert_eq!(
            direct_property(&method, 2, &props, false),
            Some((false, "Value".into()))
        );
        assert!(direct_property(&method, 2, &props, true).is_none());
        assert!(direct_property(&method, 3, &props, false).is_none());
        for flags in [0x801, 0x804, 0x9e6] {
            method.flags = flags;
            assert!(direct_property(&method, 2, &props, false).is_some());
        }
        method.flags = 0x846; // replacing a direct call by virtual dispatch is unsafe
        assert!(direct_property(&method, 2, &props, false).is_none());
        method.flags = 0x806;
        method.parameters.push(crate::metadata::Parameter {
            name: "value".into(),
            type_index: 8,
            token: 0,
        });
        assert!(direct_property(&method, 2, &props, false).is_none());
        method.name = "set_Value".into();
        assert_eq!(
            direct_property(&method, 7, &props, true),
            Some((true, "Value".into()))
        );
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

#[test]
fn only_the_declared_mutable_struct_address_is_a_receiver_place() {
    use crate::native::TypeInfo;
    let t = TypeInfo {
        kind: 0x11,
        attributes: 0,
        by_ref: true,
        definition: Some(7),
        data: 7,
    };
    assert!(ref_place(t, 7));
    assert!(ref_place(TypeInfo { attributes: 2, ..t }, 7));
    assert!(!ref_place(TypeInfo { attributes: 1, ..t }, 7));
    assert!(!ref_place(TypeInfo { kind: 0x12, ..t }, 7));
    assert!(!ref_place(TypeInfo { by_ref: false, ..t }, 7));
    assert!(!ref_place(t, 8));
}
