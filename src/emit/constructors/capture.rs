//! A delegate constructor transports a metadata method and an object.
//! Recover a method group only for an exact closed signature and a known
//! receiver. Do not turn an open delegate into a closed one.
use super::*;
mod singleton;

fn signature(m: &Model<'_>, a: &MethodDef, b: &MethodDef) -> bool {
    let same = |x, y, result| {
        let (Some(x), Some(y)) = (m.info(x), m.info(y)) else {
            return false;
        };
        !x.by_ref
            && !y.by_ref
            && x.kind == y.kind
            && x.data == y.data
            && ((result && x.kind == 1) || crate::layout::closed_element(m, x))
    };
    a.parameters.len() == b.parameters.len()
        && same(a.return_type as u32, b.return_type as u32, true)
        && a.parameters
            .iter()
            .zip(&b.parameters)
            .all(|(x, y)| same(x.type_index as u32, y.type_index as u32, false))
}

fn target(m: &Model<'_>, caller: u32, id: usize) -> Option<String> {
    let f = m.md.methods.get(id)?;
    let owner = f.declaring_type;
    let d = m.md.types.get(owner as usize)?;
    // No virtual dispatch, boxing, generic substitution or special members.
    if f.flags & 0xc40 != 0
        || f.generic_container != -1
        || d.generic_container != -1
        || d.bitfield & 1 != 0
        || d.flags & 0x20 != 0
        || f.name.is_empty()
        || d.method_count > 1024
    {
        return None;
    }
    if owner != caller {
        let same = m.image_of_type.get(owner as usize)? == m.image_of_type.get(caller as usize)?;
        match f.flags & 7 {
            6 => (),
            3 | 5 if same => (),
            _ => return None,
        }
    }
    // C# normalization can merge distinct compiler-generated names.
    let name = ident(&f.name);
    let start = d.method_start as usize;
    let end = d.method_start.checked_add(d.method_count)? as usize;
    if !(start..end).contains(&id)
        || m.md
            .methods
            .get(start..end)?
            .iter()
            .enumerate()
            .any(|(i, other)| i + start != id && ident(&other.name) == name)
    {
        return None;
    }
    Some(name)
}

impl Writer<'_> {
    pub(in crate::emit) fn delegate_group(
        &self,
        s: &Step,
        ty: i32,
        ctor: &MethodDef,
        args: &[String],
    ) -> Option<String> {
        let m = self.model;
        let [object, pointer] = ctor.parameters.as_slice() else {
            return None;
        };
        let [receiver, label] = args else { return None };
        let plain = |index: i32, kind| {
            m.info(index as u32)
                .is_some_and(|v| !v.by_ref && v.kind == kind)
        };
        if !instance(m, ctor)
            || m.info(ty as u32)?.definition != Some(ctor.declaring_type)
            || !plain(object.type_index, 0x1c)
            || !plain(pointer.type_index, 0x18)
        {
            return None;
        }
        let source = self.analysis.root(s.read(2)?);
        if !self.facts.fixed_methods.contains(&source)
            || self.g.uses[source as usize] != 1
            || self.facts.derefs.get(&source)? != label
        {
            return None;
        }
        let id = *self.facts.methods.get(&source)?;
        let callback = m.md.methods.get(id)?;
        let (_, invoke, _) = crate::infer::delegate_invoke(m, ty)?;
        if !signature(m, &invoke, callback) {
            return None;
        }
        let caller = &m.md.methods[self.id];
        let name = target(m, caller.declaring_type, id)?;
        let owner = callback.declaring_type;
        let base = if callback.flags & 16 != 0 {
            // A closed static delegate would bind its first argument.
            if receiver != "0" {
                return None;
            }
            bare(&m.typedef(owner).name)
        } else {
            let rx = self.analysis.root(s.read(1)?);
            let ty = self.analysis.ty(rx)?;
            let t = m.info(ty as u32)?;
            if t.kind != 0x12 || t.by_ref || t.definition != Some(owner) {
                return None;
            }
            if rx == 0
                && caller.flags & 16 == 0
                && caller.declaring_type == owner
                && receiver == "this"
            {
                "this".to_string()
            } else if self.values.get(rx as usize)? == receiver
                && (self.constructed.contains(&rx) || self.readonly_receiver(rx, owner).is_some())
            {
                // Bind statically even when the SSA temporary is dynamic.
                format!("(({})(object)({receiver}))", m.ty(ty))
            } else {
                return None;
            }
        };
        Some(format!("{base}.{name}"))
    }
}
