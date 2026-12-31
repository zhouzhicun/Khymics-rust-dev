//! Restore the class dispatch chain only when each declaration can also
//! appear in the C# hierarchy printed by this exporter.
use super::{Model, relation};
use crate::metadata::{MethodDef, TypeDef};

const FINAL: u16 = 0x20;
const VIRTUAL: u16 = 0x40;
const NEW_SLOT: u16 = 0x100;
const ABSTRACT: u16 = 0x400;
const INTERFACE: u32 = 0x20;
const ABSTRACT_CLASS: u32 = 0x80;
const SEALED: u32 = 0x100;

fn slot_word(m: &Model<'_>, d: &TypeDef, slot: u16) -> Option<u32> {
    if u32::from(slot) >= d.vtable_count {
        return None;
    }
    m.md.vtable_methods
        .get(d.vtable_start.checked_add(u32::from(slot))? as usize)
        .copied()
}

fn declares_slot(m: &Model<'_>, d: &TypeDef, id: usize, f: &MethodDef<'_>) -> bool {
    let Some(word) = slot_word(m, d, f.slot) else {
        return false;
    };
    if f.flags & ABSTRACT != 0 {
        // On recent Unity versions a marked Invalid entry represents a
        // pure abstract slot. It never proves the identity of a concrete one.
        return word == 1
            && matches!(m.md.version, 27 | 29 | 31 | 39)
            && d.flags & (ABSTRACT_CLASS | SEALED) == ABSTRACT_CLASS
            && m.addresses.get(id) == Some(&None);
    }
    word >> 29 == 3
        && (m.md.version <= 24 || word & 1 != 0)
        && ((word & 0x1fff_ffff) >> u32::from(m.md.version > 24)) as usize == id
}

fn methods(d: &TypeDef) -> Option<std::ops::Range<usize>> {
    Some(d.method_start as usize..d.method_start.checked_add(d.method_count)? as usize)
}

fn same_type(m: &Model<'_>, a: i32, b: i32) -> bool {
    let (Some(a), Some(b)) = (m.info(a as u32), m.info(b as u32)) else {
        return false;
    };
    a.kind == b.kind
        && a.by_ref == b.by_ref
        && (!a.by_ref || a.attributes & 3 == b.attributes & 3)
        && match a.kind {
            1..=14 | 0x18 | 0x19 | 0x1c => true,
            0x11 | 0x12 => a.definition.is_some() && a.definition == b.definition,
            0x14 | 0x15 | 0x1d => a.data != 0 && a.data == b.data,
            _ => false,
        }
}

fn parent(m: &Model<'_>, owner: usize) -> Option<usize> {
    let index = m.md.types.get(owner)?.parent_type;
    let t = m.info(index.try_into().ok()?)?;
    if t.by_ref {
        return None;
    }
    // Object is implicit and its primitive Il2CppType stores the type
    // definition in data. Check that registration in both directions.
    if t.kind == 0x1c {
        let ix = usize::try_from(t.data).ok()?;
        let d = m.md.types.get(ix)?;
        let own = m.info(d.byval_type.try_into().ok()?)?;
        return (d.namespace == "System"
            && d.name == "Object"
            && own.kind == t.kind
            && !own.by_ref
            && own.data == t.data)
            .then_some(ix);
    }
    if t.kind != 0x12 {
        return None;
    }
    relation(m, owner, index, false)?;
    Some(t.definition? as usize)
}

fn accessible(m: &Model<'_>, child: usize, base: usize) -> bool {
    let child_access = m.md.methods[child].flags & 7;
    let base_access = m.md.methods[base].flags & 7;
    if m.image_of_type
        .get(m.md.methods[child].declaring_type as usize)
        != m.image_of_type
            .get(m.md.methods[base].declaring_type as usize)
    {
        // protected internal becomes protected outside the assembly.
        matches!((child_access, base_access), (4, 4 | 5) | (6, 6))
    } else {
        child_access == base_access
    }
}

fn same_parameters(m: &Model<'_>, f: &MethodDef<'_>, g: &MethodDef<'_>) -> bool {
    f.parameters.len() == g.parameters.len()
        && f.parameters
            .iter()
            .zip(&g.parameters)
            .all(|(a, b)| same_type(m, a.type_index, b.type_index))
}

fn can_override(m: &Model<'_>, id: usize, base: usize) -> bool {
    let f = &m.md.methods[id];
    let g = &m.md.methods[base];
    // A property or event in an external assembly cannot be overridden
    // using its method-shaped accessor. A concrete user method with no
    // address gets only a comment, leaving no declaration to override.
    let available = if crate::model::user_image(m.image(base)) {
        g.flags & ABSTRACT != 0 || m.addresses.get(base).is_some_and(Option::is_some)
    } else {
        g.flags & 0x800 == 0
    };
    available
        && g.flags & FINAL == 0
        && accessible(m, id, base)
        && g.name == f.name
        && g.generic_container < 0
        && f.generic_container < 0
        && same_type(m, g.return_type, f.return_type)
        && same_parameters(m, g, f)
}

fn class_dispatch(m: &Model<'_>, mut id: usize) -> Option<(&'static str, Option<usize>)> {
    let mut nearest = None;
    let leaf = &m.md.methods[id];
    let mut owner = leaf.declaring_type as usize;
    let mut inherited = None;
    // A bounded walk handles intermediate classes which just inherit a slot.
    for _ in 0..64 {
        let d = m.md.types.get(owner)?;
        let f = &m.md.methods[id];
        if d.bitfield & 1 != 0
            || d.flags & INTERFACE != 0
            || d.flags & (ABSTRACT_CLASS | SEALED) == (ABSTRACT_CLASS | SEALED)
        {
            return None;
        }
        let word = slot_word(m, d, f.slot)?;
        if inherited.is_some_and(|w| w != word) {
            return None;
        }
        let mut declaration = None;
        for n in methods(d)? {
            let candidate = m.md.methods.get(n)?;
            if candidate.slot == f.slot && declaration.replace(n).is_some() {
                return None;
            }
            if candidate.slot != f.slot
                && candidate.name == f.name
                && same_parameters(m, candidate, f)
            {
                // An intervening nonvirtual member can hide the C# target.
                return None;
            }
        }
        if let Some(n) = declaration {
            let g = &m.md.methods[n];
            if g.declaring_type as usize != owner
                || !declares_slot(m, d, n, g)
                || g.flags & (0x10 | VIRTUAL) != VIRTUAL
                || !matches!(g.flags & 7, 2..=6)
                || g.flags & FINAL != 0 && g.flags & (NEW_SLOT | ABSTRACT) != 0
                || d.flags & SEALED != 0 && g.flags & NEW_SLOT != 0
            {
                return None;
            }
            if id != n {
                if f.declaring_type as usize == owner || !can_override(m, id, n) {
                    return None;
                }
                nearest.get_or_insert(n);
                id = n;
            }
            if g.flags & NEW_SLOT != 0 {
                return Some((
                    match leaf.flags & (FINAL | NEW_SLOT | ABSTRACT) {
                        NEW_SLOT => "virtual ",
                        ABSTRACT => "abstract override ",
                        FINAL => "sealed override ",
                        0 => "override ",
                        flags if flags == ABSTRACT | NEW_SLOT => "abstract ",
                        _ => return None,
                    },
                    nearest,
                ));
            }
            inherited = None;
        } else {
            if f.declaring_type as usize == owner {
                return None;
            }
            inherited = Some(word);
        }
        owner = parent(m, owner)?;
    }
    None
}

impl Model<'_> {
    pub(crate) fn dispatch_modifier(&self, id: usize) -> Option<&'static str> {
        let f = &self.md.methods[id];
        if f.flags & (0x10 | VIRTUAL) != VIRTUAL
            || f.slot == u16::MAX
            || f.flags & (NEW_SLOT | FINAL) == NEW_SLOT | FINAL
            || matches!(f.name.as_ref(), ".ctor" | ".cctor" | "Finalize")
        {
            return None;
        }
        let d = self.typedef(f.declaring_type);
        if d.flags & INTERFACE != 0 {
            // An ordinary C# interface method is implicitly abstract. A
            // default implementation or static member needs separate proof.
            return (d.flags & (ABSTRACT_CLASS | SEALED) == ABSTRACT_CLASS
                && d.bitfield & 1 == 0
                && f.flags & (7 | ABSTRACT | NEW_SLOT) == 6 | ABSTRACT | NEW_SLOT
                && self.addresses.get(id) == Some(&None)
                && methods(d)?
                    .filter(|&i| self.md.methods.get(i).is_some_and(|g| g.slot == f.slot))
                    .eq([id]))
            .then_some("");
        }
        class_dispatch(self, id).map(|(modifier, _)| modifier)
    }

    // A direct call in an override must select the nearest declaration.
    // An indirect dispatch, a shared address, or a call past an intervening
    // override cannot be expressed as this base call. Dynamic arguments
    // are illegal in base calls (CS1971), so require zero parameters here.
    pub(crate) fn direct_base(&self, caller: usize, target: usize, addr: u64) -> bool {
        let f = &self.md.methods[caller];
        let g = &self.md.methods[target];
        caller != target
            && f.flags & (0x10 | VIRTUAL | NEW_SLOT | ABSTRACT) == VIRTUAL
            && g.flags & (0x10 | VIRTUAL | ABSTRACT) == VIRTUAL
            && f.slot != u16::MAX
            && f.slot == g.slot
            && f.parameters.is_empty()
            && g.parameters.is_empty()
            && f.name == g.name
            && f.name != "Finalize"
            && self.addresses.get(target) == Some(&Some(addr))
            && self.unique(addr) == Some(target)
            && class_dispatch(self, caller).is_some_and(|(_, nearest)| nearest == Some(target))
    }

    pub(crate) fn is_abstract_declaration(&self, id: usize) -> bool {
        self.md.methods[id].flags & ABSTRACT != 0 && self.dispatch_modifier(id).is_some()
    }
}
