//! Reconstruct declared relationships from IL2CPP types. A constructor
//! initializer alone cannot tell us the parent's generic arguments.
use super::{Model, bare, ident, namespace};
use crate::native::TypeInfo;

mod dispatch;

pub(super) fn suffix(m: &Model<'_>, child: usize) -> String {
    let d = &m.md.types[child];
    if d.bitfield & 2 != 0 {
        return String::new();
    }
    let mut names = Vec::new();
    let mut add = |index: i32, interface: bool| {
        let Some(name) = relation(m, child, index, interface) else {
            return;
        };
        if !names.contains(&name) {
            names.push(name);
        }
    };
    if d.bitfield & 1 == 0 && d.flags & 0x20 == 0 {
        add(d.parent_type, false);
    }
    if let Some(items) = m.md.interfaces.get(
        d.interface_start as usize..d.interface_start.saturating_add(d.interface_count) as usize,
    ) {
        for &index in items {
            add(index, true);
        }
    }
    if names.is_empty() {
        String::new()
    } else {
        format!(" : {}", names.join(", "))
    }
}

fn relation(m: &Model<'_>, child: usize, index: i32, interface: bool) -> Option<String> {
    let t = m.info(index.try_into().ok()?)?;
    let owner = t.definition? as usize;
    let d = m.md.types.get(owner)?;
    if owner == child
        || !matches!(t.kind, 0x12 | 0x15)
        || d.bitfield & 1 != 0
        || (d.flags & 0x20 != 0) != interface
        || (!interface
            && (d.flags & 0x100 != 0
                || (d.namespace == "System"
                    && matches!(
                        d.name.as_str(),
                        "Object"
                            | "ValueType"
                            | "Enum"
                            | "Delegate"
                            | "MulticastDelegate"
                            | "Array"
                    ))))
    {
        return None;
    }
    // Bound both recursion depth and total expansion, including shared
    // subtrees. A failed argument invalidates the whole relation.
    let mut budget = 128;
    spelling(m, child, t, 0, &mut budget)
}

pub(super) fn spelling(
    m: &Model<'_>,
    child: usize,
    t: TypeInfo,
    depth: u8,
    budget: &mut u32,
) -> Option<String> {
    if t.by_ref || depth >= 12 {
        return None;
    }
    *budget = budget.checked_sub(1)?;
    let mut inner = |p| spelling(m, child, m.native.type_at(p)?, depth + 1, budget);
    match t.kind {
        2..=14 | 0x18 | 0x19 | 0x1c => Some(m.render_type(t, 0)),
        0x13 => {
            let index = u32::try_from(t.data).ok()?;
            let p = m.md.generic_parameters.get(index as usize)?;
            let c = m.md.generic_containers.get(p.owner as usize)?;
            let slot = u32::from(p.number);
            (c.owner as usize == child
                && !c.is_method
                && slot < c.parameter_count
                && i32::try_from(p.owner).ok()? == m.md.types[child].generic_container
                && c.parameter_start.checked_add(slot)? == index)
                .then(|| ident(&p.name))
        }
        0x1d => Some(format!("{}[]", inner(t.data)?)),
        0x14 => {
            let rank = m.native.bytes_at(t.data.checked_add(8)?, 1)?[0];
            if !(2..=32).contains(&rank) {
                return None;
            }
            Some(format!(
                "{}[{}]",
                inner(m.native.pointer(t.data)?)?,
                ",".repeat(usize::from(rank - 1))
            ))
        }
        0x11 | 0x12 | 0x15 => {
            let id = t.definition?;
            let d = m.md.types.get(id as usize)?;
            // Nested types are exported as separate files. Don't silently
            // drop an enclosing name or its type arguments here.
            if d.declaring_type >= 0
                || d.name.is_empty()
                || (t.kind == 0x15) != (d.generic_container >= 0)
                || t.kind == 0x11 && d.bitfield & 1 == 0
                || t.kind == 0x12 && d.bitfield & 1 != 0
            {
                return None;
            }
            let mut name = String::from("global::");
            if !d.namespace.is_empty() {
                name.push_str(&namespace(&d.namespace));
                name.push('.');
            }
            name.push_str(&bare(&d.name));
            if t.kind == 0x15 {
                let c = m.md.generic_containers.get(d.generic_container as usize)?;
                if c.is_method || c.owner != id || c.parameter_count > 128 {
                    return None;
                }
                let args = m
                    .native
                    .class_arguments(t, c.parameter_count)?
                    .into_iter()
                    .map(inner)
                    .collect::<Option<Vec<_>>>()?;
                name.push('<');
                name.push_str(&args.join(", "));
                name.push('>');
            }
            Some(name)
        }
        _ => None,
    }
}

#[cfg(test)]
mod tests;
