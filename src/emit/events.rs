//! Event accessors are methods in metadata, but only += and -= are
//! callable in C#. Never infer an event from the spelling of a method.
use super::*;
use crate::metadata::{EventDef, MethodDef};

struct Event<'a> {
    row: &'a EventDef,
    add: bool,
}

fn accepts(m: &Model<'_>, f: &MethodDef<'_>, owner: u32, e: &EventDef, add: bool) -> bool {
    let [parameter] = f.parameters.as_slice() else {
        return false;
    };
    let prefix = if add { "add_" } else { "remove_" };
    f.declaring_type == owner
        && f.flags & 0xc57 == 0x816 // public, static, specialname, nonvirtual
        && f.generic_container == -1
        && f.name.strip_prefix(prefix) == Some(e.name.as_str())
        && m.info(f.return_type as u32).is_some_and(|r| r.kind == 1 && !r.by_ref)
        && parameter.type_index == e.type_index
}

fn resolve<'m>(m: &'m Model<'_>, id: usize) -> Option<Event<'m>> {
    let f = m.md.methods.get(id)?;
    if !f.name.starts_with("add_") && !f.name.starts_with("remove_") {
        return None;
    }
    let d = m.md.types.get(f.declaring_type as usize)?;
    if d.flags & 0x27 != 1
        || d.generic_container >= 0
        || d.declaring_type >= 0
        || !(1..=1024).contains(&d.event_count)
    {
        return None;
    }
    let start = d.event_start as usize;
    let rows = m.md.events.get(start..start + d.event_count as usize)?;
    let slot = i32::try_from(id.checked_sub(d.method_start as usize)?).ok()?;
    let mut candidates = rows.iter().filter(|r| r.add == slot || r.remove == slot);
    let row = candidates.next()?;
    if candidates.next().is_some()
        || row.token >> 24 != 0x14
        || row.token & 0xffffff == 0
        || row.name.is_empty()
        || ident(&row.name) != row.name
        || rows.iter().filter(|r| r.name == row.name).count() != 1
        || row.add == row.remove
        || row.raise != -1
    {
        return None;
    }
    for (index, add) in [(row.add, true), (row.remove, false)] {
        if index < 0 || index as u32 >= d.method_count {
            return None;
        }
        let target = m.md.methods.get(d.method_start as usize + index as usize)?;
        if !accepts(m, target, f.declaring_type, row, add) {
            return None;
        }
    }
    crate::infer::delegate_declaration(m, row.type_index)?;
    Some(Event {
        row,
        add: row.add == slot,
    })
}

impl Writer<'_> {
    pub(super) fn event_call(&self, s: &Step, id: usize, args: &[String]) -> Option<String> {
        if !matches!(s.ins.flow,Flow::Call(pc)|Flow::Jump(pc) if self.model.unique(pc)==Some(id))
            || self.analysis.specialized.contains_key(&s.ins.pc)
        {
            return None;
        }
        let [value] = args else { return None };
        let Event { row, add } = resolve(self.model, id)?;
        let owner = self.model.typedef(self.model.md.methods[id].declaring_type);
        let name = exact::public_type(owner)?;
        let delegate = self.model.closed_type(row.type_index)?;
        let id = self.analysis.root(s.read(0)?);
        // Do not introduce a dynamic read/modify/write of the event. Use
        // its declared handler type when the caller only knows object.
        let rhs = if self.constants.bits(id) == Some(0) {
            "null".into()
        } else if self.constructed.contains(&id)
            && self.analysis.ty(id) == Some(row.type_index)
            && self.values.get(id as usize) == Some(value)
        {
            value.clone()
        } else {
            format!("({delegate})(object)({value})")
        };
        let op = if add { "+=" } else { "-=" };
        Some(format!("{name}.{} {op} {rhs}", row.name))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::emit::constructors::tests::{delegate_image, delegate_model};

    #[test]
    fn accessors_require_a_unique_paired_event_and_real_delegate() {
        let data = delegate_image();
        let mut m = delegate_model(&data);
        let mut owner = m.md.types[0].clone();
        owner.method_start = m.md.methods.len() as u32;
        owner.method_count = 2;
        owner.event_start = 0;
        owner.event_count = 1;
        m.md.events = vec![EventDef {
            name: "Completed".into(),
            type_index: 12,
            add: 0,
            remove: 1,
            raise: -1,
            token: 0x14000001,
        }];
        let start = m.md.methods.len();
        let class = m.md.types.len() as u32;
        m.md.types.push(owner);
        for name in ["add_Completed", "remove_Completed"] {
            let mut f = m.md.methods[1].clone();
            f.flags = 0x816;
            f.declaring_type = class;
            f.name = name.into();
            f.parameters.truncate(1);
            f.parameters[0].type_index = 12;
            m.md.methods.push(f);
        }
        assert!(resolve(&m, start).unwrap().add);
        assert!(!resolve(&m, start + 1).unwrap().add);
        let original = m.md.methods[start + 1].clone();
        for flags in [0x16, 0x806, 0x856, 0x811] {
            m.md.methods[start + 1].flags = flags;
            assert!(resolve(&m, start).is_none());
        }
        m.md.methods[start + 1] = original.clone();
        m.md.methods[start + 1].parameters[0].type_index = 13;
        assert!(resolve(&m, start).is_none());
        m.md.methods[start + 1] = original;
        let row = m.md.events[0].clone();
        for bad in [-1, 0, 2] {
            m.md.events[0].remove = bad;
            assert!(resolve(&m, start).is_none());
        }
        m.md.events[0] = row.clone();
        m.md.events.push(row);
        m.md.types[class as usize].event_count = 2;
        assert!(resolve(&m, start).is_none());
        m.md.types[class as usize].event_count = 1;
        m.md.types[4].name = "Other".into();
        assert!(resolve(&m, start).is_none());
    }

    #[test]
    fn nested_delegate_requires_accessible_acyclic_owners() {
        let data = delegate_image();
        let mut m = delegate_model(&data);
        let d = &mut m.md.types[2];
        d.flags = 2;
        d.namespace.clear();
        d.declaring_type = 16;
        assert_eq!(
            m.closed_type(12).as_deref(),
            Some("global::Ns.Example.Action")
        );
        m.md.types[0].flags = 0;
        assert!(m.closed_type(12).is_none());
        m.md.types[2].declaring_type = 12;
        assert!(m.closed_type(12).is_none());
    }
}
