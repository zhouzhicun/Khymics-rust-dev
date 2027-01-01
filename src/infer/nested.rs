//! A load or store to one complete leaf of an inline value field.
//! Never treat the bits of a value in a register as a pointer to its copy.
use super::*;

pub(crate) fn container(fields: &[Field], start: i64, bytes: i64) -> Option<Field> {
    enclosing(fields, start, bytes, false)
}
pub(super) fn enclosing(fields: &[Field], start: i64, bytes: i64, statics: bool) -> Option<Field> {
    let end = start.checked_add(bytes)?;
    let mut owner = None;
    for &f in fields {
        if f.is_static != statics || f.offset >= end {
            continue;
        }
        if f.width <= 0 {
            return None;
        }
        let limit = f.offset.checked_add(f.width)?;
        if limit > start {
            if owner.is_some() || f.offset > start || limit < end {
                return None;
            }
            owner = Some(f);
        }
    }
    owner
}

pub(super) fn member(
    m: &Model<'_>,
    root: Id,
    ty: i32,
    start: i64,
    bytes: i64,
    load: bool,
    addressable: bool,
) -> Option<Access> {
    let object = m.info(ty as u32)?;
    let class = m.md.types.get(object.definition? as usize)?;
    let unboxed = class.bitfield & 1 != 0;
    let auto = class.flags & 0x18 == 0;
    let start = if unboxed {
        // Native offsets are relative to the unboxed payload, registration
        // offsets include the header. Never adjust twice at either level.
        if !addressable
            || start < 0
            || class.bitfield & 3 != 1
            || (class.flags & 0x18 != 8 && !(auto && load))
            || object.by_ref
            || !matches!(object.kind, 0x11 | 0x15)
        {
            return None;
        }
        start.checked_add(16)?
    } else if matches!(object.kind, 0x12 | 0x15) && reference(m, object) && class.flags & 0x30 == 0
    {
        start
    } else {
        return None;
    };
    if start < 16 || !matches!(bytes, 1 | 2 | 4 | 8) {
        return None;
    }
    let (parent, inherited) = match container(fields(m, ty)?, start, bytes) {
        Some(parent) => (parent, false),
        None if !unboxed && root == 0 => {
            let place = crate::semantic::memory::Address::plain(root)
                .plus(start)?
                .lane(bytes, 0)?;
            let (_, f) = crate::semantic::aggregate::inherited_record(m, ty, place, !load)?;
            (f, true)
        }
        _ => return None,
    };
    if bytes >= parent.width || !crate::layout::closed_element(m, object) {
        return None;
    }
    let inner = m.info(parent.ty as u32)?;
    if !matches!(inner.kind, 0x11 | 0x15) || inner.by_ref {
        return None;
    }
    if unboxed {
        if !crate::layout::complete_value(m, inner, parent.width) {
            return None;
        }
        if auto {
            crate::layout::registered_auto(m, object)?;
        } else if !crate::layout::complete_value(m, object, width(m, object)?) {
            return None;
        }
    }
    let record = m.md.types.get(inner.definition? as usize)?;
    if record.bitfield & 3 != 1 || !crate::layout::closed_element(m, inner) {
        return None;
    }
    // An auto-layout value requires a closed constructor witness. Its
    // offsets are local to this instantiation, never an array stride.
    let scalar = match record.flags & 0x18 {
        8 => false,
        0 if !unboxed
            && start % bytes == 0
            && crate::layout::scalar_record(m, parent.ty, parent.width).is_some() =>
        {
            true
        }
        0 if !unboxed && load && bytes == 8 => {
            crate::layout::reference_record(m, parent.ty, parent.width)?;
            false
        }
        _ => return None,
    };
    let offset = start.checked_sub(parent.offset)?.checked_add(16)?;
    let leaf = container(fields(m, parent.ty)?, offset, bytes)?;
    let value = m.info(leaf.ty as u32)?;
    if inherited
        && (value.attributes & 0x57 != 6
            || !matches!(value.kind, 12 | 13)
            || m.writable_hfa_members(parent.ty, true).is_none())
    {
        return None;
    }
    if scalar {
        let outer = m.md.fields.get(parent.number)?;
        if (root != 0 && m.info(outer.type_index as u32)?.attributes & 7 != 6)
            || crate::model::ident(&outer.name) != outer.name
            || outer.name.is_empty()
            || (!load && (root != 0 || value.kind != 8))
        {
            return None;
        }
    }
    if leaf.offset != offset
        || leaf.width != bytes
        || value.by_ref
        || !(matches!(value.kind, 2..=13)
            || load
                && bytes == 4
                && value.kind == 0x11
                && super::enum_storage(m, leaf.ty)
                    .and_then(|ty| m.info(ty as u32))
                    .is_some_and(|ty| matches!(ty.kind, 8 | 9))
            || reference(m, value) && crate::layout::closed_element(m, value))
    {
        return None;
    }
    if unboxed {
        for (owner, field) in [(class, parent), (record, leaf)] {
            let declared = m.md.fields.get(field.number)?;
            let ty = m.info(declared.type_index as u32)?;
            if ty.attributes & 0x57 != 6 || owner.field_count > 1024 {
                return None;
            }
            let members = m.md.fields.get(
                owner.field_start as usize
                    ..owner.field_start.checked_add(owner.field_count)? as usize,
            )?;
            let name = crate::model::ident(&declared.name);
            if members
                .iter()
                .filter(|f| crate::model::ident(&f.name) == name)
                .count()
                != 1
            {
                return None;
            }
        }
    }
    // A readonly outer struct may be copied by C# on mutation. Never
    // synthesize a write through a path that cannot denote mutable storage.
    if !load {
        for index in [parent.number, leaf.number] {
            let declared = m.md.fields.get(index)?.type_index;
            if m.info(declared as u32)?.attributes & 0x20 != 0 {
                return None;
            }
        }
    }
    Some(Access::Nested(root, parent.number, leaf))
}

#[test]
fn one_container_rejects_overlaps_gaps_and_unknown_storage() {
    let field = |offset, width| Field {
        offset,
        width,
        number: 0,
        ty: 0,
        is_static: false,
    };
    let a = field(16, 12);
    assert!(container(&[a], 20, 4).is_some());
    for b in [field(20, 4), field(16, 8), field(16, 0)] {
        assert!(container(&[a, b], 20, 4).is_none());
    }
    assert!(container(&[a, field(28, 4)], 24, 8).is_none());
    assert!(container(&[a], 28, 4).is_none());
    assert!(container(&[a], i64::MAX, 4).is_none());
}

pub(super) struct ClassOrigin {
    ty: i32,
    initialized: bool,
}

impl Analysis {
    // A class initialization guard may reload the same type on one edge.
    // Every incoming value must have an exact metadata origin. The normal
    // class tag also accepts runtime objects of a derived type.
    pub(super) fn track_static_joins(&mut self, g: &Graph, m: &Model<'_>, facts: &Facts) {
        if facts.classes.is_empty() {
            return;
        }
        for (block, b) in g.blocks.iter().enumerate() {
            for p in &b.phis {
                let Some(ty) = self.class(p.id) else {
                    continue;
                };
                if !p.args.is_empty()
                    && p.args.iter().all(|&(pred, v)| {
                        let id = self.root(v);
                        pred.is_some()
                            && facts
                                .classes
                                .get(&id)
                                .or_else(|| self.static_joins.get(&id).map(|c| &c.ty))
                                == Some(&ty)
                    })
                {
                    let initialized = crate::guard::class::completed_at_join(
                        g,
                        block,
                        p,
                        facts,
                        ty,
                        m.class_init_offset,
                        |pc| {
                            m.helpers.get(&pc).is_some_and(|h| {
                                *h == crate::helpers::Helper::new(
                                    "il2cpp_runtime_class_init",
                                    1,
                                    false,
                                )
                            }) && m.unique(pc).is_none()
                        },
                    );
                    self.static_joins
                        .insert(p.id, ClassOrigin { ty, initialized });
                }
            }
        }
    }

    /// Recover one scalar of a static value field. A class pointer loaded
    /// from an arbitrary object is not necessarily its declared class.
    pub(crate) fn static_leaf(
        &self,
        m: &Model<'_>,
        s: &Step,
        n: usize,
        bytes: i64,
        caller: u32,
        facts: &Facts,
    ) -> Option<(u32, usize, Field)> {
        if !matches!(s.ins.op, Op::Load | Op::Store)
            || !matches!(bytes, 4 | 8)
            || !s.ins.operands.get(n)?.starts_with(['s', 'd'])
        {
            return None;
        }
        let a = self.memory(s, n, bytes)?;
        let Tag::Statics(ty) = self.tags[a.root as usize] else {
            return None;
        };
        let slot = self.loads.get(&a.root)?;
        let join = self.static_joins.get(&slot.root);
        if a.index.is_some()
            || a.offset < 0
            || slot.index.is_some()
            || slot.offset != statics_offset(m.md.version)?
            || facts
                .classes
                .get(&slot.root)
                .or_else(|| join.map(|c| &c.ty))
                != Some(&ty)
        {
            return None;
        }
        let info = m.info(ty as u32)?;
        let owner = info.definition?;
        let d = m.md.types.get(owner as usize)?;
        if !matches!(info.kind, 0x11 | 0x12)
            || info.by_ref
            || d.generic_container >= 0
            || d.flags & 0x30 != 0
            || d.flags & 0x100000 == 0 && !join.is_some_and(|c| c.initialized)
            || d.declaring_type >= 0 && m.closed_type(d.byval_type).is_none()
            || d.declaring_type < 0 && owner != caller && d.flags & 7 != 1
        {
            return None;
        }
        let parent = enclosing(fields(m, ty)?, a.offset, bytes, true)?;
        let field = m.md.fields.get(parent.number)?;
        let attr = m.info(field.type_index as u32)?.attributes;
        let t = m.info(parent.ty as u32)?;
        if attr & 0x50 != 0x10
            || (attr & 7 != 6 && owner != caller)
            || parent.width <= bytes
            || t.kind != 0x11
            || t.by_ref
        {
            return None;
        }
        let record = m.md.types.get(t.definition? as usize)?;
        if record.flags & 0x3f != 9
            || record.bitfield & 3 != 1
            || record.generic_container >= 0
            || record.declaring_type >= 0
        {
            return None;
        }
        let local = a.offset.checked_sub(parent.offset)?.checked_add(16)?;
        let leaf = container(fields(m, parent.ty)?, local, bytes)?;
        let scalar = m.info(leaf.ty as u32)?;
        if leaf.offset != local
            || leaf.width != bytes
            || scalar.attributes & 7 != 6
            || scalar.by_ref
            || s.ins.op == Op::Store && (attr | scalar.attributes) & 0x20 != 0
            || !matches!((scalar.kind, bytes), (12, 4) | (13, 8))
        {
            return None;
        }
        Some((owner, parent.number, leaf))
    }
}
