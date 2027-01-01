//! Resolve inline values in closed object layouts by byte range, before
//! selecting a scalar component. A derived member can hide a base field.
use super::memory::{Address, Place};
use crate::{
    infer::Field,
    layout::fields,
    model::{Model, ident},
};

pub(crate) fn inherited_record(
    m: &Model<'_>,
    ty: i32,
    range: Place,
    store: bool,
) -> Option<(i32, Field)> {
    let (owner, f) = inherited_member(m, ty, range, store)?;
    (m.info(f.ty as u32)?.kind == 0x11).then_some((owner, f))
}

/// Both selection arms must resolve through visible declarations. A
/// receiver at an inherited offset can only select an exact scalar.
pub(crate) fn inherited_reference(m: &Model<'_>, ty: i32, range: Place) -> Option<(i32, Field)> {
    let (owner, f) = inherited_member(m, ty, range, false)?;
    (range.address.offset == f.offset
        && f.width == 8
        && range.end.checked_sub(f.offset)? == 8
        && crate::infer::reference(m, m.info(f.ty as u32)?))
    .then_some((owner, f))
}

fn inherited_member(m: &Model<'_>, mut ty: i32, range: Place, store: bool) -> Option<(i32, Field)> {
    if range.address.root != 0 || range.address.index.is_some() || range.address.offset < 16 {
        return None;
    }
    let bytes = range.end.checked_sub(range.address.offset)?;
    let first = ty;
    for depth in 0..16 {
        let t = m.info(ty as u32)?;
        let d = m.md.types.get(t.definition? as usize)?;
        if t.by_ref
            || t.kind != 0x12
            || d.flags & 0x30 != 0
            || d.generic_container != -1
            || d.bitfield & 1 != 0
            || d.field_count > 1024
        {
            return None;
        }
        let fs = fields(m, ty)?;
        if fs.iter().any(|f| !f.is_static && f.offset < range.end) {
            if depth == 0 {
                return None;
            }
            let field = crate::infer::container(fs, range.address.offset, bytes)?;
            let inner = m.info(field.ty as u32)?;
            let decl = m.md.fields.get(field.number)?;
            let name = &decl.name;
            if inner.by_ref
                || inner.attributes & 0x57 != 6
                || store && inner.attributes & 0x20 != 0
                || decl.type_index != field.ty
                || name.is_empty()
                || ident(name) != *name
            {
                return None;
            }
            let extent = Address::plain(0).plus(field.offset)?.lane(field.width, 0)?;
            if crate::infer::container(fs, field.offset, field.width)?.number != field.number {
                return None;
            }
            // Verify all preceding declarations against the *whole*
            // record. Hidden names must never rebind to a derived field.
            let mut current = first;
            for n in 0..=depth {
                let owner =
                    m.md.types
                        .get(m.info(current as u32)?.definition? as usize)?;
                if n != depth
                    && fields(m, current)?
                        .iter()
                        .any(|f| !f.is_static && f.offset < extent.end)
                {
                    return None;
                }
                let start = owner.field_start as usize;
                if m.md
                    .fields
                    .get(start..start.checked_add(owner.field_count as usize)?)?
                    .iter()
                    .enumerate()
                    .any(|(i, f)| start + i != field.number && ident(&f.name) == *name)
                {
                    return None;
                }
                if owner.property_count > 1024
                    || owner.event_count > 1024
                    || owner.method_count > 2048
                {
                    return None;
                }
                if owner.property_count > 0
                    && m.md
                        .properties
                        .get(
                            owner.property_start as usize
                                ..owner.property_start.checked_add(owner.property_count)? as usize,
                        )?
                        .iter()
                        .any(|p| p.name == *name)
                    || owner.event_count > 0
                        && m.md
                            .events
                            .get(
                                owner.event_start as usize
                                    ..owner.event_start.checked_add(owner.event_count)? as usize,
                            )?
                            .iter()
                            .any(|p| p.name == *name)
                    || owner.method_count > 0
                        && m.md
                            .methods
                            .get(
                                owner.method_start as usize
                                    ..owner.method_start.checked_add(owner.method_count)? as usize,
                            )?
                            .iter()
                            .any(|p| p.name == *name)
                {
                    return None;
                }
                current = owner.parent_type;
            }
            return Some((ty, field));
        }
        ty = d.parent_type;
    }
    None
}

// The register carries a byte sequence, not a tuple of arbitrary values.
// Both sides must partition the same width into equal nominal types, in
// order. No extension, lane permutation, reference or padding conversion.
fn copy_shape<T: Eq>(
    src: &[Field],
    dst: &[Field],
    width: i64,
    identity: impl Fn(&Field) -> Option<T>,
) -> Option<()> {
    if src.len() != dst.len() || src.is_empty() {
        return None;
    }
    let a = Address::plain(0).plus(src.first()?.offset)?;
    let b = Address::plain(0).plus(dst.first()?.offset)?;
    let mut cursor = 0;
    for (f, g) in src.iter().zip(dst) {
        if f.is_static || g.is_static || f.width != g.width || identity(f)? != identity(g)? {
            return None;
        }
        for (base, item) in [(a, f), (b, g)] {
            let span = base.plus(cursor)?.lane(item.width, 0)?;
            if span.address.offset != item.offset || span.end > base.lane(width, 0)?.end {
                return None;
            }
        }
        cursor = cursor.checked_add(f.width)?;
    }
    (cursor == width).then_some(())
}

pub(crate) fn record_copy(
    m: &Model<'_>,
    src: &crate::infer::Span,
    dst: &crate::infer::Span,
) -> Option<()> {
    if src.root != 0 || dst.root != 0 || src.delta != 0 || dst.delta != 0 || src.fields.len() > 2 {
        return None;
    }
    copy_shape(&src.fields, &dst.fields, 16, |f| {
        let t = m.info(f.ty as u32)?;
        let d = m.md.types.get(t.definition? as usize)?;
        if t.kind != 0x11
            || t.by_ref
            || d.flags & 0x18 != 8
            || d.bitfield & 3 != 1
            || d.generic_container != -1
        {
            return None;
        }
        let (bits, lanes) = m.hfa(f.ty)?;
        (i64::from(bits) * i64::from(lanes) == 8 * f.width
            && crate::layout::complete_value(m, t, f.width))
        .then_some(t.definition?)
    })
}

/// Find an uninterrupted chain of stores that clears one managed value.
/// The compiler may write the last vector again at an unaligned offset.
/// Overlap is safe only when every byte on *both* sides is known zero.
pub(crate) fn zero_fill(
    ops: &[crate::graph::Step],
    base: crate::graph::Id,
    width: i64,
    zero: impl Fn(&crate::graph::Step, usize) -> bool,
) -> Option<usize> {
    use crate::graph::{MEM, reg};
    if !(1..=128).contains(&width) {
        return None;
    }
    let mut version = ops.first()?.read(MEM)?;
    let mut covered = 0u128;
    for (i, step) in ops.iter().take(8).enumerate() {
        let ins = &step.ins;
        let mem = ins.memory.as_ref()?;
        if !matches!(ins.mnemonic.as_str(), "str" | "stur" | "stp")
            || mem.index.is_some()
            || mem.post_index
            || mem.writeback
            || step.read(reg(&mem.base)?)? != base
            || step.read(MEM)? != version
        {
            return None;
        }
        let address = Address::plain(base).plus(mem.offset)?;
        let (bytes, lanes) = crate::stack::layout(ins)?;
        for lane in 0..lanes {
            let place = address.lane(bytes, lane)?;
            if place.address.offset < 0
                || place.end > width
                || !(1..=16).contains(&bytes)
                || !zero(step, lane)
            {
                return None;
            }
            covered |= ((1u128 << bytes) - 1) << place.address.offset;
        }
        version = step.written(MEM)?;
        if i64::from(covered.count_ones()) == width {
            return Some(i + 1);
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{input::Inputs, metadata::FieldDef};

    #[test]
    fn inherited_path_requires_unambiguous_storage_and_visible_name() {
        let check = |child_offset: i64,
                     child_name: &str,
                     flags: u64,
                     mode: u32,
                     offset: i64,
                     store: bool| {
            let mut elf = crate::native::tests::example();
            elf[0x480..0x48b].copy_from_slice(b"Example.dll");
            for (at, val) in [
                (0x550, 3),
                (0x558, 0x700),
                (0x560, 3),
                (0x568, 0x718),
                (0x680, 0u64),
                (0x688, 0x120006),
                (0x690, 1),
                (0x698, 0x120006),
                (0x6a0, 2),
                (0x6a8, 0x110000 | flags),
                (0x6b0, 0),
                (0x6b8, 0xc0006),
            ] {
                elf[at..at + 8].copy_from_slice(&val.to_le_bytes());
            }
            let input = Inputs {
                elf,
                metadata: crate::metadata::tests::fixture(31, 4),
            };
            let mut m = Model::load(&input).unwrap();
            let proto = m.md.types[0].clone();
            m.md.types = vec![];
            m.md.fields = vec![];
            m.fields = vec![];
            for i in 0..3 {
                let mut d = proto.clone();
                d.name = ["Derived", "Parent", "Value"][i].into();
                d.byval_type = i as i32;
                d.parent_type = if i == 0 { 1 } else { -1 };
                d.flags = if i == 2 {
                    9
                } else if i == 0 {
                    mode
                } else {
                    1
                };
                d.generic_container = -1;
                d.bitfield = u32::from(i == 2);
                d.method_count = 0;
                d.property_count = 0;
                d.event_count = 0;
                d.field_start = i as u32;
                d.field_count = 1;
                m.md.types.push(d);
                let ty = if i == 1 { 2 } else { 3 };
                m.md.fields.push(FieldDef {
                    name: [child_name, "v", "x"][i].into(),
                    type_index: ty,
                    token: 0,
                });
                m.fields.push(std::sync::OnceLock::from(vec![Field {
                    number: i,
                    ty,
                    offset: if i == 0 { child_offset } else { 16 },
                    width: if i == 1 { 12 } else { 4 },
                    is_static: false,
                }]));
            }
            inherited_record(&m, 0, Address::plain(0).plus(offset)?.lane(4, 0)?, store)
                .map(|(ty, f)| (ty, f.number))
        };
        assert_eq!(check(28, "other", 6, 1, 20, false), Some((1, 1)));
        for args in [
            (24, "other", 6, 1, 20, false),
            (28, "v", 6, 1, 20, false),
            (28, "other", 1, 1, 20, false),
            (28, "other", 6, 17, 20, false),
            (28, "other", 6, 1, 26, false),
            (28, "other", 0x26, 1, 20, true),
        ] {
            assert_eq!(check(args.0, args.1, args.2, args.3, args.4, args.5), None);
        }
    }
}

#[cfg(test)]
mod copy_tests {
    use super::*;
    #[test]
    fn packed_copy_rejects_gaps_overlaps_and_reordered_definitions() {
        let a = Field {
            is_static: false,
            number: 0,
            ty: 1,
            offset: 16,
            width: 8,
        };
        let b = Field {
            number: 1,
            ty: 2,
            offset: 24,
            ..a
        };
        let x = Field { offset: 96, ..a };
        let y = Field { offset: 104, ..b };
        let check = |v: Field| copy_shape(&[a, b], &[x, v], 16, |f| Some(f.ty)).is_some();
        assert!(check(y));
        assert!(!check(Field { ty: 1, ..y }));
        assert!(!check(Field { offset: 108, ..y }));
        assert!(!check(Field { offset: 100, ..y }));
        assert!(!check(Field {
            offset: i64::MAX,
            ..y
        }));
        assert!(!check(Field { width: 4, ..y }));
    }
}

#[cfg(test)]
mod clear_tests {
    use super::*;
    use crate::graph::Graph;

    #[test]
    fn zero_fill_accepts_overlapping_zero_lanes_but_rejects_changes_or_gaps() {
        let check = |tail, pair, bytes, zero| {
            let code = [0x6f00e400u32, tail, pair, 0xd65f03c0]
                .into_iter()
                .flat_map(u32::to_le_bytes)
                .collect::<Vec<_>>();
            let g = Graph::build(0x4000, &code, |_| 0, 5).unwrap();
            zero_fill(&g.steps[1..], 19, bytes, |_, n| zero || n == 0)
        };
        // stur q0,[x19,#28]; stp q0,q0,[x19]
        assert_eq!(check(0x3c81c260, 0xad000260, 44, true), Some(2));
        assert_eq!(check(0x3c81c260, 0xad000260, 43, true), None);
        assert_eq!(check(0x3c81c260, 0xad000260, 45, true), None);
        assert_eq!(check(0x3c81c260, 0xad000260, 44, false), None);
        assert_eq!(check(0x3c81c260, 0xad000280, 44, true), None);
        assert_eq!(check(0x3c81c260, 0xad800260, 44, true), None);
        assert_eq!(check(0x3c81c260, 0xad400260, 44, true), None);
    }
}
