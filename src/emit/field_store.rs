//! Keep managed lvalues addressable. A dynamic read of an embedded value
//! boxes a copy, so assigning a component of that copy loses the write.
use super::{Id, MEM, Model, Step, Writer, ident};
use crate::{infer::Field, metadata::TypeDef};

use super::exact::public_type;

// The layout proof identifies the physical slot. Also check that the
// C# name denotes a unique mutable instance field on the same declaration.
pub(super) fn mutable_field(m: &Model<'_>, d: &TypeDef, number: usize) -> Option<String> {
    let members = d.field_start as usize..d.field_start.checked_add(d.field_count)? as usize;
    if !members.contains(&number) || d.field_count > 1024 {
        return None;
    }
    let f = m.md.fields.get(number)?;
    let attr = m.info(f.type_index as u32)?.attributes;
    if attr & 0x77 != 6
        || f.name.is_empty()
        || ident(&f.name) != f.name
        || m.md
            .fields
            .get(members)?
            .iter()
            .filter(|x| ident(&x.name) == f.name)
            .count()
            != 1
    {
        return None;
    }
    Some(f.name.to_string())
}

// Never replace a nonliteral by its possible constant result. That may
// remove a read, a checked operation, or use bits from another register.
fn agrees(text: &str, bits: u128, width: i64) -> bool {
    if !matches!(width, 1 | 2 | 4 | 8) {
        return false;
    }
    let parsed = if let Some(hex) = text.strip_prefix("0x") {
        u64::from_str_radix(hex, 16).ok()
    } else {
        text.parse::<i64>().ok().map(|v| v as u64)
    };
    let mask = (1u128 << (8 * width)) - 1;
    parsed.is_some_and(|v| (u128::from(v) ^ bits) & mask == 0)
}

impl Writer<'_> {
    pub(super) fn nested_store(
        &self,
        root: Id,
        outer: usize,
        leaf: Field,
    ) -> Option<(String, i32)> {
        if root <= Id::from(MEM) || self.analysis.spilled_values.contains(&root) {
            return None;
        }
        let receiver = self.values.get(root as usize)?;
        // Only name a previously materialized local. Do not repeat an
        // expression, move a null check or cast an unboxed value receiver.
        if !receiver.starts_with("__")
            || !receiver
                .bytes()
                .all(|c| c == b'_' || c.is_ascii_alphanumeric())
        {
            return None;
        }
        let m = self.model;
        let ty = m.info(self.analysis.ty(root)? as u32)?;
        let owner = m.md.types.get(ty.definition? as usize)?;
        if ty.by_ref || ty.kind != 0x12 || owner.bitfield & 1 != 0 || owner.flags & 0x30 != 0 {
            return None;
        }
        let path = public_type(owner)?;
        let field = mutable_field(m, owner, outer)?;
        let record = m.info(m.md.fields.get(outer)?.type_index as u32)?;
        let inner = m.md.types.get(record.definition? as usize)?;
        if record.by_ref
            || record.kind != 0x11
            || inner.bitfield & 3 != 1
            || inner.flags & 0x18 != 8
        {
            return None;
        }
        public_type(inner)?;
        let member = mutable_field(m, inner, leaf.number)?;
        Some((
            format!("(({path})(object){receiver}).{field}.{member}"),
            leaf.ty,
        ))
    }

    pub(super) fn enum_literal(
        &self,
        s: &Step,
        n: usize,
        ty: i32,
        width: i64,
        val: &str,
    ) -> Option<String> {
        let m = self.model;
        let operand = s.ins.operands.get(n)?;
        if !operand.starts_with(if width == 8 { 'x' } else { 'w' })
            || !agrees(val, self.constants.stored_bits(s, n)?, width)
        {
            return None;
        }
        let backing = m.info(crate::infer::enum_storage(m, ty)? as u32)?;
        if crate::layout::width(m, backing)? != width {
            return None;
        }
        let e = m.md.types.get(m.info(ty as u32)?.definition? as usize)?;
        let name = if e.declaring_type >= 0
            && m.info(e.declaring_type as u32)?.definition
                == Some(m.md.methods[self.id].declaring_type)
            && ident(&e.name) == e.name
        {
            e.name.clone()
        } else {
            public_type(e)?
        };
        if let Some(member) = named_variant(m, ty, e, backing.kind, width, super::imm(val)?) {
            return Some(format!("{name}.{member}"));
        }
        Some(format!("unchecked(({name})({val}))"))
    }
}
// Literal aliases need not be unique, and stripped members can have
// no default blob. Keep the typed conversion for either ambiguity.
pub(super) fn named_variant(
    m: &Model<'_>,
    ty: i32,
    e: &TypeDef,
    kind: u8,
    width: i64,
    word: i64,
) -> Option<String> {
    if e.field_count > 256 || !matches!(width, 1 | 2 | 4 | 8) {
        return None;
    }
    let mask = (1i128 << (width * 8)) - 1;
    let owner = m.info(ty as u32)?.definition?;
    let mut found = None;
    for id in e.field_start..e.field_start.checked_add(e.field_count)? {
        let f = m.md.fields.get(id as usize)?;
        let info = m.info(f.type_index as u32)?;
        if info.attributes & 0x50 != 0x50 {
            continue;
        }
        if info.by_ref || info.kind != 0x11 || info.definition != Some(owner) {
            return None;
        }
        let (storage, value) = m.md.integral_default(id, kind)?;
        let t = m.info(storage)?;
        if t.by_ref || t.kind != kind {
            return None;
        }
        if (value ^ i128::from(word)) & mask == 0 {
            if found.is_some() || ident(&f.name) != f.name || f.name == "value__" {
                return None;
            }
            found = Some(f.name.to_string());
        }
    }
    found
}
#[cfg(test)]
mod tests {
    use crate::{input::Inputs, metadata::FieldDef, model::Model};
    // An owner has a link to another owner and a mutable record. The
    // receiver comes from a load, so its SSA snapshot is dynamic.
    fn recover(is_enum: bool, flags: u64) -> String {
        let mut elf = crate::native::tests::example();
        elf[0x480..0x48b].copy_from_slice(b"Example.dll");
        for (at, v) in [
            (0x640, 0xffff_ffff_0000_0000u64),
            (0x550, 2),
            (0x558, 0x700),
            (0x560, 2),
            (0x568, 0x710),
            (0x700, 0x720),
            (0x708, 0x728),
            (0x710, 0x730),
            (0x718, 0x738),
            (0x720, 16 | (20 << 32)),
            (0x728, 16 | (24 << 32)),
            (0x730, if is_enum { 20 } else { 24 }),
            (0x738, 32),
            (0x680, 0),
            (0x688, 0x080006),
            (0x690, 0),
            (0x698, 0x110000 | flags),
            (0x6a0, 1),
            (0x6a8, 0x120006),
            (0x6b0, 0),
            (0x6b8, 0x010000),
        ] {
            elf[at..at + 8].copy_from_slice(&v.to_le_bytes());
        }
        let input = Inputs {
            elf,
            metadata: crate::metadata::tests::fixture(31, 4),
        };
        let mut m = Model::load(&input).unwrap();
        let mut inner = m.md.types[0].clone();
        inner.namespace = "Demo".into();
        inner.name = if is_enum { "Mode" } else { "Pair" }.into();
        inner.byval_type = 1;
        inner.flags = 0x100109;
        inner.bitfield = if is_enum { 3 } else { 1 };
        inner.field_count = if is_enum { 1 } else { 2 };
        inner.field_start = 0;
        inner.method_count = 0;
        inner.generic_container = -1;
        inner.declaring_type = -1;
        let mut owner = inner.clone();
        owner.byval_type = 2;
        owner.name = "Owner".into();
        owner.field_start = 2;
        owner.field_count = 2;
        owner.method_start = 0;
        owner.method_count = 1;
        owner.flags = 0x100001;
        owner.bitfield = 0;
        m.md.types = vec![inner, owner];
        m.fields.push(Default::default());
        m.image_of_type.push(0);
        m.md.fields = [
            (if is_enum { "value__" } else { "x" }, 0),
            ("y", 0),
            ("next", 2),
            ("data", 1),
        ]
        .into_iter()
        .map(|(name, type_index)| FieldDef {
            name: name.into(),
            type_index,
            token: 0,
        })
        .collect();
        let method = &mut m.md.methods[0];
        method.name = "Write".into();
        method.return_type = 3;
        method.declaring_type = 1;
        method.generic_container = -1;
        method.flags = 6;
        method.parameters.clear();
        let code = [
            0xf9400808u32, // ldr x8,[x0,#16]
            0x52800029,    // mov w9,#1
            0xb9001909,    // str w9,[x8,#24]
            0xd65f03c0,
        ];
        let bytes = code
            .into_iter()
            .flat_map(u32::to_le_bytes)
            .collect::<Vec<_>>();
        crate::emit::recover_body(&m, 0, 64, false, (0x4000, &bytes))
            .unwrap()
            .source
    }

    #[test]
    fn nested_store_casts_the_object_and_keeps_a_single_receiver_load() {
        let src = recover(false, 6);
        assert_eq!(src.matches("this.next").count(), 1, "{src}");
        assert!(
            src.contains("((global::Demo.Owner)(object)__") && src.contains(").data.x = 1;"),
            "{src}"
        );
        assert!(!recover(false, 1).contains("global::Demo.Owner"));
        assert!(!recover(false, 0x26).contains("global::Demo.Owner"));
    }

    #[test]
    fn enum_store_preserves_enum_identity_through_a_dynamic_receiver() {
        let src = recover(true, 6);
        assert!(
            src.contains(".data = unchecked((global::Demo.Mode)(1));"),
            "{src}"
        );
    }
    #[test]
    fn integer_literals_must_agree_at_the_exact_storage_width() {
        for (v, b, w) in [
            ("1", 1, 4),
            ("-1", u128::from(u32::MAX), 4),
            ("0x80000000", 0x80000000, 4),
            ("0xFFFFFFFFFFFFFFFF", u128::from(u64::MAX), 8),
            ("0x1234", 0x34, 1),
        ] {
            assert!(super::agrees(v, b, w), "{v}");
        }
        for (v, b, w) in [
            ("1", 2, 4),
            ("-1", 0, 4),
            ("0x100", 0, 2),
            ("0", 0, 16),
            ("getter()", 0, 1),
            ("1.0f", 1, 4),
        ] {
            assert!(!super::agrees(v, b, w), "{v}");
        }
    }
}
