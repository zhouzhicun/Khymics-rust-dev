//! A field called value__ gives us the storage type, never the ordinal
//! of a named member. Members with unverified values stay comments.
use super::{Model, Result, Write, bare, ident};
use std::collections::HashSet;

pub(super) fn write(m: &Model<'_>, tid: usize, access: &str, out: &mut impl Write) -> Result<bool> {
    let t = &m.md.types[tid];
    if t.bitfield & 3 != 3 || t.method_count != 0 || t.flags & 0x20 != 0 {
        return Ok(false);
    }
    let Some(storage) = crate::infer::enum_storage(m, t.byval_type) else {
        return Ok(false);
    };
    let Some(backing) = m.info(storage as u32) else {
        return Ok(false);
    };
    if m.info(t.byval_type as u32).and_then(|f| f.definition) != Some(tid as u32) {
        return Ok(false);
    }
    let name = bare(&t.name);
    // C# permits an enum member with the same name as its declaring enum.
    let mut seen = HashSet::from(["value__".to_owned()]);
    writeln!(out, "{access} enum {name} : {}\n{{", m.ty(storage))?;
    for id in t.field_start..t.field_start + t.field_count {
        let f = &m.md.fields[id as usize];
        let member = ident(&f.name);
        if f.name == "value__" && f.type_index == storage {
            writeln!(out, "    // value__ storage, 0x{:08X}", f.token)?;
            continue;
        }
        let value = (|| {
            let field = m.info(f.type_index as u32)?;
            if field.by_ref
                || field.kind != 0x11
                || field.definition != Some(tid as u32)
                || field.attributes & 0x50 != 0x50
            {
                return None;
            }
            let (ty, value) = m.md.integral_default(id, backing.kind)?;
            let literal = m.info(ty)?;
            (!literal.by_ref
                && literal.kind == backing.kind
                && seen.insert(member.trim_start_matches('@').to_owned()))
            .then_some(value)
        })();
        if let Some(n) = value {
            writeln!(out, "    {member} = {n}, // 0x{:08X}", f.token)?;
        } else {
            writeln!(out, "    // {member}, 0x{:08X}, member omitted", f.token)?;
        }
    }
    writeln!(out, "}}")?;
    Ok(true)
}

#[cfg(test)]
#[test]
fn enum_member_can_share_its_type_name_and_missing_values_are_not_numbered() {
    use crate::{input::Inputs, metadata::FieldDef};
    let mut elf = crate::native::tests::example();
    elf[0x480..0x48b].copy_from_slice(b"Example.dll");
    for (at, value) in [
        (0x688, 0x80110000_u64),
        (0x698, 0x00080000),
        (0x6a0, 0),
        (0x6a8, 0x80110056),
    ] {
        elf[at..at + 8].copy_from_slice(&value.to_le_bytes());
    }
    let mut metadata = crate::metadata::tests::fixture(31, 4);
    // Append a field default record and its signed, zigzag encoded value.
    let entry = |i: usize| 8 + i * 8;
    let offset = |data: &[u8], i| u32::from_le_bytes(*data[entry(i)..].first_chunk().unwrap());
    let start = offset(&metadata, 7);
    for i in 7..31 {
        let at = entry(i);
        let delta = match i {
            7 => 0,
            8 => 12,
            _ => 13,
        };
        let new = offset(&metadata, i) + delta;
        metadata[at..at + 4].copy_from_slice(&new.to_le_bytes());
    }
    metadata[entry(7) + 4] = 12;
    metadata[entry(8) + 4] = 1;
    metadata.splice(
        start as usize..start as usize,
        [1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 5],
    );
    let data = Inputs { elf, metadata };
    let mut m = Model::load(&data).unwrap();
    let d = &mut m.md.types[0];
    d.byval_type = 0;
    d.bitfield = 3;
    d.name = "Choice".into();
    d.method_count = 0;
    d.field_count = 3;
    d.generic_container = -1;
    m.md.fields = ["value__", "Choice", "Unset"]
        .into_iter()
        .enumerate()
        .map(|(i, name)| FieldDef {
            name: name.into(),
            type_index: if i == 0 { 1 } else { 2 },
            token: i as u32,
        })
        .collect();
    let mut out = vec![];
    assert!(write(&m, 0, "public", &mut out).unwrap());
    let code = String::from_utf8(out).unwrap();
    assert!(
        code.contains("public enum Choice : int") && code.contains("Choice = -3,"),
        "{code}"
    );
    assert!(code.contains("// Unset,") && !code.contains("Unset ="));
    m.md.types[0].method_count = 1;
    assert!(!write(&m, 0, "public", &mut vec![]).unwrap());
}
