//! Only retain the bytes needed to read integral field constants. The
//! shared default heap may also contain long strings and array data.
use super::{Cursor, Table, measured_index};
use anyhow::Result;

#[derive(Debug)]
struct Entry {
    field: u32,
    ty: u32,
    size: u8,
    bytes: [u8; 8],
}

#[derive(Default, Debug)]
pub(super) struct Defaults(Vec<Entry>);

impl Defaults {
    pub(super) fn read(table: Table<'_>, data: &[u8], type_width: usize) -> Result<Self> {
        // Through v39 field and data indices are always 32 bits. The
        // runtime type index may be narrowed in directories with counts.
        let width = measured_index(table, 8, type_width)?;
        let count = table.len(8 + width)?;
        let mut entries = Vec::with_capacity(count);
        let mut reader = Cursor(table.bytes);
        for _ in 0..count {
            let field = reader.u32()?;
            let ty = reader.index(width)? as u32;
            let start = reader.u32()? as usize;
            let span = data.get(start..).unwrap_or_default();
            let size = span.len().min(8);
            let mut bytes = [0; 8];
            bytes[..size].copy_from_slice(&span[..size]);
            entries.push(Entry {
                field,
                ty,
                size: size as u8,
                bytes,
            });
        }
        // Multiple rows for the same field are legal. Keep the first one
        // in file order even when it has a missing value.
        entries.sort_by_key(|e| e.field);
        entries.dedup_by_key(|e| e.field);
        Ok(Self(entries))
    }
    fn lookup(&self, id: u32) -> Option<(u32, &[u8])> {
        let e = &self.0[self.0.binary_search_by_key(&id, |e| e.field).ok()?];
        (e.size != 0).then_some((e.ty, &e.bytes[..usize::from(e.size)]))
    }
}

fn compressed(data: &[u8]) -> Option<u32> {
    let (&head, rest) = data.split_first()?;
    Some(match head {
        0..=0x7f => head.into(),
        0x80..=0xbf => u16::from_be_bytes([head & 63, *rest.first()?]).into(),
        0xc0..=0xdf => {
            u32::from_be_bytes([head & 31, *rest.first()?, *rest.get(1)?, *rest.get(2)?])
        }
        0xf0 => u32::from_le_bytes(*rest.first_chunk()?),
        0xfe => u32::MAX - 1,
        0xff => u32::MAX,
        _ => return None,
    })
}

fn integral(data: &[u8], kind: u8, packed: bool) -> Option<i128> {
    Some(match kind {
        4 => i128::from(*data.first()? as i8),
        5 => i128::from(*data.first()?),
        6 => i16::from_le_bytes(*data.first_chunk()?).into(),
        7 => u16::from_le_bytes(*data.first_chunk()?).into(),
        8 if packed => {
            let raw = compressed(data)?;
            i128::from(((raw >> 1) as i32) ^ -((raw & 1) as i32))
        }
        9 if packed => compressed(data)?.into(),
        8 => i32::from_le_bytes(*data.first_chunk()?).into(),
        9 => u32::from_le_bytes(*data.first_chunk()?).into(),
        10 => i64::from_le_bytes(*data.first_chunk()?).into(),
        11 => u64::from_le_bytes(*data.first_chunk()?).into(),
        _ => return None,
    })
}

impl super::Metadata {
    pub(crate) fn integral_default(&self, field: u32, kind: u8) -> Option<(u32, i128)> {
        let (ty, data) = self.defaults.lookup(field)?;
        Some((ty, integral(data, kind, self.version >= 29)?))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn compressed_integers_keep_width_sign_and_special_encodings() {
        for (bytes, expected) in [
            (&[0x7f][..], 127),
            (&[0x81, 0x23], 0x123),
            (&[0xdf, 0xff, 0xff, 0xff], 0x1fff_ffff),
            (&[0xf0, 0x78, 0x56, 0x34, 0x92], 0x9234_5678),
            (&[0xfe], u32::MAX - 1),
            (&[0xff], u32::MAX),
        ] {
            assert_eq!(compressed(bytes), Some(expected));
            for n in 0..bytes.len() {
                assert_eq!(compressed(&bytes[..n]), None);
            }
        }
        for h in [0xe0, 0xef, 0xf1, 0xfd] {
            assert_eq!(compressed(&[h; 8]), None);
        }
        assert_eq!(integral(&[0xff], 8, true), Some(i32::MIN.into()));
        assert_eq!(integral(&[0xfe], 8, true), Some(i32::MAX.into()));
        assert_eq!(integral(&[3], 8, true), Some(-2));
        assert_eq!(integral(&[0xff], 9, true), Some(u32::MAX.into()));
        for (kind, width) in [(4, 1), (6, 2), (8, 4), (10, 8)] {
            let data = &[0xff; 8][..width];
            assert_eq!(integral(data, kind, false), Some(-1));
            assert_eq!(
                integral(data, kind + 1, false),
                Some((1_i128 << (width * 8)) - 1)
            );
            assert_eq!(integral(&data[1..], kind, false), None);
        }
    }

    #[test]
    fn narrowed_defaults_use_first_row_and_do_not_pad_missing_bytes() {
        let mut rows = vec![];
        for (field, start) in [(2u32, 1u32), (0, u32::MAX), (2, 0), (0, 0)] {
            rows.extend(field.to_le_bytes());
            rows.extend(307u16.to_le_bytes());
            rows.extend(start.to_le_bytes());
        }
        let table = Table {
            bytes: &rows,
            count: Some(4),
        };
        let values = Defaults::read(table, &[4, 0x80], 4).unwrap();
        assert!(values.lookup(0).is_none() && values.lookup(1).is_none());
        let (ty, data) = values.lookup(2).unwrap();
        assert_eq!(ty, 307);
        assert_eq!(integral(data, 8, true), None);
        assert_eq!(integral(data, 4, true), Some(-128));
    }
}
