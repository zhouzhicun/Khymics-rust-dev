//! Default values share the input heap with parameter constants and arrays.
//! A method-only replay need not decode the field table or copy its values.
use super::{Cursor, Table, measured_index};
use anyhow::Result;
use std::sync::OnceLock;

#[derive(Default, Debug)]
pub(super) struct Defaults<'a> {
    rows: &'a [u8],
    data: &'a [u8],
    width: usize,
    // Most files are ordered by field index. Only unordered tables need
    // a secondary index. Empty means that the original order is usable.
    order: OnceLock<Vec<usize>>,
    // Field and parameter defaults share a single untyped heap. Only
    // array initialization needs the boundary index.
    parameters: Option<(&'a [u8], usize)>,
    starts: OnceLock<Vec<u32>>,
}

impl<'a> Defaults<'a> {
    pub(super) fn read(table: Table<'a>, data: &'a [u8], type_width: usize) -> Result<Self> {
        // Through v39 field and data indices are always 32 bits. Only
        // the runtime type index may be narrowed.
        let width = measured_index(table, 8, type_width)?;
        table.len(8 + width)?;
        Ok(Self {
            rows: table.bytes,
            data,
            width,
            order: OnceLock::new(),
            parameters: None,
            starts: OnceLock::new(),
        })
    }

    pub(super) fn with_parameters(mut self, table: Table<'a>, type_width: usize) -> Self {
        if let Ok(width) = measured_index(table, 8, type_width)
            && table.len(width + 8).is_ok()
        {
            self.parameters = Some((table.bytes, width + 8));
        }
        self
    }

    fn lookup(&self, id: u32) -> Option<(u32, &[u8])> {
        let (ty, start) = self.locate(id, false)?;
        let bytes = self.data.get(start as usize..)?;
        (!bytes.is_empty()).then_some((ty, &bytes[..bytes.len().min(8)]))
    }

    fn rva(&self, id: u32, expected: u32, len: usize) -> Option<&[u8]> {
        let params = self.parameters?;
        let (ty, start) = self.locate(id, true)?;
        if len == 0 || ty != expected {
            return None;
        }
        let starts = self.starts.get_or_init(|| {
            let mut rows = Vec::new();
            for (table, stride) in [(self.rows, self.width + 8), params] {
                for row in table.chunks_exact(stride) {
                    let off = u32::from_le_bytes(*row.last_chunk().unwrap());
                    if off != u32::MAX {
                        rows.push(off);
                    }
                }
            }
            rows.sort_unstable();
            rows
        });
        let offset = start as usize;
        let end = offset.checked_add(len)?;
        if let Some(&next) = starts.get(starts.partition_point(|&a| a <= start))
            && end > next as usize
        {
            return None;
        }
        self.data.get(offset..end)
    }

    fn locate(&self, id: u32, unique: bool) -> Option<(u32, u32)> {
        let stride = 8 + self.width;
        let count = self.rows.len() / stride;
        let row = |index: usize| &self.rows[index * stride..][..stride];
        // The stride and exact count were checked when opening the table.
        let field = |index| u32::from_le_bytes(*row(index).first_chunk().unwrap());
        let order = self.order.get_or_init(|| {
            if (0..count).map(field).is_sorted() {
                Vec::new()
            } else {
                let mut rows: Vec<_> = (0..count).collect();
                rows.sort_by_key(|&i| field(i));
                rows
            }
        });
        // Lower bound preserves the first entry of a repeated field,
        // including an unusable one. Never substitute the next value.
        let physical = |i| order.get(i).copied().unwrap_or(i);
        let (mut lo, mut hi) = (0, count);
        while lo < hi {
            let mid = lo + (hi - lo) / 2;
            if field(physical(mid)) < id {
                lo = mid + 1;
            } else {
                hi = mid;
            }
        }
        if lo == count {
            return None;
        }
        let mut reader = Cursor(row(physical(lo)));
        if reader.u32().ok()? != id {
            return None;
        }
        let ty = u32::try_from(reader.index(self.width).ok()?).ok()?;
        if unique && lo + 1 < count && field(physical(lo + 1)) == id {
            return None;
        }
        Some((ty, reader.u32().ok()?))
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

impl super::Metadata<'_> {
    pub(crate) fn field_data(&self, id: u32, ty: u32, len: usize) -> Option<&[u8]> {
        self.defaults.rva(id, ty, len)
    }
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
    #[test]
    fn ordered_defaults_stay_borrowed_and_keep_the_first_match() {
        let data = [3, 5, 7, 9];
        let mut rows = vec![];
        for (field, start) in [(1u32, 0u32), (3, 1), (3, 2), (8, 3)] {
            rows.extend(field.to_le_bytes());
            rows.push(12u8);
            rows.extend(start.to_le_bytes());
        }
        let table = Table {
            bytes: &rows,
            count: Some(4),
        };
        let values = Defaults::read(table, &data, 4).unwrap();
        assert!(values.order.get().is_none());
        for key in [0, 2, 4, 9, u32::MAX] {
            assert_eq!(values.lookup(key), None);
        }
        assert_eq!(values.lookup(1), Some((12, &data[..])));
        assert_eq!(values.lookup(3).unwrap().1.as_ptr(), data[1..].as_ptr());
        assert_eq!(values.lookup(8), Some((12, &data[3..])));
        assert!(values.order.get().unwrap().is_empty());
        assert!(Defaults::default().lookup(0).is_none());
    }
}

#[test]
fn static_fields_observe_parameter_boundaries_and_unique_types() {
    let field = [5u32, 3, 8, 4, 2, 0, 6, 4, 16, 6, 4, 20]
        .into_iter()
        .flat_map(u32::to_le_bytes)
        .collect::<Vec<_>>();
    let param = [1u32, 2, 12]
        .into_iter()
        .flat_map(u32::to_le_bytes)
        .collect::<Vec<_>>();
    let heap = [0u8; 24];
    let rows = Table {
        bytes: &field,
        count: Some(4),
    };
    let params = Table {
        bytes: &param,
        count: Some(1),
    };
    let v = Defaults::read(rows, &heap, 4)
        .unwrap()
        .with_parameters(params, 4);
    assert_eq!(v.rva(4, 2, 8), Some(&heap[..8]));
    assert_eq!(v.rva(5, 3, 4), Some(&heap[8..12]));
    assert_eq!(v.rva(5, 3, 5), None);
    assert_eq!(v.rva(4, 2, 9), None);
    assert_eq!(v.rva(5, 4, 1), None);
    assert_eq!(v.rva(6, 4, 2), None);
    assert_eq!(v.rva(4, 2, 0), None);
    assert_eq!(v.rva(5, 3, usize::MAX), None);
}
