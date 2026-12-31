use super::*;

#[test]
fn name_cache_checks_offsets_collisions_and_repeated_expansion() {
    let mut heap = vec![0; NAME_SLOTS * 2 + 1];
    heap[..4].copy_from_slice(b"one\0");
    heap[NAME_SLOTS..][..4].copy_from_slice(b"two\0");
    heap[2 * NAME_SLOTS] = b'x';
    let mut names = Names::new(&heap, 14);
    let mut read = |offset: usize| names.borrow(&mut Cursor(&(offset as u32).to_le_bytes()));
    assert_eq!(read(0).unwrap(), "one");
    assert_eq!(read(0).unwrap(), "one");
    assert_eq!(read(NAME_SLOTS).unwrap(), "two");
    assert_eq!(read(3).unwrap(), "");
    assert_eq!(read(1).unwrap(), "ne");
    assert_eq!(read(0).unwrap(), "one");
    assert!(read(0).unwrap_err().to_string().contains("expansion"));
    assert!(
        read(2 * NAME_SLOTS)
            .unwrap_err()
            .to_string()
            .contains("unterminated")
    );
    assert!(
        read(heap.len())
            .unwrap_err()
            .to_string()
            .contains("unterminated")
    );
    assert!(
        read(heap.len() + 1)
            .unwrap_err()
            .to_string()
            .contains("outside")
    );
}

#[test]
fn name_cache_never_accepts_a_utf8_continuation_or_invalid_alias() {
    let mut heap = vec![0; NAME_SLOTS + 2];
    heap[..2].copy_from_slice("π".as_bytes());
    heap[NAME_SLOTS] = 0xff;
    let mut names = Names::new(&heap, 8);
    for (offset, valid) in [(0, true), (1, false), (NAME_SLOTS, false), (0, true)] {
        let name = names.borrow(&mut Cursor(&(offset as u32).to_le_bytes()));
        assert_eq!(name.ok(), valid.then_some("π"));
    }
}

// One image, one type, one field, one method, one parameter. The member
// indices include all-ones sentinels at each possible encoded width.
pub(crate) fn fixture(version: u32, ty_width: usize) -> Vec<u8> {
    fixture_rows(version, ty_width, false)
}

pub(crate) fn fixture_with_value_type() -> Vec<u8> {
    fixture_rows(31, 4, true)
}

fn fixture_rows(version: u32, ty_width: usize, extra_value: bool) -> Vec<u8> {
    let compact = version >= 38;
    let index = if compact { 1 } else { 4 };
    let stride = if compact { 12 } else { 8 };
    let mut sections = vec![Vec::new(); if version == 24 { 32 } else { 31 }];
    sections[2] = b"\0Example.dll\0Ns\0Example\0Do\0arg\0Field\0".to_vec();
    fn put(rec: &mut Vec<u8>, value: u32, width: usize) {
        rec.extend_from_slice(&value.to_le_bytes()[..width]);
    }
    sections[1] = b"ok!".to_vec();
    for value in if version >= 39 { [0, 3] } else { [3, 0] } {
        put(&mut sections[0], value, 4);
    }
    let field_ref = &mut sections[if version == 24 { 24 } else { 22 }];
    put(field_ref, 16, ty_width);
    put(field_ref, 0, 4);
    let method = &mut sections[5];
    put(method, 24, 4);
    put(method, 0, index);
    put(method, 17, ty_width);
    if version >= 31 {
        put(method, 0x08000000, 4);
    }
    put(method, 0, if version >= 39 { 1 } else { 4 });
    put(method, u32::MAX, index);
    put(method, 0x06000001, 4);
    for n in [6, 0, 0xffff, 1] {
        put(method, n, 2);
    }
    let parameter = &mut sections[10];
    put(parameter, 27, 4);
    put(parameter, 0x08000001, 4);
    put(parameter, 19, ty_width);
    let field = &mut sections[11];
    put(field, 31, 4);
    put(field, 18, ty_width);
    put(field, 0x04000001, 4);
    let ty = &mut sections[19];
    put(ty, 16, 4);
    put(ty, 13, 4);
    put(ty, 16, ty_width);
    if version == 24 {
        put(ty, 15, 4);
    }
    put(ty, u32::MAX, ty_width);
    put(ty, u32::MAX, ty_width);
    if version <= 31 {
        put(ty, 16, 4);
    }
    put(ty, u32::MAX, index);
    for n in [
        1,
        0,
        0,
        u32::MAX,
        u32::MAX,
        u32::MAX,
        u32::MAX,
        u32::MAX,
        u32::MAX,
    ] {
        put(ty, n, 4);
    }
    for n in [1, 0, 1, 0, 0, 0, 0, 0] {
        put(ty, n, 2);
    }
    put(ty, 0, 4);
    put(ty, 0x02000001, 4);
    if extra_value {
        // The extra v31 type has no members and its own byval type index.
        let mut value = ty.clone();
        value[8..12].copy_from_slice(&17u32.to_le_bytes());
        let end = value.len();
        value[end - 24..end - 8].fill(0);
        value[end - 8..end - 4].copy_from_slice(&1u32.to_le_bytes());
        value[end - 4..].copy_from_slice(&0x02000002u32.to_le_bytes());
        ty.extend(value);
    }
    let image = &mut sections[20];
    put(image, 1, 4);
    put(image, 0, 4);
    put(image, 0, index);
    put(image, 1 + u32::from(extra_value), 4);
    put(image, u32::MAX, index);
    put(image, 0, 4);
    for n in [u32::MAX, 1, 0, 0] {
        put(image, n, 4);
    }
    let assembly = &mut sections[21];
    put(assembly, 0, 4);
    put(assembly, 0x20000001, 4);
    if compact {
        put(assembly, 1, 4);
    }
    put(assembly, u32::MAX, 4);
    put(assembly, 0, 4);
    put(assembly, 16, 4);
    assembly.resize(assembly.len() + 44, 0);
    let mut data = Vec::new();
    put(&mut data, 0xfab11baf, 4);
    put(&mut data, version, 4);
    let mut start = (8 + stride * sections.len()) as u32;
    for s in &sections {
        put(&mut data, start, 4);
        put(&mut data, s.len() as u32, 4);
        if compact {
            put(&mut data, u32::from(!s.is_empty()), 4);
        }
        start += s.len() as u32;
    }
    for s in sections {
        data.extend_from_slice(&s);
    }
    data
}

#[test]
fn versioned_members_and_narrow_indices() {
    for v in 24..=39 {
        let widths: &[usize] = if v >= 38 { &[1, 2, 4] } else { &[4] };
        for &width in widths {
            let data = fixture(v, width);
            let md = Metadata::parse(&data).unwrap();
            assert_eq!(md.version, v);
            assert_eq!(md.literal_count(), 1);
            assert_eq!(md.literal(0), Some("ok!"));
            assert_eq!(md.field_ref_count(), 1);
            assert_eq!(md.field_refs[0], (16, 0));
            assert_eq!(md.images[0].name, "Example.dll");
            assert_eq!(md.assemblies[0].name, "Example");
            assert_eq!(md.types[0].namespace, "Ns");
            assert_eq!(md.types[0].byval_type, 16);
            assert_eq!(md.types[0].parent_type, -1);
            assert_eq!(md.types[0].method_count, 1);
            assert_eq!(md.fields[0].name, "Field");
            assert_eq!(md.fields[0].type_index, 18);
            let m = &md.methods[0];
            assert_eq!(m.name, "Do");
            assert_eq!(m.token, 0x06000001);
            assert_eq!(m.flags, 6);
            assert_eq!(m.return_type, 17);
            assert_eq!(m.generic_container, -1);
            assert_eq!(m.parameters[0].name, "arg");
            assert_eq!(m.parameters[0].type_index, 19);
        }
    }
}

#[test]
fn corruption_is_reported_without_partial_models() {
    let data = fixture(39, 2);
    for i in 0..data.len() {
        assert!(Metadata::parse(&data[..i]).is_err(), "truncated at {i}");
    }
    let method = u32::from_le_bytes(data[68..72].try_into().unwrap()) as usize;
    for (offset, value) in [
        (0, 0u32),
        (4, 40),
        (68, 8),
        (72, u32::MAX),
        (76, 2),
        (method, u32::MAX),
    ] {
        let mut copy = data.clone();
        copy[offset..offset + 4].copy_from_slice(&value.to_le_bytes());
        assert!(Metadata::parse(&copy).is_err(), "invalid value at {offset}");
    }
    for offset in [method + 4, method + 11] {
        let mut copy = data.clone();
        copy[offset] = 0xff;
        assert!(
            Metadata::parse(&copy).is_err(),
            "invalid member range at {offset}"
        );
    }
}

#[test]
fn literal_ranges_observe_lengths_padding_and_sentinels() {
    let heap = b"a\0b\xc3\xa9";
    for (version, words, declared, padding) in [
        (31, vec![0, 0, 3, 0, 2, 3], None, 3),
        (38, vec![0, 0, 3, 0, 2, 3], Some(3), 0),
        (39, vec![0, 0, 3, 5], Some(4), 0),
        (39, vec![0, 0, 3, 5], Some(3), 0),
        (39, vec![0, 0, 3], Some(3), 0),
    ] {
        let bytes: Vec<_> = words.into_iter().flat_map(u32::to_le_bytes).collect();
        let data = fixture(version, 4);
        let mut metadata = Metadata::parse(&data).unwrap();
        metadata.literal_data = heap.to_vec().into();
        metadata
            .literal_data
            .to_mut()
            .resize(heap.len() + padding, 0);
        metadata.literal_ranges = literal_ranges(
            Table {
                bytes: &bytes,
                count: declared,
            },
            version,
            metadata.literal_data.len() as u32,
        )
        .unwrap();
        assert_eq!(metadata.literal_count(), 3);
        assert_eq!(metadata.literal(0), Some(""));
        assert_eq!(metadata.literal(1), Some("a\0b"));
        assert_eq!(metadata.literal(2), Some("é"));
        assert_eq!(metadata.literal(3), None);
        assert_eq!(metadata.literal(u32::MAX), None);
    }
}

#[test]
fn reject_corrupt_literal_ranges() {
    for (version, words, count) in [
        (31, vec![u32::MAX, 1], None),
        (31, vec![1, 5], None),
        (39, vec![0, 5, 4], Some(3)),
        (39, vec![0, 6], Some(2)),
        (39, vec![0, 1, 2, 3, 5], Some(2)),
    ] {
        let bytes: Vec<_> = words.into_iter().flat_map(u32::to_le_bytes).collect();
        assert!(
            literal_ranges(
                Table {
                    bytes: &bytes,
                    count
                },
                version,
                5
            )
            .is_err()
        );
    }
}

#[test]
fn raw_names_and_literals_are_borrowed_but_specializations_are_independent() {
    let mut signature = {
        let data = fixture(39, 2);
        let mut md = Metadata::parse(&data).unwrap();
        let method = &md.methods[0];
        assert!(matches!(md.literal_data, Cow::Borrowed(_)));
        for name in [&method.name, &method.parameters[0].name, &md.fields[0].name] {
            assert!(matches!(name, Cow::Borrowed(_)));
            assert!(data.as_ptr_range().contains(&name.as_ptr()));
        }
        let owned = method.owned_signature();
        md.methods[0].name.to_mut().push('2');
        assert_eq!(md.methods[0].name, "Do2");
        assert_eq!(owned.name, "Do");
        owned
    };
    assert_eq!(signature.parameters[0].name, "arg");
    signature.parameters[0].name.to_mut().push('1');
    assert_eq!(signature.parameters[0].name, "arg1");
}

#[test]
fn name_terminators_and_utf8_across_the_short_scan_boundary() {
    for len in 28..=36 {
        let name = format!("{}例", "a".repeat(len));
        let mut heap = format!("{name}\0tail").into_bytes();
        let mut names = Names::new(&heap, name.len());
        assert_eq!(names.borrow(&mut Cursor(&[0; 4])).unwrap(), name);
        assert_eq!(names.remaining, 0);
        heap[name.len()] = b'x';
        assert!(
            Names::new(&heap, usize::MAX)
                .borrow(&mut Cursor(&[0; 4]))
                .is_err()
        );
        heap[len + 1] = 0;
        assert!(
            Names::new(&heap, usize::MAX)
                .borrow(&mut Cursor(&[0; 4]))
                .is_err()
        );
    }
}

#[test]
fn scanned_length_matches_first_nul_with_word_borrows_and_short_tails() {
    for prefix in 0..8 {
        for len in 0..74 {
            for fill in [1u8, b'x', 0x80, 0xff] {
                let mut guarded = vec![fill; prefix + len + 1];
                guarded[prefix + len] = 0;
                let names = &guarded[prefix..prefix + len];
                assert_eq!(name_len(names), None);
                for i in 0..len {
                    guarded[prefix + i] = 0;
                    assert_eq!(name_len(&guarded[prefix..prefix + len]), Some(i));
                    guarded[prefix + i] = fill;
                }
            }
        }
    }
}

#[test]
fn borrowed_names_match_reference_for_all_offsets_and_suffixes() {
    let mut heap = "\0Aπ字\0ok\0βc\0😀\0no-trailing-zero".as_bytes().to_vec();
    for valid in [true, false] {
        if !valid {
            heap.push(0xff);
        }
        let mut names = Names::new(&heap, usize::MAX);
        for i in 0..=heap.len() {
            let input = (i as u32).to_le_bytes();
            let expected = std::ffi::CStr::from_bytes_until_nul(&heap[i..])
                .ok()
                .and_then(|s| s.to_str().ok());
            for _ in 0..2 {
                assert_eq!(names.borrow(&mut Cursor(&input)).ok(), expected);
            }
        }
    }
}

#[test]
fn narrowed_indices_and_spans_preserve_boundaries_and_sentinels() {
    for width in [1, 2, 4] {
        let max = u32::MAX >> (32 - width * 8);
        for raw in [0, 1, max / 2, max - 1, max] {
            let buf = raw.to_le_bytes();
            let mut r = Cursor(&buf);
            let want = if raw == max { -1 } else { raw as i32 };
            assert_eq!(r.index(width).unwrap(), want);
            assert_eq!(r.0, &buf[width..]);
            assert!(Cursor(&buf[..width - 1]).index(width).is_err());
        }
    }
    assert!(Cursor(&[0; 4]).index(3).is_err());
    assert_eq!(span(-1, 0, 0).unwrap(), 0..0);
    assert!(span(-1, 1, 1).is_err());
    assert_eq!(span(1, 2, 3).unwrap(), 1..3);
    assert!(span(1, 3, 3).is_err());
}
