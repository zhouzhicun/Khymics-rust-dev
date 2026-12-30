use super::Native;
use object::elf;

fn write(image: &mut [u8], address: usize, values: &[u64]) {
    for (word, value) in image[address..]
        .as_chunks_mut::<8>()
        .0
        .iter_mut()
        .zip(values)
    {
        *word = value.to_le_bytes();
    }
}

// Minimal stripped ELF with no section headers. Data VAs equal file offsets,
// text lives at 0x4000, and the second module's all-null table lives in BSS.
pub(crate) fn example() -> Vec<u8> {
    let mut b = vec![0u8; 0x900];
    b[..7].copy_from_slice(b"\x7fELF\x02\x01\x01");
    b[16..18].copy_from_slice(&elf::ET_DYN.to_le_bytes());
    b[18..20].copy_from_slice(&elf::EM_AARCH64.to_le_bytes());
    b[20] = 1;
    b[32] = 64;
    b[52] = 64;
    b[54] = 56;
    b[56] = 3;
    write(&mut b, 64, &[0x500000001, 0, 0x4000, 0, 0x200, 0x200, 1]);
    write(
        &mut b,
        120,
        &[0x600000001, 0x200, 0x200, 0, 0x700, 0x800, 1],
    );
    write(&mut b, 176, &[0x600000002, 0x200, 0x200, 0, 64, 64, 1]);

    write(
        &mut b,
        0x200,
        &[elf::DT_RELA as u64, 0x240, elf::DT_RELASZ as u64, 24],
    );
    write(
        &mut b,
        0x240,
        &[0x4a0, elf::R_AARCH64_RELATIVE as u64, 0x4100],
    );

    // Code registration, generic pointer, invoker, modules.
    write(&mut b, 0x310, &[1, 0x400, 0, 1, 0x408]);
    write(&mut b, 0x378, &[2, 0x418]);
    write(&mut b, 0x400, &[0x4108, 0x410c, 0, 0x440, 0x460]);
    write(&mut b, 0x440, &[0x480, 2, 0x4a0]);
    write(&mut b, 0x460, &[0x490, 1, 0x900]);
    b[0x480..0x485].copy_from_slice(b"A.dll");
    b[0x490..0x495].copy_from_slice(b"B.dll");

    // Metadata registration, one method spec and one object argument.
    write(
        &mut b,
        0x510,
        &[1, 0x600, 1, 0x610, 4, 0x620, 1, 0x640, 1, 0x650, 1, 0x658],
    );
    write(&mut b, 0x600, &[0x660]);
    write(&mut b, 0x620, &[0x680, 0x690, 0x6a0, 0x6b0]);
    write(&mut b, 0x640, &[0xffff_ffff_0000_0001, 0]);
    write(&mut b, 0x650, &[0x6f0, 0x6e0]);
    write(&mut b, 0x660, &[1, 0x670, 0x680]);
    write(
        &mut b,
        0x680,
        &[
            0,
            0x1c0000,
            0,
            0x2012_00ab,
            0x6d0,
            0x150000,
            0x6a0,
            0x1d0000,
        ],
    );
    write(&mut b, 0x6d0, &[0x690]);
    write(&mut b, 0x6f0, &[0xffff_ffff_0000_0010]);
    b
}

#[test]
fn module_slots_are_one_based_and_relocated() {
    let b = example();
    let n = Native::parse(&b, &["A.dll".into()]).unwrap();
    assert_eq!(n.registration(), (Some(0x300), Some(0x500)));
    assert_eq!(n.module_count(), 2);
    assert_eq!(n.method_address("A.dll", 0x06000001), Some(0x4100));
    assert_eq!(n.bytes_at(0x4a0, 8), Some([0; 8].as_slice()));
    assert_eq!(n.method_address("B.dll", 0x06000001), None);
    for token in [0x06000000, 0x06000002, 0x06000003, 0x02000001] {
        assert_eq!(n.method_address("A.dll", token), None);
    }
    assert_eq!(n.function_end(0x4100), None);
    assert!(n.bytes_at(0x8fc, 8).is_none());
    assert!(n.pointer(u64::MAX).is_none());
}

#[test]
fn type_references_and_field_offsets_use_separate_index_spaces() {
    let b = example();
    let n = Native::parse(&b, &[]).unwrap();
    let t = n.type_info(1).unwrap();
    assert!(t.by_ref);
    assert_eq!(t.attributes, 0xab);
    let array = n.type_info(3).unwrap();
    let element = n.type_at(array.data).unwrap();
    assert_eq!(element.kind, 0x15);
    assert_eq!(element.definition, Some(0));
    assert_eq!(n.field_offset(0, 0), Some(16));
    assert_eq!(n.field_offset(0, 1), Some(-1));
    assert_eq!(n.field_offset(1, 0), None);
    assert!(n.type_info(4).is_none());
}

#[test]
fn generic_entries_fill_only_missing_slots_with_shared_code() {
    let mut b = example();
    let n = Native::parse(&b, &[]).unwrap();
    let mut addresses = [None, None];
    n.bind_generic_methods(&mut addresses, &[]);
    assert_eq!(addresses, [None, Some(0x4108)]);
    addresses[1] = Some(0x4100);
    n.bind_generic_methods(&mut addresses, &[]);
    assert_eq!(addresses[1], Some(0x4100));

    // A concrete int specialization alone cannot stand in for an open body.
    write(&mut b, 0x688, &[0x080000]);
    let mut addresses = [None, None];
    Native::parse(&b, &[])
        .unwrap()
        .bind_generic_methods(&mut addresses, &[]);
    assert_eq!(addresses, [None, None]);
}

#[test]
fn reject_wrong_assembly_and_truncated_segment() {
    let b = example();
    assert!(Native::parse(&b, &["C.dll".into()]).is_err());
    assert!(Native::parse(&b[..0x800], &[]).is_err());
    assert!(Native::parse(b"", &[]).is_err());
}

// Additional read-only load at 0x2000, with 128 file bytes followed by BSS.
pub(crate) fn readonly_example() -> Vec<u8> {
    let mut b = example();
    b.resize(0x980, 0);
    b[56] = 4;
    write(&mut b, 232, &[0x400000001, 0x900, 0x2000, 0, 128, 256, 1]);
    b
}

#[test]
fn readonly_excludes_bss_code_writable_and_ambiguous_mappings() {
    let mut b = readonly_example();
    let n = Native::parse(&b, &[]).unwrap();
    assert_eq!(n.readonly(0x2078, 8), Some([0; 8].as_slice()));
    for (va, len) in [
        (0x1fff, 4),
        (0x2079, 8),
        (0x2080, 4),
        (0x4100, 4),
        (0x620, 4),
        (0x2000, 0),
        (u64::MAX, 4),
    ] {
        assert!(n.readonly(va, len).is_none());
    }
    write(&mut b, 120 + 40, &[0x1e08]); // writable segment's BSS now touches the literal
    let n = Native::parse(&b, &[]).unwrap();
    assert!(n.readonly(0x2004, 8).is_none());
    assert!(n.readonly(0x2008, 8).is_some());
}

#[test]
fn readonly_blocks_partial_and_unresolved_loader_writes() {
    for kind in [
        elf::R_AARCH64_RELATIVE,
        elf::R_AARCH64_GLOB_DAT,
        elf::R_AARCH64_TLSDESC,
    ] {
        let mut b = readonly_example();
        write(&mut b, 0x240, &[0x2010, kind as u64, 0]);
        let n = Native::parse(&b, &[]).unwrap();
        assert!(n.readonly(0x2008, 8).is_some());
        assert!(n.readonly(0x200c, 8).is_none());
        assert!(n.readonly(0x2014, 4).is_none());
        assert_eq!(
            n.readonly(0x2018, 4).is_none(),
            kind == elf::R_AARCH64_TLSDESC
        );
    }
    let mut b = readonly_example();
    write(
        &mut b,
        0x200,
        &[
            elf::DT_JMPREL as u64,
            0x240,
            elf::DT_PLTRELSZ as u64,
            24,
            elf::DT_PLTREL as u64,
            elf::DT_RELA as u64,
        ],
    );
    write(&mut b, 0x240, &[0x2010, elf::R_AARCH64_JUMP_SLOT as u64, 0]);
    let n = Native::parse(&b, &[]).unwrap();
    assert!(n.readonly(0x2010, 4).is_none());
    assert!(n.readonly(0x2018, 4).is_some());
    write(&mut b, 0x200, &[36, 0x240]); // DT_RELR is not decoded here.
    assert!(
        Native::parse(&b, &[])
            .unwrap()
            .readonly(0x2018, 4)
            .is_none()
    );
}

#[test]
fn reverse_type_map_matches_relocated_and_raw_pointers() {
    let bytes = example();
    let mut n = Native::parse(&bytes, &[]).unwrap();
    // Null entry, unrelated fixups, alias of the first raw pointer and
    // duplicate fixups must follow the same lookup policy as pointer().
    n.relocations = vec![
        (0x600, 1),
        (0x626, 42),
        (0x628, 0),
        (0x630, 0x680),
        (0x638, 0x700),
        (0x638, 0x708),
        (0x640, 2),
    ];
    let mut expected = std::collections::HashMap::new();
    for i in 0..4 {
        let p = n.pointer(0x620 + 8 * i).unwrap();
        if p != 0 {
            expected.entry(p).or_insert(i as i32);
        }
    }
    assert_eq!(n.type_indices(), expected);
    assert_eq!(expected[&0x680], 0);
}

#[test]
fn table_in_rx_needs_an_unambiguous_immutable_data_section() {
    let mut b = example();
    assert!(
        Native::parse(&b, &[])
            .unwrap()
            .jump_table_bytes(0x4180, 4)
            .is_none()
    );
    b.resize(0x9c0, 0);
    write(&mut b, 40, &[0x900]);
    b[58] = 64;
    b[60] = 2;
    let section = [
        u64::from(elf::SHT_PROGBITS) << 32,
        u64::from(elf::SHF_ALLOC),
        0x4180,
        0x180,
        32,
        0,
        1,
        0,
    ];
    write(&mut b, 0x940, &section);
    let n = Native::parse(&b, &[]).unwrap();
    assert_eq!(n.jump_table_bytes(0x4180, 32), Some(&b[0x180..0x1a0]));
    assert!(n.readonly(0x4180, 4).is_none());
    assert!(n.jump_table_bytes(0x417f, 4).is_none());
    assert!(n.jump_table_bytes(0x419e, 4).is_none());
    for (at, word) in [
        (0x940, u64::from(elf::SHT_NOBITS) << 32),
        (0x948, u64::from(elf::SHF_ALLOC | elf::SHF_EXECINSTR)),
        (0x948, u64::from(elf::SHF_ALLOC | elf::SHF_WRITE)),
        (0x958, 0x184), // section bytes do not match PT_LOAD
        (0x960, u64::MAX),
        (0x240, 0x417c),   // RELATIVE fixup overlaps the first four bytes
        (64, 0x700000001), // writable PT_LOAD
    ] {
        let mut altered = b.clone();
        write(&mut altered, at, &[word]);
        assert!(
            Native::parse(&altered, &[])
                .unwrap()
                .jump_table_bytes(0x4180, 4)
                .is_none(),
            "{at:x}/{word:x}"
        );
    }
    b[60] = 3;
    write(&mut b, 0x980, &section);
    assert!(
        Native::parse(&b, &[])
            .unwrap()
            .jump_table_bytes(0x4180, 4)
            .is_none()
    );
}

#[test]
fn class_context_uses_the_owning_module_and_exact_token_range() {
    fn lookup(change: impl Fn(&mut [u8])) -> Option<u32> {
        let mut b = example();
        // Relocate A's module record. Other registration data is unchanged.
        write(&mut b, 0x418, &[0x700]);
        write(&mut b, 0x700, &[0x480, 2, 0x4a0]);
        write(&mut b, 0x740, &[2, 0x780, 3, 0x7a0]);
        write(
            &mut b,
            0x780,
            &[0x02000001, 0x02000002_00000001, 0x00000002_00000001],
        );
        write(&mut b, 0x7a0, &[2, 0x800, 3, 0x808, 2, 0x810]);
        write(&mut b, 0x810, &[3]);
        change(&mut b);
        let n = Native::parse(&b, &["A.dll".into(), "B.dll".into()]).unwrap();
        assert_eq!(n.method_address("A.dll", 0x06000001), Some(0x4100));
        assert_eq!(n.context_class("B.dll", 0x02000002, 1), None);
        assert_eq!(n.context_class("A.dll", 0x02000002, 2), None);
        assert_eq!(n.context_class("A.dll", 0x02000003, 0), None);
        assert_eq!(n.context_class("A.dll", 0x02000002, 0), None);
        n.context_class("A.dll", 0x02000002, 1)
    }
    assert_eq!(lookup(|_| {}), Some(3));
    for (offset, value) in [
        (0x7c0, 3),
        (0x7c8, 0),
        (0x7c8, u64::MAX),
        (0x810, 4),
        (0x790, 0x00000003_00000001),
        (0x790, 0x00000002_ffffffff),
        (0x780, 0x02000002),
        (0x750, 0),
        (0x758, 0x8f8),
    ] {
        assert_eq!(lookup(|b| write(b, offset, &[value])), None, "{offset:#x}");
    }
}
