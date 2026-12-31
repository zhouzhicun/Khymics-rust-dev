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
    let ids = n.type_indices();
    assert_eq!(ids.len(), expected.len());
    for (p, id) in &expected {
        assert_eq!(ids.get(p), Some(id));
    }
    assert_eq!(expected[&0x680], 0);
}

#[test]
fn table_in_rx_needs_an_unambiguous_immutable_data_section() {
    let mut b = example();
    assert!(
        Native::parse(&b, &[])
            .unwrap()
            .jump_table_bytes(0x4180, 4, 0x4100)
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
    assert_eq!(
        n.jump_table_bytes(0x4180, 32, 0x4100),
        Some(&b[0x180..0x1a0])
    );
    assert!(n.readonly(0x4180, 4).is_none());
    assert!(n.jump_table_bytes(0x417f, 4, 0x4100).is_none());
    assert!(n.jump_table_bytes(0x419e, 4, 0x4100).is_none());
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
                .jump_table_bytes(0x4180, 4, 0x4100)
                .is_none(),
            "{at:x}/{word:x}"
        );
    }
    b[60] = 3;
    write(&mut b, 0x980, &section);
    assert!(
        Native::parse(&b, &[])
            .unwrap()
            .jump_table_bytes(0x4180, 4, 0x4100)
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

// One RX section covers immutable constants and code with the unwind
// directory in between. Keep the existing synthetic PT_LOAD mapping.
fn merged_rx() -> Vec<u8> {
    let mut b = example();
    b.resize(0x9c0, 0);
    write(&mut b, 40, &[0x900]);
    b[58] = 64;
    b[60] = 2;
    write(
        &mut b,
        0x940,
        &[
            u64::from(elf::SHT_PROGBITS) << 32,
            u64::from(elf::SHF_ALLOC | elf::SHF_EXECINSTR),
            0x4120,
            0x120,
            0xe0,
            0,
            1,
            0,
        ],
    );
    b[56] = 4;
    write(
        &mut b,
        232,
        &[
            u64::from(elf::PT_GNU_EH_FRAME) | (4u64 << 32),
            0x160,
            0x4160,
            0,
            20,
            20,
            4,
        ],
    );
    // A single FDE at 0x4194 for [0x41c0, 0x41e0).
    b[0x160..0x174].copy_from_slice(&[
        1, 0x1b, 3, 0x3b, 0x1c, 0, 0, 0, 1, 0, 0, 0, 0x60, 0, 0, 0, 0x34, 0, 0, 0,
    ]);
    b[0x180..0x194].copy_from_slice(&[
        16, 0, 0, 0, 0, 0, 0, 0, 1, b'z', b'R', 0, 1, 0x78, 30, 1, 0x1b, 0, 0, 0,
    ]);
    b[0x194..0x1a8].copy_from_slice(&[
        16, 0, 0, 0, 24, 0, 0, 0, 0x24, 0, 0, 0, 0x20, 0, 0, 0, 0, 0, 0, 0,
    ]);
    b
}

#[test]
fn merged_rx_table_requires_ordered_unwind_evidence_and_exact_mapping() {
    let b = merged_rx();
    let n = Native::parse(&b, &[]).unwrap();
    assert_eq!(n.function_end(0x41c0), Some(0x41e0));
    assert_eq!(
        n.jump_table_bytes(0x415c, 4, 0x41c0),
        Some(&b[0x15c..0x160])
    );
    assert_eq!(n.readonly(0x415c, 4), None);
    for (start, size, entry) in [
        (0x415d, 4, 0x41c0), // overlaps header
        (0x41c0, 4, 0x41c0), // actual machine code
        (0x415c, 4, 0x4150), // method before function region
        (0x415c, 4, 0x41c4), // lies in an indexed function but not at its start
        (0x415c, 4, 0x4200), // method outside merged section
    ] {
        assert!(n.jump_table_bytes(start, size, entry).is_none());
    }
    for (at, word) in [
        (0x240, 0x4158), // overlapping relocation
        (
            0x948,
            u64::from(elf::SHF_ALLOC | elf::SHF_EXECINSTR | elf::SHF_WRITE),
        ),
        (0x958, 0x124),    // section and PT_LOAD disagree
        (0x168, 0),        // empty directory
        (0x1a0, 0x1000),   // FDE extends beyond section
        (0x194, 0),        // broken FDE
        (0x19c, 0x34),     // FDE disagrees with index
        (64, 0x700000001), // writable mapped bytes
    ] {
        let mut alt = b.clone();
        write(&mut alt, at, &[word]);
        let n = Native::parse(&alt, &[]).unwrap();
        assert!(
            n.jump_table_bytes(0x415c, 4, 0x41c0).is_none(),
            "{at:x}/{word:x}"
        );
    }
}

#[test]
fn merged_rx_still_requires_a_bounded_dispatch_and_local_targets() {
    let mut b = merged_rx();
    b[0x1a0] = 0x40; // Extend the synthetic FDE to cover all cases.
    b[0x140..0x143].copy_from_slice(&[0, 2, 2]);
    let words: [u32; 12] = [
        0x2a0003e1, // mov w1,w0
        0x7100083f, // cmp w1,#2
        0x54000108, // b.hi default
        0x10fffba8, // adr x8,0x4140
        0x10000089, // adr x9,case0
        0x3861690a, // ldrb w10,[x8,x1]
        0x8b0a0929, // add x9,x9,x10,lsl #2
        0xd61f0120, // br x9
        0x52800020, 0x14000002, 0x52800040, 0xd65f03c0,
    ];
    for (chunk, word) in b[0x1c0..].as_chunks_mut::<4>().0.iter_mut().zip(words) {
        chunk.copy_from_slice(&word.to_le_bytes());
    }
    let edges = |bytes: &[u8]| {
        let n = Native::parse(bytes, &[]).unwrap();
        let g = crate::graph::Graph::build_with_tables(
            0x41c0,
            &bytes[0x1c0..0x200],
            |_| 0,
            1,
            |_| false,
            |_| None,
            |addr, len| n.jump_table_bytes(addr, len, 0x41c0),
        )
        .unwrap();
        g.blocks[1].switch.as_ref().map(|sw| sw.cases.clone())
    };
    assert_eq!(
        edges(&b),
        Some(vec![(0x41e0, vec![0]), (0x41e8, vec![1, 2])])
    );
    for (at, byte) in [
        (0x142, 8),    // last target leaves this method
        (0x1c8, 0x0c), // b.gt signed comparison
        (0x160, 0),    // no unwind evidence
    ] {
        let mut alt = b.clone();
        alt[at] = byte;
        assert_eq!(edges(&alt), None);
    }
}

#[test]
fn unwind_compares_every_call_across_split_rows() {
    // CFA = SP+64, then SP+0 in a cold epilogue, then SP+64 again.
    let mut b = merged_rx();
    b[0x194] = 24;
    b[0x1a5..0x1ae].copy_from_slice(&[0x0c, 31, 64, 0x48, 0x0e, 0, 0x48, 0x0e, 64]);
    let n = Native::parse(&b, &[]).unwrap();
    let query = |sites: &[u64]| {
        n.common_frame(0x41c0, sites.iter().copied(), |row| match row.cfa() {
            gimli::CfaRule::RegisterAndOffset {
                register: gimli::Register(31),
                offset,
            } => Some(*offset),
            _ => None,
        })
    };
    assert_eq!(query(&[0x41c0, 0x41c4, 0x41d0, 0x41dc]), Some(64));
    assert_eq!(query(&[0x41c4, 0x41c8, 0x41d0]), None);
    assert_eq!(query(&[0x41c4, 0x41e0]), None);
    assert_eq!(query(&[0x41c4, 0x41c0]), None);
    assert_eq!(query(&[]), None);
}

pub(crate) fn metadata_pointer(b: &mut Vec<u8>) {
    // Move the program headers away from the synthetic text at 0x100.
    b.resize(0xa00, 0);
    b.copy_within(64..64 + 3 * 56, 0x900);
    write(b, 32, &[0x900]);
    b[56] = 4;
    write(
        b,
        0x900 + 3 * 56,
        &[
            0x400000000 | u64::from(elf::PT_GNU_RELRO),
            0x4a8,
            0x4a8,
            0,
            8,
            8,
            1,
        ],
    );
    write(b, 0x218, &[48]);
    write(b, 0x258, &[0x4a8, elf::R_AARCH64_RELATIVE as u64, 0x870]);
    write(b, 0x870, &[0x20000023]); // class 17
}

#[test]
fn relro_only_proves_a_unique_local_relocation_and_never_the_pointee() {
    let mut b = example();
    metadata_pointer(&mut b);
    let parse = |b: &[u8]| {
        Native::parse(b, &["A.dll".into()])
            .unwrap()
            .fixed_pointer(0x4a8)
    };
    let n = Native::parse(&b, &["A.dll".into()]).unwrap();
    assert_eq!(n.pointer(0x4a8), Some(0x870));
    assert!(n.fixed_pointer(0x4a8));
    for addr in [0x4a0, 0x4a9, 0x4b0, 0x870] {
        assert!(!n.fixed_pointer(addr));
    }
    for (pos, word) in [
        (0x900 + 3 * 56 + 8, 0x4b0),
        (0x900 + 3 * 56 + 32, 7),
        (0x258, 0x4a9),
        (0x260, u64::from(elf::R_AARCH64_GLOB_DAT)),
        (0x260, (1 << 32) | u64::from(elf::R_AARCH64_RELATIVE)),
        (0x220, 36), // DT_RELR
    ] {
        let mut bad = b.clone();
        write(&mut bad, pos, &[word]);
        assert!(!parse(&bad), "{pos:x}");
    }
    write(&mut b, 0x218, &[72]);
    write(
        &mut b,
        0x270,
        &[0x4a8, elf::R_AARCH64_RELATIVE as u64, 0x870],
    );
    assert!(!parse(&b));
}

#[test]
fn guard_byte_requires_private_zero_fill() {
    let mut image = example();
    let n = Native::parse(&image, &[]).unwrap();
    assert!(n.bss_flag(0x900) && n.bss_flag(0x9ff));
    assert!(!n.writable_slot(0x900));
    for addr in [0x8ff, 0xa00, 0x4100, u64::MAX] {
        assert!(!n.bss_flag(addr));
    }
    write(
        &mut image,
        0x240,
        &[0x910, elf::R_AARCH64_RELATIVE as u64, 0x4100],
    );
    let n = Native::parse(&image, &[]).unwrap();
    assert!(!n.bss_flag(0x910) && !n.bss_flag(0x917) && n.bss_flag(0x918));
    write(&mut image, 120, &[0x700000001]);
    assert!(!Native::parse(&image, &[]).unwrap().bss_flag(0x900));
}

#[test]
fn method_rgctx_is_disjoint_from_type_ranges_and_class_entries() {
    let mut b = example();
    write(&mut b, 0x418, &[0x700]);
    write(&mut b, 0x700, &[0x480, 2, 0x4a0]);
    write(&mut b, 0x740, &[2, 0x780, 3, 0x7a0]);
    write(
        &mut b,
        0x780,
        &[0x02000002, 0x06000002_00000001, 0x00000002_00000001],
    );
    write(&mut b, 0x7a0, &[2, 0x800, 3, 0x808, 2, 0x810]);
    write(&mut b, 0x810, &[3]);
    let n = Native::parse(&b, &["A.dll".into(), "B.dll".into()]).unwrap();
    assert_eq!(n.method_context_spec("A.dll", 0x06000002, 0), Some(0));
    assert_eq!(n.method_context_spec("A.dll", 0x06000002, 1), None);
    assert_eq!(n.method_context_spec("B.dll", 0x06000002, 0), None);
    assert_eq!(n.method_context_class("A.dll", 0x06000002, 1), Some(3));
    assert_eq!(n.method_context_class("A.dll", 0x06000002, 0), None);
    assert_eq!(n.method_context_class("A.dll", 0x02000002, 0), None);
    assert_eq!(n.context_class("A.dll", 0x06000002, 1), None);
}

#[test]
fn sparse_type_index_preserves_every_identity_and_first_alias() {
    use super::type_index::TypeIndex;
    for first in [8, 0x4200, 0x4700_0000, u64::MAX - 7] {
        let mut ids = TypeIndex::new(8192);
        let mut oracle = std::collections::HashMap::new();
        let mut probes = vec![0, 1, u64::MAX - 1, u64::MAX, 0x1000, 0x1007];
        for i in 0..8192i32 {
            let d = i as u64;
            let p = match i % 13 {
                3 => first.wrapping_add(16 * d + 3),
                4 => first.wrapping_sub(4096 * d),
                5 => first.wrapping_add(4096 * d),
                6 => u64::MAX,
                7 => first,
                _ => first.wrapping_add(8 * (d % 2048)),
            };
            ids.insert(p, i);
            oracle.entry(p).or_insert(i);
            probes.extend([p, p.wrapping_add(1), p.wrapping_sub(8)]);
        }
        for p in probes {
            assert_eq!(ids.get(&p), oracle.get(&p));
        }
        assert_eq!(ids.len(), oracle.len());
    }
}

#[test]
fn reverse_type_index_uses_the_first_non_null_registration() {
    let mut ids = super::type_index::TypeIndex::new(512);
    let base = 0x100000000;
    ids.insert(base, 7);
    ids.insert(base + 8, 8);
    ids.insert(base, 9);
    assert_eq!(ids.get(&base), Some(&7));
    assert_eq!(ids.get(&(base + 8)), Some(&8));
    assert_eq!(ids.get(&(base + 1)), None);
    assert_eq!(ids.len(), 2);
}

#[test]
fn relocation_buffer_reuses_storage_but_not_previous_fixups() {
    let a = example();
    let mut b = example();
    write(&mut b, 0x218, &[0]);
    write(&mut b, 0x4a0, &[0x4110]);
    let mut c = example();
    write(&mut c, 0x250, &[0x4120]);
    let mut invalid = example();
    write(&mut invalid, 0x218, &[23]);

    let first = Native::read_image(&a).unwrap();
    let ptr = first.relocations.as_ptr();
    let mut buffer = first.into_relocation_buffer();
    for (image, value) in [(&b, 0x4110), (&c, 0x4120), (&a, 0x4100), (&b, 0x4110)] {
        assert!(buffer.0.is_empty());
        let fresh = Native::read_image(image).unwrap();
        let reused = Native::read_image_with_buffer(image, buffer).unwrap();
        assert_eq!(reused.relocations.as_ptr(), ptr);
        assert_eq!(reused.relocations, fresh.relocations);
        assert_eq!(reused.pointer(0x4a0), Some(value));
        buffer = reused.into_relocation_buffer();
    }
    assert!(Native::read_image_with_buffer(&invalid, std::mem::take(&mut buffer)).is_err());
    assert_eq!(
        Native::read_image_with_buffer(&c, buffer)
            .unwrap()
            .pointer(0x4a0),
        Some(0x4120)
    );
}

#[test]
fn relocation_buffer_limit_applies_to_capacity_even_when_empty() {
    let image = example();
    let limit = super::RelocationBuffer::MAX_ENTRIES;
    for n in [limit, limit + 1] {
        let mut native = Native::read_image(&image).unwrap();
        native.relocations = Vec::with_capacity(n);
        let buf = native.into_relocation_buffer();
        assert_eq!(buf.0.capacity(), if n == limit { n } else { 0 });
    }
}
