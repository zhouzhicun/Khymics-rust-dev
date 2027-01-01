use super::*;
use crate::{input::Inputs, metadata::PropertyDef, model::AddressMethods};

#[test]
fn copied_float_and_constant_word_can_change_registers_and_store_order() {
    // ldr s2,[x0,#28]; movz w4,#7; str w4,[x0,#16];
    // strb wzr,[x0,#20]; str s2,[x0,#24].
    let callee = [0xbd401c02, 0x528000e4, 0xb9001004, 0x3900501f, 0xbd001802];
    let expected = transfer(&callee, 0).unwrap();
    let words = [0xbd401c43, 0x528000e5, 0x3900505f, 0xb9001045, 0xbd001843];
    assert_eq!(transfer(&words, 2), Some(expected));
    // A changed value or source address must not produce the same effect.
    let mut altered = words;
    altered[1] ^= 0x20;
    assert_ne!(transfer(&altered, 2), transfer(&callee, 0));
    altered = words;
    altered[0] ^= 0x1000;
    assert_ne!(transfer(&altered, 2), transfer(&callee, 0));
    for (i, op) in [
        (0, 0xbd401c03), // other receiver
        (1, 0x528000e2), // clobbers receiver
        (1, 0x94000008), // call
        (2, 0x3900405f), // overlaps the word
        (2, 0x3900705f), // overwrites the input
        (2, 0x39005044), // unrelated live register
        (3, 0xd5033bbf), // memory barrier
        (4, 0xbd001842), // wrong source register
        (4, 0xbd001823), // wrong destination object
    ] {
        let mut changed = words;
        changed[i] = op;
        assert_eq!(transfer(&changed, 2), None, "{i} {op:x}");
    }
    let paired = [0xbd401c43, 0x528000e5, 0x2902145f, 0xbd001843];
    assert_eq!(transfer(&paired, 2).unwrap().writes.len(), 3);
}

fn input(words: &[u32]) -> Inputs {
    let mut elf = crate::native::tests::example();
    elf[0x480..0x48b].copy_from_slice(b"Example.dll");
    let mut put = |at: usize, n: u64| elf[at..at + 8].copy_from_slice(&n.to_le_bytes());
    put(0x530, 20);
    put(0x640, 0xffff_ffff_0000_0000);
    put(0x538, 0x740);
    for i in 0..20 {
        put(0x740 + i * 8, if i == 16 { 0x800 } else { 0x810 });
    }
    put(0x808, 0x120000);
    put(0x818, 0x080001);
    put(0x400, 0x4100 + 4 * words.len() as u64);
    for (i, w) in words.iter().enumerate() {
        elf[0x100 + i * 4..0x104 + i * 4].copy_from_slice(&w.to_le_bytes());
    }
    Inputs {
        elf,
        metadata: crate::metadata::tests::fixture(31, 4),
    }
}

#[test]
fn accessor_needs_an_exact_leaf_row_and_public_nonvirtual_signature() {
    for (op, end, expected) in [
        (0xb9401000, RET, true),
        (0xb9401400, RET, false),
        (0xbd401000, RET, false),
        (0xb9401000, 0xd503201f, false),
    ] {
        let data = input(&[op, end]);
        let mut m = Model::load(&data).unwrap();
        let d = &mut m.md.types[0];
        d.generic_container = -1;
        d.byval_type = 16;
        d.property_start = 0;
        d.property_count = 1;
        d.method_start = 0;
        d.method_count = 1;
        let d = d.clone();
        m.md.properties = vec![PropertyDef {
            name: "Count".into(),
            get: 0,
            set: -1,
            attributes: 0,
            token: 0,
        }];
        let f = &mut m.md.methods[0];
        f.name = "get_Count".into();
        f.generic_container = -1;
        f.parameters.clear();
        f.return_type = 17;
        f.flags = 0x806;
        let field = Field {
            number: 0,
            ty: 17,
            width: 4,
            offset: 16,
            is_static: false,
        };
        assert_eq!(
            getter(&m, &d, field, false).as_deref(),
            expected.then_some("Count")
        );
        if !expected {
            continue;
        }
        m.md.methods[0].flags = 0x804;
        assert_eq!(getter(&m, &d, field, true).as_deref(), Some("Count"));
        assert_eq!(getter(&m, &d, field, false), None);
        for flags in [0x846, 0x844, 0x816, 0x814, 0x801, 6] {
            m.md.methods[0].flags = flags;
            assert_eq!(getter(&m, &d, field, true), None);
            assert_eq!(getter(&m, &d, field, false), None);
        }
        m.md.methods[0].flags = 0x806;
        m.md.methods[0].impl_flags = 0x20;
        assert_eq!(getter(&m, &d, field, false), None);
        m.md.methods[0].impl_flags = 0;
        m.md.properties[0].get = 1;
        assert_eq!(getter(&m, &d, field, false), None);
        m.md.properties[0].get = 0;
        m.address_map
            .insert(0x4100, AddressMethods::Shared(vec![0, 1]));
        assert_eq!(getter(&m, &d, field, false), None);
    }
}

#[test]
fn wrapper_checks_call_destinations_saved_receiver_and_field_offset() {
    let words = [
        0xa9bf57feu32,
        0xaa0003f5,
        0x9400000a,
        0xb9401aa1,
        0xaa1503e0,
        0xa8c157fe,
        0x1400000b,
    ];
    let check = |words: &[u32]| {
        let bytes = words
            .iter()
            .flat_map(|w| w.to_le_bytes())
            .collect::<Vec<_>>();
        wrapper(&bytes, 0x2000, 0x2030, 0x2044, 0xb9401801)
    };
    assert!(check(&words));
    for i in 0..words.len() {
        let mut changed = words;
        changed[i] ^= 1;
        assert!(!check(&changed));
    }
    assert!(!check(&words[..6]));
}

#[test]
fn method_getter_requires_a_unique_public_leaf_with_the_same_load() {
    for (word, flags, expected) in [
        (0xb9401000, 6, true),
        (0xb9401400, 6, false),
        (0xb9401000, 0x46, false),
        (0xb9401000, 0x16, false),
        (0xb9401000, 1, false),
    ] {
        let data = input(&[word, RET]);
        let mut m = Model::load(&data).unwrap();
        let d = &mut m.md.types[0];
        d.generic_container = -1;
        d.byval_type = 16;
        d.property_start = 0;
        d.property_count = 0;
        d.method_start = 0;
        d.method_count = 1;
        let d = d.clone();
        let f = &mut m.md.methods[0];
        f.name = "ReadValue".into();
        f.generic_container = -1;
        f.parameters.clear();
        f.return_type = 17;
        f.flags = flags;
        let field = Field {
            number: 0,
            ty: 17,
            width: 4,
            offset: 16,
            is_static: false,
        };
        assert_eq!(
            getter(&m, &d, field, false).as_deref(),
            expected.then_some("ReadValue()")
        );
        m.md.methods[0].impl_flags = 0x20;
        assert_eq!(getter(&m, &d, field, false), None);
    }
}
