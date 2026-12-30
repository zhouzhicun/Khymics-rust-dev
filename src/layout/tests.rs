use super::*;
use crate::{
    input::Inputs,
    metadata::{FieldDef, GenericContainer, GenericParameter},
};

// A synthetic ELF with one generic definition, Marker<T> { bool b; T x; },
// several closed instantiations, and no usable definition-level offsets.
fn fixture() -> Inputs {
    let mut elf = crate::native::tests::example();
    elf[0x480..0x48b].copy_from_slice(b"Example.dll");
    let mut put = |at: usize, x: u64| elf[at..at + 8].copy_from_slice(&x.to_le_bytes());
    put(0x530, 10);
    put(0x538, 0x700);
    put(0x6f0, 0);
    let types = [
        (0, 0x8011_0000),     // 0: Marker<T> definition
        (0, 0x0013_0003),     // 1: type variable
        (0, 0x0002_0000),     // 2: bool
        (0, 0x0008_0000),     // 3: int
        (0x790, 0x000f_0000), // 4: T*
        (0x820, 0x8015_0000), // 5: Marker<int>
        (0x850, 0x8015_0000), // 6: Marker<bool>
        (0x880, 0x8015_0000), // 7: Marker<Marker<int>>
        (0x8b0, 0x8015_0000), // 8: recursive instantiation
        (0, 0x0008_0010),     // 9: static int
    ];
    for i in 0..types.len() {
        put(0x700 + i * 8, 0x780 + 16 * i as u64);
    }
    for (i, (data, flags)) in types.into_iter().enumerate() {
        put(0x780 + 16 * i, data);
        put(0x788 + 16 * i, flags);
    }
    for (i, argument) in [3, 2, 5, 8].into_iter().enumerate() {
        let at = 0x820 + i * 0x30;
        put(at, 0x780);
        put(at + 8, at as u64 + 0x18);
        put(at + 0x18, 1);
        put(at + 0x20, at as u64 + 0x28);
        put(at + 0x28, 0x780 + argument * 16);
    }
    Inputs {
        elf,
        metadata: crate::metadata::tests::fixture(31, 4),
    }
}

fn model<'a>(input: &'a Inputs, types: &[i32]) -> Model<'a> {
    let mut m = Model::load(input).unwrap();
    let d = &mut m.md.types[0];
    d.bitfield = 1;
    d.generic_container = 0;
    d.field_count = types.len() as u32;
    d.byval_type = 0;
    m.md.generic_containers = vec![GenericContainer {
        owner: 0,
        is_method: false,
        parameter_start: 0,
        parameter_count: 1,
    }];
    m.md.generic_parameters = vec![GenericParameter {
        owner: 0,
        name: String::from("T"),
        constraint_start: 0,
        constraint_count: 0,
        number: 0,
        flags: 0,
    }];
    m.md.fields = types
        .iter()
        .map(|&type_index| FieldDef {
            name: String::new(),
            type_index,
            token: 0,
        })
        .collect();
    m
}

#[test]
fn closed_fields_and_widths_do_not_alias_the_definition_or_each_other() {
    let input = fixture();
    let m = model(&input, &[2, 9, 1]);
    for (ty, arg, offset, bytes, size) in [(5, 3, 20, 4, 8), (6, 2, 17, 1, 2), (7, 5, 20, 8, 12)] {
        let f = fields(&m, ty).unwrap();
        assert_eq!(f.len(), 2);
        assert_eq!((f[1].ty, f[1].offset, f[1].width), (arg, offset, bytes));
        assert!(std::ptr::eq(f, fields(&m, ty).unwrap()));
        assert_eq!(width(&m, m.info(ty as u32).unwrap()), Some(size));
    }
    assert!(fields(&m, 0).is_none());
    assert!(fields(&m, 8).is_none());
}

#[test]
fn open_pointer_has_invariant_storage_and_tail_padding() {
    let input = fixture();
    let m = model(&input, &[4, 3]);
    let f = fields(&m, 0).unwrap();
    assert_eq!((f[0].offset, f[0].width, f[1].offset), (16, 8, 24));
    assert_eq!(width(&m, m.info(0).unwrap()), Some(16));
}

#[test]
fn packing_owner_and_registered_offsets_constrain_inference() {
    let mut input = fixture();
    let mut m = model(&input, &[2, 1]);
    m.md.types[0].bitfield |= 2 << 6; // pack(2)
    assert_eq!(fields(&m, 5).unwrap()[1].offset, 18);
    assert_eq!(width(&m, m.info(5).unwrap()), Some(6));
    let mut m = model(&input, &[2, 1]);
    m.md.generic_parameters[0].owner = 7;
    assert!(fields(&m, 5).is_none());
    let mut m = model(&input, &[2, 1]);
    m.md.types[0].flags |= 0x10;
    assert!(fields(&m, 5).is_none());
    input.elf[0x6f4] = 24;
    assert!(fields(&model(&input, &[2, 1]), 5).is_none());
}

#[test]
fn enum_width_requires_a_unique_integral_instance_field() {
    let input = fixture();
    for (types, expected) in [
        (&[3, 9][..], Some(4)),
        (&[3, 3], None),
        (&[4], None),
        (&[], None),
    ] {
        let mut m = model(&input, types);
        m.md.types[0].bitfield = 3;
        m.md.types[0].generic_container = -1;
        assert_eq!(width(&m, m.info(0).unwrap()), expected);
    }
}

#[test]
fn nested_array_uses_the_registered_closed_type_or_fails() {
    let mut input = fixture();
    let mut put = |at: usize, x: u64| input.elf[at..at + 8].copy_from_slice(&x.to_le_bytes());
    put(0x530, 12);
    put(0x750, 0x8e0);
    put(0x758, 0x8f0);
    put(0x8e0, 0x790); // T[]
    put(0x8e8, 0x1d0000);
    put(0x8f0, 0x7b0); // int[]
    put(0x8f8, 0x1d0000);
    let m = model(&input, &[10, 1]);
    let f = fields(&m, 5).unwrap();
    assert_eq!((f[0].ty, f[0].width, f[1].offset), (11, 8, 24));
    assert!(fields(&m, 6).is_none()); // no bool[] runtime identity
}

#[test]
fn generic_reference_preserves_registered_fields_and_parent_traversal() {
    let mut input = fixture();
    input.elf[0x6f4] = 24;
    let mut m = model(&input, &[1, 3]);
    m.md.types[0].bitfield = 0;
    let f = fields(&m, 5).unwrap();
    assert_eq!(f.len(), 1);
    assert_eq!((f[0].ty, f[0].offset, f[0].width), (3, 24, 4));

    let mut m = model(&input, &[]);
    m.md.types[0].bitfield = 0;
    assert!(fields(&m, 5).unwrap().is_empty());
}
