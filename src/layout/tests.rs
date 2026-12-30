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
fn unregistered_array_is_opaque_but_has_known_pointer_width() {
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
    let fields = fields(&m, 6).unwrap();
    assert_eq!(fields.len(), 1);
    assert_eq!(
        (
            fields[0].number,
            fields[0].ty,
            fields[0].offset,
            fields[0].width
        ),
        (1, 2, 24, 1)
    );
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

fn collection_input() -> Inputs {
    let mut input = fixture();
    let mut put = |p: usize, x: u64| input.elf[p..p + 8].copy_from_slice(&x.to_le_bytes());
    put(0x530, 12);
    put(0x750, 0x8e0);
    put(0x758, 0x8f0);
    put(0x788, 0x0012_0000); // declaring class
    put(0x8e0, 0x790); // T[]
    put(0x8e8, 0x001d_0000);
    put(0x8f8, 0x001c_0000); // object
    input
}

fn collection(input: &Inputs) -> Model<'_> {
    let mut m = model(input, &[10, 3, 1, 9]);
    let d = &mut m.md.types[0];
    d.bitfield = 0;
    d.parent_type = 11;
    m
}

#[test]
fn closed_reference_layout_does_not_expose_unregistered_array_or_reuse_type_arguments() {
    let input = collection_input();
    let m = collection(&input);
    for (ty, member, bytes) in [(5, 3, 4), (6, 2, 1)] {
        let fs = fields(&m, ty).unwrap();
        let reads = fs
            .iter()
            .filter(|f| !f.is_static)
            .map(|f| (f.number, f.ty, f.offset, f.width))
            .collect::<Vec<_>>();
        assert_eq!(reads, [(1, 3, 24, 4), (2, member, 28, bytes)]);
        assert!(
            fs.iter()
                .any(|f| f.is_static && f.number == 3 && f.offset == 0)
        );
        assert_eq!(width(&m, m.info(ty as u32).unwrap()), Some(8));
    }
}

#[test]
fn class_layout_requires_closed_arguments_a_proven_base_and_consistent_offsets() {
    let mut input = collection_input();
    for mutate in [
        (|m: &mut Model<'_>| m.md.types[0].parent_type = -1) as fn(&mut Model<'_>),
        |m| m.md.types[0].parent_type = 5,
        |m| m.md.types[0].flags |= 0x10,
        |m| m.md.types[0].flags |= 0x20,
        |m| m.md.generic_parameters[0].owner = 3,
        |m| m.md.generic_containers[0].is_method = true,
    ] {
        let mut m = collection(&input);
        mutate(&mut m);
        assert!(fields(&m, 5).unwrap().iter().all(|f| f.is_static));
    }
    input.elf[0x6f4] = 32;
    let m = collection(&input);
    let f = fields(&m, 5).unwrap();
    assert!(f.iter().any(|f| f.offset == 32 && f.number == 1));
    assert!(!f.iter().any(|f| f.number == 2));
}

#[test]
fn stripped_nested_value_requires_real_bound_arguments_and_packing() {
    // Existing argument table 8 becomes Marker<T>; the only available
    // Marker<int> identity is replaced by a second Marker<bool> entry.
    let mut input = fixture();
    input.elf[0x848..0x850].copy_from_slice(&0x7a0u64.to_le_bytes());
    input.elf[0x8d8..0x8e0].copy_from_slice(&0x790u64.to_le_bytes());
    let mut m = model(&input, &[2, 1]);
    let size = |m: &Model<'_>, arg| {
        let mut walker = Walker::new(m);
        match walker.substitute(&m.md.types[0], &[arg], 8, 0)? {
            Resolved::Anonymous(storage) => Some(storage),
            Resolved::Type(_) => None,
        }
    };
    assert_eq!(size(&m, 3), Some(Storage { bytes: 8, align: 4 }));
    assert_eq!(size(&m, 1), None); // an unbound argument has no layout
    m.md.types[0].bitfield |= 2 << 6;
    assert_eq!(size(&m, 3), Some(Storage { bytes: 6, align: 2 }));
    m.md.types[0].flags |= 0x10;
    assert_eq!(size(&m, 3), None);
}

#[test]
fn missing_array_identity_does_not_mask_invalid_owner_or_depth() {
    let input = collection_input();
    let mut m = model(&input, &[10, 3]);
    assert!(fields(&m, 5).is_some());
    m.md.generic_parameters[0].owner = 9;
    assert!(fields(&m, 6).is_none());
    let m = model(&input, &[10, 3]);
    let mut w = Walker::new(&m);
    assert!(w.substitute(&m.md.types[0], &[2], 10, 16).is_none());
    w.remaining = 0;
    assert!(w.substitute(&m.md.types[0], &[2], 10, 0).is_none());
}

#[test]
fn open_reference_has_invariant_storage_only_when_measuring() {
    let mut input = collection_input();
    input.elf[0x788..0x790].copy_from_slice(&0x8011_0000u64.to_le_bytes());
    // 8 is Marker<T>, where T is a variable in the enclosing state machine.
    input.elf[0x8d8..0x8e0].copy_from_slice(&0x790u64.to_le_bytes());
    let m = model(&input, &[10, 3]); // T[] and int
    assert_eq!(width(&m, m.info(8).unwrap()), Some(16));
    assert!(fields(&m, 8).is_none()); // unknown element identity remains unavailable
    let m = model(&input, &[1, 3]); // T itself may have any width
    assert_eq!(width(&m, m.info(8).unwrap()), None);
}

#[test]
fn unregistered_reference_argument_preserves_a_wrapper_storage_only() {
    let mut input = collection_input();
    input.elf[0x788..0x790].copy_from_slice(&0x8011_0000u64.to_le_bytes());
    // Marker<T[]> itself and bool[] both lack a closed registration.
    input.elf[0x8d8..0x8e0].copy_from_slice(&0x8e0u64.to_le_bytes());
    let m = model(&input, &[2, 1]);
    let measured = Walker::new(&m).substitute(&m.md.types[0], &[2], 8, 0);
    assert!(matches!(
        measured,
        Some(Resolved::Anonymous(Storage {
            bytes: 16,
            align: 8
        }))
    ));
}

fn ref_layout_fixture() -> Inputs {
    let mut input = fixture();
    for (i, bits) in [(0, 0x0012u64), (4, 0x001c), (9, 0x0012)] {
        input.elf[0x788 + i * 16..0x790 + i * 16].copy_from_slice(&(bits << 16).to_le_bytes());
    }
    input.elf[0x550..0x558].copy_from_slice(&2u64.to_le_bytes());
    input.elf[0x560..0x568].copy_from_slice(&2u64.to_le_bytes());
    input.elf[0x568..0x570].copy_from_slice(&0x8e0u64.to_le_bytes());
    input.elf[0x8e0..0x8e8].copy_from_slice(&0x6e0u64.to_le_bytes());
    input.elf[0x8e8..0x8f0].copy_from_slice(&0x6e0u64.to_le_bytes());
    input.elf[0x810..0x818].copy_from_slice(&1u64.to_le_bytes());
    input
}
fn generic_class(input: &Inputs) -> Model<'_> {
    let mut m = model(input, &[1, 3]);
    let d = &mut m.md.types[0];
    d.bitfield = 0;
    d.flags = 1;
    d.parent_type = 4;
    let mut constraint = d.clone();
    constraint.name = "Entity".into();
    constraint.generic_container = -1;
    constraint.byval_type = 9;
    m.md.types.push(constraint);
    m.md.generic_constraints = vec![9];
    m.md.generic_parameters[0].constraint_count = 1;
    m
}

#[test]
fn class_layout_requires_proven_reference_constraints() {
    let input = ref_layout_fixture();
    let mut m = generic_class(&input);
    let query = |m: &Model<'_>, offset| {
        generic_reference_field(m, 0, offset).map(|f| (f.number, f.ty, f.width))
    };
    assert_eq!(query(&m, 24), Some((1, 3, 4)));
    assert_eq!(query(&m, 16), None);
    assert_eq!(query(&m, 28), None);
    m.md.types[1].flags |= 0x20; // interfaces can also be implemented by structs
    assert_eq!(query(&m, 24), None);
    m.md.generic_parameters[0].flags = 4;
    assert_eq!(query(&m, 24), Some((1, 3, 4)));
    m.md.generic_parameters[0].owner = 1;
    assert_eq!(query(&m, 24), None);
    m.md.generic_parameters[0].owner = 0;
    m.md.generic_parameters[0].flags = 0;
    m.md.types[1].flags = 1;
    m.md.types[1].namespace = "System".into();
    m.md.types[1].name = "ValueType".into();
    assert_eq!(query(&m, 24), None);
    m.md.generic_parameters[0].constraint_count = 0;
    assert_eq!(query(&m, 24), None);
    m.md.generic_parameters[0].flags = 4;
    m.md.types[0].parent_type = 9;
    assert_eq!(query(&m, 24), None);
    m.md.types[0].parent_type = 4;
    m.md.types[0].flags |= 0x10;
    assert_eq!(query(&m, 24), None);
}

#[test]
fn class_layout_validates_offsets_and_ignores_static_fields() {
    let mut input = ref_layout_fixture();
    input.elf[0x6f4..0x6f8].copy_from_slice(&32u32.to_le_bytes());
    let m = generic_class(&input);
    assert!(generic_reference_field(&m, 0, 24).is_none());
    input.elf[0x6f4..0x6f8].copy_from_slice(&0u32.to_le_bytes());
    input.elf[0x798..0x79a].copy_from_slice(&0x10u16.to_le_bytes());
    let m = generic_class(&input);
    assert_eq!(generic_reference_field(&m, 0, 16).unwrap().number, 1);
}
