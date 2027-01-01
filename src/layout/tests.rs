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
            name: Default::default(),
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
fn constructed_groups_are_lazy_and_keep_the_first_registered_identity() {
    let mut input = fixture();
    let mut put = |at: usize, x: u64| input.elf[at..at + 8].copy_from_slice(&x.to_le_bytes());
    put(0x8d8, 0x7b0); // 8 is a separate registration of Marker<int> (5)
    put(0x810, 0x7b0); // 9 is int[], with the very same argument ID
    put(0x818, 0x001d_0000);
    put(0x530, 11);
    put(0x750, 0x7d0); // 10 aliases the original Marker<int> pointer
    let m = model(&input, &[]);
    assert_eq!(constructed_type(&m, Some(0), &[3]), Some(5));
    let groups = &m.constructed_types.get().unwrap().by_definition;
    assert!(groups[&Some(0)].by_arguments.get().is_some());
    assert!(groups[&None].by_arguments.get().is_none());
    assert_eq!(constructed_type(&m, None, &[3]), Some(9));
    assert_eq!(constructed_type(&m, Some(0), &[3, 3]), None);
    assert_eq!(constructed_type(&m, Some(0), &[5]), Some(7));
    assert_eq!(constructed_type(&m, Some(1), &[3]), None);
}

#[test]
fn constructed_index_excludes_byrefs_bad_arguments_and_unrelated_arrays() {
    let mut input = fixture();
    let mut put = |at: usize, x: u64| input.elf[at..at + 8].copy_from_slice(&x.to_le_bytes());
    put(0x7d8, 0xa015_0000); // byref Marker<int>
    put(0x878, 0); // null element of Marker<bool>
    put(0x810, 0x7b0);
    put(0x818, 0x0014_0000); // multidimensional array, not SZARRAY
    let m = model(&input, &[]);
    assert!(m.info(5).unwrap().by_ref);
    assert_eq!(constructed_type(&m, Some(0), &[3]), None);
    assert_eq!(constructed_type(&m, Some(0), &[2]), None);
    assert_eq!(constructed_type(&m, None, &[3]), None);
    // Indexing a recursive registration does not recurse through layout.
    assert_eq!(constructed_type(&m, Some(0), &[8]), Some(8));
    assert!(!closed_element(&m, m.info(8).unwrap()));
}

#[test]
fn parallel_constructed_queries_share_an_index_per_model() {
    let input = collection_input();
    let m = collection(&input);
    std::thread::scope(|scope| {
        for _ in 0..3 {
            scope.spawn(|| assert_eq!(constructed_type(&m, Some(0), &[2]), Some(6)));
            scope.spawn(|| assert_eq!(constructed_type(&m, None, &[1]), Some(10)));
            scope.spawn(|| assert_eq!(constructed_type(&m, Some(0), &[8]), Some(8)));
        }
    });
    let other = fixture();
    let other = model(&other, &[]);
    assert_eq!(constructed_type(&other, None, &[1]), None);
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
fn one_word_struct_uses_the_original_signature_and_one_integer_register() {
    let mut input = fixture();
    // Two integers at boxed offsets 16 and 20.
    input.elf[0x6e0..0x6e4].copy_from_slice(&24u32.to_le_bytes());
    input.elf[0x6f0..0x6f8].copy_from_slice(&0x0000_0014_0000_0010u64.to_le_bytes());
    fn build(data: &Inputs) -> Model<'_> {
        let mut m = model(data, &[3, 3]);
        m.md.types[0].generic_container = -1;
        m
    }
    let m = build(&input);
    let mut f = m.md.methods[0].owned_signature();
    f.name = "Map".into();
    f.flags = 64;
    f.generic_container = -1;
    f.return_type = 3;
    f.parameters[0].type_index = 0;
    assert!(crate::specialize::register_call(&m, &f));
    assert_eq!(m.param_mask(&f), 0b11);
    assert_eq!(m.result_mask(&f), 1);
    let mut explicit = build(&input);
    explicit.md.types[0].flags |= 0x10;
    assert!(!crate::specialize::register_call(&explicit, &f));
    f.parameters = vec![f.parameters[0].clone(); 7];
    assert!(!crate::specialize::register_call(&m, &f));
    f.parameters.truncate(1);
    f.return_type = 0;
    assert!(!crate::specialize::register_call(&m, &f)); // packed result
    f.return_type = 3;
    input.elf[0x6e0] = 32;
    assert!(!crate::specialize::register_call(&build(&input), &f));
    input.elf[0x6e0] = 24;
    input.elf[0x6f4] = 16;
    assert!(!crate::specialize::register_call(&build(&input), &f));
}

#[test]
fn one_word_generic_requires_non_float_evidence_and_closed_ownership() {
    let mut input = fixture();
    let accepts = |m: &Model<'_>, ty| {
        let mut f = m.md.methods[0].clone();
        f.name = "Create".into();
        f.generic_container = -1;
        f.parameters[0].type_index = ty;
        f.return_type = 3;
        crate::specialize::register_call(m, &f)
    };
    let build = |data| {
        let mut m = model(data, &[2, 1]);
        m.md.types[0].flags = 8;
        m
    };
    let m = build(&input);
    assert!(accepts(&m, 5)); // bool + int (eight bytes including padding)
    assert!(accepts(&m, 6)); // bool + bool
    assert!(!accepts(&m, 0)); // open
    // Twelve bytes are no longer forced through one register. The
    // recursive instantiation below still has no provable layout.
    assert!(single_gpr_fields(&m, m.info(7).unwrap()).is_none());
    assert_eq!(m.pair_size(7), Some(12));
    assert!(accepts(&m, 7));
    assert!(!accepts(&m, 8)); // recursive
    let mut invalid = build(&input);
    invalid.md.generic_parameters[0].owner = 1;
    assert!(!accepts(&invalid, 5));

    // T is float. The definition alone does not prove the HFA lane,
    // and a four-byte size does not prove a general register.
    input.elf[0x7b8..0x7c0].copy_from_slice(&0x000c_0000u64.to_le_bytes());
    let mut m = model(&input, &[1]);
    m.md.types[0].flags = 8;
    assert_eq!(width(&m, m.info(5).unwrap()), Some(4));
    assert_eq!(m.hfa(5), None);
    assert!(!accepts(&m, 5));
}

#[test]
fn narrow_wrapper_cannot_certify_a_second_open_argument_or_wide_value() {
    let mut data = fixture();
    // Marker<...> with the verified layout of a single reference.
    data.elf[0x7b8..0x7c0].copy_from_slice(&0x001c_0000u64.to_le_bytes());
    data.elf[0x530] = 11;
    data.elf[0x750..0x758].copy_from_slice(&0x8e0u64.to_le_bytes());
    data.elf[0x8e0..0x8e8].copy_from_slice(&0x790u64.to_le_bytes());
    data.elf[0x8e8..0x8f0].copy_from_slice(&0x1d0000u64.to_le_bytes());
    let mut m = model(&data, &[1]);
    m.md.types[0].flags = 8;
    let mut f = m.md.methods[0].clone();
    f.name = "Wrap".into();
    f.generic_container = -1;
    f.return_type = 5;
    f.parameters[0].type_index = 3;
    assert!(crate::specialize::register_call(&m, &f));
    f.parameters[0].type_index = 10; // open T[]
    assert!(!crate::specialize::register_call(&m, &f));
    f.parameters[0].type_index = 3;
    for n in [2, 3] {
        let mut m = model(&data, &vec![1; n]);
        m.md.types[0].flags = 8;
        assert_eq!(width(&m, m.info(5).unwrap()), Some((n * 8) as i64));
        assert_eq!(m.pair_size(5), (n == 2).then_some(16));
        assert_eq!(crate::specialize::register_call(&m, &f), n == 2);
        assert_eq!(m.result_mask(&f), if n == 2 { 3 } else { 1 });
        assert!(single_gpr_fields(&m, m.info(5).unwrap()).is_none());
    }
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
fn reference_assignment_checks_the_implemented_interface_argument() {
    // Entity<T> implements Marker<T>. Index 7 is Entity<int>, index 8
    // carries the open interface from the implementing class.
    let mut input = ref_layout_fixture();
    for (at, addr) in [(0x880, 0x810u64), (0x8a8, 0x7b0), (0x8d8, 0x790)] {
        input.elf[at..at + 8].copy_from_slice(&addr.to_le_bytes());
    }
    let mut m = generic_class(&input);
    m.md.types[0].flags |= 0x20;
    m.md.types[1].generic_container = 1;
    m.md.types[1].interface_start = 0;
    m.md.types[1].interface_count = 1;
    m.md.interfaces = vec![8];
    m.md.generic_containers.push(GenericContainer {
        owner: 1,
        ..m.md.generic_containers[0].clone()
    });
    m.md.generic_containers[0].parameter_start = 1;
    m.md.generic_parameters
        .push(m.md.generic_parameters[0].clone());
    m.md.generic_parameters[0].owner = 1;
    m.md.generic_parameters[0].constraint_count = 0;
    let src = m.info(7).unwrap();
    let target = m.info(5).unwrap();
    assert!(reference_store(&m, src, src));
    assert!(reference_store(&m, src, target));
    assert!(!reference_store(&m, src, m.info(6).unwrap()));
    assert!(m.constructed_types.get().is_none());
    m.md.generic_parameters[0].owner = 0;
    assert!(!reference_store(&m, src, target));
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

#[test]
fn context_recovers_argument_identity_without_fabricating_an_interface_index() {
    let mut input = fixture();
    let mut put = |at: usize, v: u64| input.elf[at..at + 8].copy_from_slice(&v.to_le_bytes());
    // A class-only MethodSpec with an int argument. The module supplies
    // one RGCTX class entry for the open interface expression Marker<T>.
    put(0x418, 0x280);
    put(0x280, 0x480);
    put(0x288, 2);
    put(0x290, 0x4a0);
    put(0x2c0, 1);
    put(0x2c8, 0x4b0);
    put(0x2d0, 1);
    put(0x2d8, 0x4c0);
    put(0x4b0, 0x02000001);
    put(0x4b8, 1);
    put(0x4c0, 2);
    put(0x4c8, 0x4d0);
    put(0x4d0, 8);
    put(0x600, 0x4e0);
    put(0x4e0, 1);
    put(0x4e8, 0x4f0);
    put(0x4f0, 0x7b0);
    put(0x640, 0);
    put(0x648, 0xffff_ffff);
    put(0x788, 0x00120000);
    put(0x8d8, 0x790);
    put(0x848, 0x7a0); // no registered Marker<int>
    let mut m = model(&input, &[]);
    m.md.types[0].flags = 0x20;
    m.md.types[0].token = 0x02000001;
    m.md.types[0].bitfield = 0;
    m.md.methods[0].generic_container = -1;
    m.md.methods[0].return_type = 1;
    m.md.methods[0].parameters.clear();
    let ctx = context_type(&m, 0, 0).unwrap();
    assert_eq!(ctx.declaration, 8);
    assert_eq!(ctx.arguments, vec![3]);
    assert_eq!(constructed_type(&m, Some(0), &[3]), None);
    let signature = crate::specialize::class_call(&m, ctx.declaration, 0, &ctx.arguments).unwrap();
    assert_eq!(signature.return_type, 3);
    assert!(context_type(&m, 0, 1).is_none());
    m.md.generic_parameters[0].owner = 1;
    assert!(context_type(&m, 0, 0).is_none());
    m.md.generic_parameters[0].owner = 0;
    m.md.types[0].flags = 0;
    assert!(context_type(&m, 0, 0).is_none());
}

#[test]
fn pair_argument_bounds_keep_hidden_method_info_and_derived_words_visible() {
    use crate::{
        graph::Graph,
        infer::Analysis,
        model::AddressMethods,
        stack::{Action, Plan},
    };
    let input = fixture();
    let mut m = model(&input, &[2, 1]);
    m.md.types[0].flags = 8;
    assert_eq!(m.pair_size(7), Some(12));
    let callee = 0x1028;
    m.address_map.insert(callee, AddressMethods::Single(0));
    let run = |m: &Model<'_>, call: u32, ptr: u32| {
        let mut a = Analysis::default();
        a.calls.insert(0x1008, 0);
        let words = [
            0xd10083ff, 0xf90003e0, call, 0xf94003e1, 0x910083ff, 0xd65f03c0,
        ];
        let mut bytes = words
            .into_iter()
            .flat_map(u32::to_le_bytes)
            .collect::<Vec<_>>();
        if ptr != 0 {
            bytes.splice(4..4, ptr.to_le_bytes());
            a.calls.insert(0x100c, 0);
        }
        let g = Graph::build(0x1000, &bytes, |t| m.call_mask(t), 0).unwrap();
        Plan::build(&g, |t| m.outgoing_stack(t), Some((m, &a)))
            .action(if ptr == 0 { 0x100c } else { 0x1010 }, 0)
    };
    for receiver in [false, true] {
        for prefix in 0..=8 {
            let f = &mut m.md.methods[0];
            f.flags = if receiver { 0 } else { 16 };
            f.generic_container = -1;
            f.return_type = 3;
            f.parameters[0].type_index = 3;
            f.parameters = vec![f.parameters[0].clone(); prefix + 1];
            f.parameters[prefix].type_index = 7;
            let expected = prefix + usize::from(receiver) + 2 < 8;
            assert_eq!(m.outgoing_stack(callee), expected.then_some(0));
            assert_eq!(
                crate::specialize::register_call(&m, &m.md.methods[0]),
                expected
            );
            assert_eq!(
                run(&m, 0x94000008, 0),
                if expected {
                    Action::Load(0)
                } else {
                    Action::Keep
                }
            );
            // An indirect pair call is outside the scalar-only refinement.
            assert_eq!(run(&m, 0xd63f0120, 0), Action::Keep);
        }
    }
    let f = &mut m.md.methods[0];
    f.flags = 16;
    f.parameters.truncate(1);
    f.parameters[0].type_index = 7;
    // A derived second word is still an escape even without a separate
    // formal at X1. The shifted BL keeps the same target address.
    assert_eq!(run(&m, 0x94000007, 0x910003e1), Action::Keep);
    m.md.methods[0].return_type = 7;
    assert_eq!(run(&m, 0x94000007, 0x910003e8), Action::Keep);
}

fn pair_model(data: &Inputs) -> Model<'_> {
    let mut m = model(data, &[2, 1]);
    m.md.types[0].flags = 8;
    let f = &mut m.md.methods[0];
    f.name = "Relay".into();
    f.flags = 16;
    f.generic_container = -1;
    f.parameters[0].type_index = 7;
    f.parameters[0].name = "arg".into();
    f.return_type = 7;
    m.address_map
        .insert(0x1100, crate::model::AddressMethods::Single(0));
    m
}

fn pair_source(m: &Model<'_>, words: &[u32]) -> String {
    let bytes = words
        .iter()
        .copied()
        .flat_map(u32::to_le_bytes)
        .collect::<Vec<_>>();
    let g = crate::graph::Graph::build(0x1000, &bytes, |addr| m.call_mask(addr), m.return_mask(0))
        .unwrap();
    let facts = crate::usage::Facts::default();
    let a = crate::infer::Analysis::new(&g, m, 0, &facts);
    crate::emit::render(m, &g, 0, facts, a).unwrap().0
}

#[test]
fn dual_word_forwarding_requires_identity_order_and_all_meaningful_bytes() {
    let data = fixture();
    let m = pair_model(&data);
    assert_eq!(m.param_mask(&m.md.methods[0]), 3);
    assert_eq!(m.return_mask(0), 3);
    for (ops, whole) in [
        (&[0xd503201f][..], true),
        (&[0xaa0103e9, 0xaa0903e1], true), // preserve high via x9
        (&[0x2a0103e1], true),             // a 12-byte record may clear bits 96..127
        (&[0x2a0003e0], false),            // low half truncated
        (&[0x92403c21], false),            // and x1,x1,#0xffff
        (&[0xaa0003e1], false),            // duplicate low half
        (&[0xaa0003e9, 0xaa0103e0, 0xaa0903e1], false), // reversed
    ] {
        let mut words = ops.to_vec();
        words.push(0xd65f03c0);
        let text = pair_source(&m, &words);
        assert_eq!(text.contains("return arg;"), whole, "{text}");
        assert_eq!(text.contains("Native.FromWords<"), !whole, "{text}");
    }
}

#[test]
fn a_pair_result_is_evaluated_once_and_a_different_call_cannot_supply_its_high_word() {
    let data = fixture();
    let m = pair_model(&data);
    let text = pair_source(&m, &[0x94000040, 0xd65f03c0]);
    assert!(text.contains("return __result_1000;"), "{text}");
    assert_eq!(text.matches(".Relay(arg)").count(), 1, "{text}");
    assert!(!text.contains("Native."), "{text}");
    let text = pair_source(
        &m,
        &[0x94000040, 0xaa0103f3, 0x9400003e, 0xaa1303e1, 0xd65f03c0],
    );
    assert!(
        text.contains("Native.FromWords<")
            && text.contains("Native.StructWord(__result_1000, 1)")
            && text.contains("Native.StructWord(__result_1008, 0)"),
        "{text}"
    );
    assert!(!text.contains("Native.After("), "{text}");
}

#[test]
fn a_value_type_receiver_is_one_pointer_even_for_a_two_register_record() {
    let data = fixture();
    let mut m = pair_model(&data);
    let f = &mut m.md.methods[0];
    f.flags = 0;
    m.md.types[0].byval_type = 7;
    assert_eq!(m.param_mask(&m.md.methods[0]), 7);
    let text = pair_source(&m, &[0x94000040, 0xd65f03c0]);
    assert!(
        text.contains("this.Relay(arg)") && text.contains("return __result_1000;"),
        "{text}"
    );
}

#[test]
fn whole_pair_stack_access_requires_both_halves_in_order_and_no_other_use() {
    let mut data = fixture();
    data.elf[0x7b8..0x7c0].copy_from_slice(&0x000b_0000u64.to_le_bytes());
    let mut m = pair_model(&data);
    m.md.methods[0].parameters[0].type_index = 5;
    m.md.methods[0].return_type = 5;
    assert_eq!(m.pair_size(5), Some(16));
    let text = pair_source(&m, &[0xa9078440, 0xd65f03c0]);
    assert!(
        text.contains("Native.StorePair64(") && text.contains(", 120, arg);"),
        "{text}"
    );
    for stp in [0xa9000041, 0xa9000040, 0xa9810440] {
        let text = pair_source(&m, &[stp, 0xd65f03c0]);
        assert!(!text.contains("StorePair64"), "{text}");
    }
    let text = pair_source(&m, &[0xd10043ff, 0xa90007e0, 0x910043ff, 0xd65f03c0]);
    assert!(text.contains("Native.StackWrite16(-16, arg)"), "{text}");
    let text = pair_source(&m, &[0xd10043ff, 0xa90003e1, 0x910043ff, 0xd65f03c0]);
    assert!(!text.contains("StackWrite16"), "{text}");
    let text = pair_source(
        &m,
        &[0xd10043ff, 0xa94007e0, 0x9400003e, 0x910043ff, 0xd65f03c0],
    );
    assert_eq!(text.matches("Native.StackRead16<").count(), 1, "{text}");
    let text = pair_source(
        &m,
        &[0xd10043ff, 0xa94007e0, 0x2a0103e1, 0x910043ff, 0xd65f03c0],
    );
    assert!(
        text.contains("Native.FromWords<") && !text.contains("StackRead16"),
        "{text}"
    );
}

#[test]
fn a_scalar_tail_cannot_supply_both_halves_of_a_record() {
    let data = fixture();
    let mut m = pair_model(&data);
    let mut target = m.md.methods[0].clone();
    target.return_type = 3;
    let id = m.md.methods.len();
    m.md.methods.push(target);
    m.address_map
        .insert(0x1100, crate::model::AddressMethods::Single(id));
    let text = pair_source(&m, &[0x14000040]);
    assert!(text.contains("return Native.Tail("), "{text}");
}

#[test]
fn join_only_coalesces_matching_pair_or_all_zero_predecessors() {
    let data = fixture();
    let m = pair_model(&data);
    // cbz x2,default; bl Relay; and x1,x1,#0xffffffff; b done
    // default: mov x0,xzr; mov x1,xzr; done: ret
    let mut words = [
        0xb4000082, 0x9400003f, 0x92407c21, 0x14000003, 0xaa1f03e0, 0xaa1f03e1, 0xd65f03c0,
    ];
    let text = pair_source(&m, &words);
    assert!(
        text.contains("default(")
            && text.contains("dynamic __x0_")
            && !text.contains("dynamic __x1_")
            && !text.contains("Native.FromWords"),
        "{text}"
    );
    for (idx, op) in [(5, 0xd2800021), (2, 0xaa0003e1), (2, 0x92403c21)] {
        let prev = words[idx];
        words[idx] = op;
        let text = pair_source(&m, &words);
        assert!(
            text.contains("Native.FromWords") && text.contains("dynamic __x1_"),
            "{text}"
        );
        words[idx] = prev;
    }
}

fn access_source(m: &mut Model<'_>, parameter: i32, words: &[u32]) -> String {
    let method = &mut m.md.methods[0];
    method.flags |= 16;
    method.parameters[0].type_index = parameter;
    method.return_type = 3;
    let bytes = words
        .iter()
        .copied()
        .flat_map(u32::to_le_bytes)
        .collect::<Vec<_>>();
    let g = crate::graph::Graph::build(0x2000, &bytes, |_| 0, 1).unwrap();
    let facts = crate::usage::analyze(&g, m);
    let analysis = crate::infer::Analysis::new(&g, m, 0, &facts);
    crate::emit::render(m, &g, 0, facts, analysis).unwrap().0
}

#[test]
fn array_load_preserves_closed_arguments_not_definition_or_struct_address() {
    let mut input = collection_input();
    input.elf[0x8e0..0x8e8].copy_from_slice(&0x7d0u64.to_le_bytes()); // Marker<int>[]
    let mut m = model(&input, &[1]);
    m.md.types[0].bitfield = 0;
    m.md.types[0].parent_type = 11;
    m.md.fields[0].name = "payload".into();
    let elem = m.info(5).unwrap();
    assert_eq!(array_element(&m, 0x7d0, elem), Some(5));
    assert_eq!(array_element(&m, 0x7d1, elem), None);
    let src = access_source(&mut m, 10, &[0xf9401008, 0xb9401100, 0xd65f03c0]);
    assert!(
        src.contains("[0]") && src.contains(".payload") && !src.contains("Native.ldr"),
        "{src}"
    );
    m.md.types[0].bitfield = 1;
    assert_eq!(array_element(&m, 0x7d0, elem), None);
    m.md.types[0].bitfield = 0;
    m.md.generic_containers[0].is_method = true;
    assert_eq!(array_element(&m, 0x7d0, elem), None);
}

#[test]
fn ordinary_memory_requires_a_proven_generic_prefix_and_matching_width() {
    let input = ref_layout_fixture();
    let mut m = generic_class(&input);
    m.md.fields[1].name = "count".into();
    let load = |m: &mut Model<'_>, word| access_source(m, 0, &[word, 0xd65f03c0]);
    assert!(load(&mut m, 0xb9401800).contains(".count"));
    assert!(!load(&mut m, 0xf9400c00).contains(".count")); // 8 bytes, field is 4
    m.md.generic_parameters[0].constraint_count = 0;
    assert!(!load(&mut m, 0xb9401800).contains(".count"));
}

fn holder(input: &Inputs) -> Model<'_> {
    // Marker<T> { bool valid; T number; }, Holder { Marker<int> record; }
    let mut m = model(input, &[2, 1, 5]);
    m.md.types[0].flags = 8;
    m.md.types[0].field_count = 2;
    m.md.fields[1].name = "number".into();
    m.md.fields[2].name = "record".into();
    let mut holder = m.md.types[0].clone();
    holder.name = "Holder".into();
    holder.byval_type = 9;
    holder.bitfield = 0;
    holder.generic_container = -1;
    holder.field_start = 2;
    holder.field_count = 1;
    holder.parent_type = 4;
    m.md.types.push(holder);
    m.fields.push(Default::default());
    m
}

#[test]
fn embedded_generic_member_keeps_object_storage_and_rejects_nonexact_paths() {
    let mut input = ref_layout_fixture();
    input.elf[0x788..0x790].copy_from_slice(&0x8011_0000u64.to_le_bytes());
    input.elf[0x6e0..0x6e8].copy_from_slice(&16u64.to_le_bytes());
    let mut m = holder(&input);
    let path = ".record.number";
    let read = [0xb9401400, 0xd65f03c0]; // ldr w0,[x0,#20]
    let write = [0xb900141f, 0xd65f03c0]; // str wzr,[x0,#20]
    for words in [read, write] {
        let src = access_source(&mut m, 9, &words);
        assert!(src.contains(path), "{src}");
    }
    for op in [0x79402800, 0xb9401000, 0xbd401400] {
        // partial, padding, wrong register bank
        assert!(!access_source(&mut m, 9, &[op, 0xd65f03c0]).contains(path));
    }
    m.md.types[0].flags |= 0x10;
    assert!(!access_source(&mut m, 9, &read).contains(path));
    input.elf[0x7d8] |= 0x20; // readonly record
    let mut m = holder(&input);
    assert!(access_source(&mut m, 9, &read).contains(path));
    assert!(!access_source(&mut m, 9, &write).contains(path));
}

#[test]
fn indexed_generic_member_checks_instantiation_alignment_and_mutability() {
    let mut input = ref_layout_fixture();
    input.elf[0x788..0x790].copy_from_slice(&0x8011_0000u64.to_le_bytes());
    input.elf[0x6e0..0x6e8].copy_from_slice(&16u64.to_le_bytes());
    let mut m = holder(&input);
    let load = [0x528000a8, 0xb8685800, 0xd65f03c0]; // #5, UXTW #2
    let store = [0x52800288, 0xb828681f, 0xd65f03c0]; // #20
    let valid =
        |m: &mut Model<'_>, code: &[u32]| access_source(m, 9, code).contains(".record.number");
    assert!(valid(&mut m, &load));
    assert!(valid(&mut m, &store));
    assert!(!valid(&mut m, &[0x52800268, store[1], store[2]])); // padding
    input.elf[0x798] |= 0x20; // readonly generic declaration
    let mut m = holder(&input);
    assert!(valid(&mut m, &load));
    assert!(!valid(&mut m, &store));
    input.elf[0x7ba] = 2; // Marker<bool> does not have an int at +4
    assert!(!valid(&mut holder(&input), &load));
}

#[test]
fn inline_float_member_requires_the_right_register_bank_and_mutable_leaf() {
    let mut input = ref_layout_fixture();
    input.elf[0x788..0x790].copy_from_slice(&0x8011_0000u64.to_le_bytes());
    input.elf[0x6e0..0x6e8].copy_from_slice(&16u64.to_le_bytes());
    input.elf[0x7ba] = 12; // Marker<float>
    let mut m = holder(&input);
    let path = ".record.number";
    let read = [0xbd401400, 0xd65f03c0];
    let write = [0xbd001400, 0xd65f03c0];
    assert!(access_source(&mut m, 9, &read).contains(path));
    assert!(access_source(&mut m, 9, &write).contains(path));
    assert!(!access_source(&mut m, 9, &[0xb9401400, 0xd65f03c0]).contains(path));
    input.elf[0x798] |= 0x20; // readonly on the T declaration, not float
    let mut m = holder(&input);
    assert!(access_source(&mut m, 9, &read).contains(path));
    assert!(!access_source(&mut m, 9, &write).contains(path));
}

#[test]
fn nullable_test_requires_the_core_type_and_exact_flag_byte() {
    let mut input = fixture();
    input.elf[0x7b8..0x7c0].copy_from_slice(&0xa0000u64.to_le_bytes());
    let mut m = model(&input, &[2, 1]);
    let d = &mut m.md.types[0];
    d.flags = 8;
    d.namespace = "System".into();
    d.name = "Nullable`1".into();
    d.property_start = 0;
    d.property_count = 1;
    d.method_start = 0;
    d.method_count = 1;
    m.md.fields[0].name = "hasValue".into();
    m.md.fields[1].name = "value".into();
    m.md.images[0].name = "mscorlib.dll".into();
    m.md.properties = vec![crate::metadata::PropertyDef {
        name: "HasValue".into(),
        get: 0,
        set: -1,
        attributes: 0,
        token: 0,
    }];
    let mut f = m.md.methods[0].clone();
    f.flags = 0x16;
    f.name = "Exists".into();
    f.return_type = 2;
    f.parameters[0].type_index = 5;
    m.md.methods.push(f);
    let get = &mut m.md.methods[0];
    get.name = "get_HasValue".into();
    get.flags = 0x886;
    get.return_type = 2;
    get.parameters.clear();
    let emit = |m: &Model<'_>, op: u32| {
        let words = [op, 0x1a9f07e0, 0xd65f03c0]; // tst x0,#mask; cset w0,ne; ret
        let code: Vec<_> = words.into_iter().flat_map(u32::to_le_bytes).collect();
        let g = crate::graph::Graph::build(0x5000, &code, |_| 0, m.return_mask(1)).unwrap();
        let facts = crate::usage::Facts::default();
        let a = crate::infer::Analysis::new(&g, m, 1, &facts);
        crate::emit::render(m, &g, 1, facts, a).unwrap().0
    };
    let positive = emit(&m, 0xf2401c1f);
    assert!(
        positive.contains(".HasValue") && !positive.contains("Native.StructWord"),
        "{positive}"
    );
    for op in [0xf2403c1f, 0xf240001f, 0xf2401c3f] {
        assert!(!emit(&m, op).contains(".HasValue"));
    }
    m.md.images[0].name = "Example.dll".into();
    assert!(!emit(&m, 0xf2401c1f).contains(".HasValue"));
    m.md.images[0].name = "mscorlib.dll".into();
    m.md.properties[0].get = -1;
    assert!(!emit(&m, 0xf2401c1f).contains(".HasValue"));
}

#[test]
fn scalar_array_field_requires_complete_storage_and_real_element_stride() {
    let mut input = collection_input();
    input.elf[0x788..0x790].copy_from_slice(&0x8011_0000u64.to_le_bytes());
    input.elf[0x8e0..0x8e8].copy_from_slice(&0x7d0u64.to_le_bytes());
    input.elf[0x7ba] = 12;
    input.elf[0x798] = 6;
    fn build(input: &Inputs) -> Model<'_> {
        let mut m = model(input, &[2, 1]);
        m.md.types[0].flags = 9;
        m.md.types[0].name = "Pair`1".into();
        m.md.types[0].namespace = "Demo".into();
        m.md.fields[1].name = "Reading".into();
        m
    }
    let mut m = build(&input);
    let read = [0xbd402400, 0xd65f03c0]; // ldr s0,[x0,#36]
    let store = [0x1e2e1000, 0xbd002400, 0xd65f03c0]; // fmov s0,#1; str s0,[x0,#36]
    for words in [&read[..], &store] {
        let text = access_source(&mut m, 10, words);
        assert!(
            text.contains("global::Demo.Pair<float>[]") && text.contains("[0].Reading"),
            "{text}"
        );
    }
    // Integer stores initialize the storage bits, not the numeric value.
    let ret = 0xd65f03c0;
    let zero = 0xb900241f;
    let store_bits = 0xb9002409;
    for (words, literal) in [
        ([0xd503201f, zero, ret], "0.0F"),
        ([0x52a7f009, store_bits, ret], "1.0F"),
        ([0x52b00009, store_bits, ret], "-0.0F"),
    ] {
        let text = access_source(&mut m, 10, &words);
        assert!(
            text.contains(&format!("[0].Reading = {literal};")),
            "{text}"
        );
    }
    for bad in [
        [0xd503201f, store_bits, ret], // unknown source
        [0x52aff809, store_bits, ret], // NaN with a nontrivial payload
        [0xd503201f, 0x79004c1f, ret], // upper half only
        [0xd503201f, 0xb900201f, ret], // bool and padding
        [0xd503201f, 0xb802501f, ret], // misaligned at +37
    ] {
        assert!(!access_source(&mut m, 10, &bad).contains("].Reading"));
    }
    let indexed = [0x8b010c08, 0xbd402500, 0xd65f03c0]; // add x8,x0,x1,lsl #3
    let text = access_source(&mut m, 10, &indexed);
    assert!(text.contains("].Reading"), "{text}");
    for bad in [
        [0x8b010808, 0xbd402500, 0xd65f03c0], // stride 4
        [0x8b010c08, 0xbd402100, 0xd65f03c0], // bool and padding
        [0x8b010c08, 0xb9402500, 0xd65f03c0], // wrong bank
        [0x8b010c08, 0xfd401100, 0xd65f03c0],
    ] {
        assert!(!access_source(&mut m, 10, &bad).contains("].Reading"));
    }
    for flags in [8, 17, 1] {
        m.md.types[0].flags = flags;
        assert!(!access_source(&mut m, 10, &read).contains(".Reading"));
    }
    input.elf[0x798] = 0x26;
    let mut m = build(&input);
    assert!(access_source(&mut m, 10, &read).contains(".Reading"));
    assert!(!access_source(&mut m, 10, &store).contains(".Reading"));
    assert!(!access_source(&mut m, 10, &[zero, ret]).contains(".Reading"));
    input.elf[0x798] = 1;
    assert!(!access_source(&mut build(&input), 10, &read).contains(".Reading"));
}

#[test]
fn string_length_requires_matching_core_getter_and_native_load() {
    let mut input = fixture();
    input.elf[0x788..0x790].copy_from_slice(&0xe0000u64.to_le_bytes());
    input.elf[0xf0..0xf8].copy_from_slice(&0xd65f03c0_b9401000u64.to_le_bytes());
    fn core(input: &Inputs) -> Model<'_> {
        let mut m = model(input, &[]);
        m.md.images[0].name = "mscorlib.dll".into();
        let d = &mut m.md.types[0];
        d.namespace = "System".into();
        d.name = "String".into();
        d.generic_container = -1;
        d.flags = 0x101;
        d.bitfield = 0;
        d.property_start = 0;
        d.property_count = 1;
        d.method_start = 1;
        d.method_count = 1;
        m.md.properties = vec![crate::metadata::PropertyDef {
            name: "Length".into(),
            get: 0,
            set: -1,
            attributes: 0,
            token: 0,
        }];
        let mut f = m.md.methods[0].clone();
        f.flags = 0x886;
        f.name = "get_Length".into();
        f.parameters.clear();
        f.return_type = 3;
        m.md.methods.push(f);
        m.addresses.push(Some(0x40f0));
        m
    }
    let mut m = core(&input);
    let read = [0xb9401000, 0xd65f03c0];
    let text = access_source(&mut m, 0, &read);
    assert!(text.contains(".Length"), "{text} {:?}", m.body(1, 32));
    for bad in [0xb9401400, 0xf9400800, 0xb9001000, 0xbd401000] {
        assert!(!access_source(&mut m, 0, &[bad, 0xd65f03c0]).contains(".Length"));
    }
    m.md.images[0].name = "Example.dll".into();
    assert!(!access_source(&mut m, 0, &read).contains(".Length"));
    input.elf[0xf1] = 0x14;
    assert!(!access_source(&mut core(&input), 0, &read).contains(".Length"));
}

#[test]
fn static_record_load_requires_metadata_on_every_path_and_accessible_fields() {
    let mut input = ref_layout_fixture();
    let mut put = |off: usize, n: u64| input.elf[off..off + 8].copy_from_slice(&n.to_le_bytes());
    put(0x788, 0x80110000); // pair value
    put(0x7b8, 0x0c0006); // public float
    put(0x7d0, 0);
    put(0x7d8, 0x80110031); // private static readonly pair
    put(0x8e0, 0x680);
    put(0x680, 24);
    put(0x6f0, 16 | (20 << 32));
    put(0x6e0, 0);
    fn build(input: &Inputs) -> Model<'_> {
        let mut m = holder(input);
        let d = &mut m.md.types[0];
        d.generic_container = -1;
        d.flags = 9;
        d.declaring_type = -1;
        d.name = "Point".into();
        m.md.fields[0].type_index = 3;
        m.md.fields[0].name = "left".into();
        m.md.fields[1].type_index = 3;
        m.md.fields[1].name = "right".into();
        let h = &mut m.md.types[1];
        h.namespace = "Demo".into();
        h.flags = 0x100001;
        h.declaring_type = -1;
        m.md.methods[0].declaring_type = 1;
        m.md.methods[0].flags &= !16;
        m.md.methods[0].parameters.clear();
        m
    }
    fn render(m: &Model<'_>, both: bool, load: u32) -> String {
        let words = [
            0xb4000062, 0xf9400028, 0x14000002, 0xf9400008, 0xf9405d09, load, 0xd65f03c0,
        ];
        let code: Vec<u8> = words.into_iter().flat_map(u32::to_le_bytes).collect();
        let g = crate::graph::Graph::build(0x5000, &code, |_| 0, 1).unwrap();
        let mut facts = crate::usage::Facts::default();
        // Both inbounds have the declared class. Without metadata, loading
        // X8 from this on one path could instead be a derived runtime class.
        for s in &g.steps {
            if let Some(id) = s.written(8)
                && (both || s.ins.word == 0xf9400028)
            {
                facts.classes.insert(id, 9);
            }
        }
        let a = crate::infer::Analysis::new(&g, m, 0, &facts);
        crate::emit::render(m, &g, 0, facts, a).unwrap().0
    }
    let mut m = build(&input);
    let load = 0xbd400520;
    let path = "global::Demo.Holder.record.right";
    let text = render(&m, true, load);
    assert!(text.contains(path), "{text}");
    assert!(!render(&m, false, load).contains(path));
    for wrong in [0xb9400520, 0xbd000520, 0xfd400120, 0xbd400920] {
        assert!(!render(&m, true, wrong).contains(path));
    }
    m.md.methods[0].declaring_type = 0;
    assert!(!render(&m, true, load).contains(path)); // private outer
    input.elf[0x7d8] = 0x36;
    let mut m = build(&input);
    m.md.methods[0].declaring_type = 0;
    assert!(render(&m, true, load).contains(path));
    m.md.types[1].flags = 1;
    assert!(!render(&m, true, load).contains(path)); // strict initialization
    input.elf[0x7b8] = 1;
    assert!(!render(&build(&input), true, load).contains(path));
}

#[test]
fn multiplied_array_stride_needs_an_exact_constant_and_all_address_uses() {
    let mut input = collection_input();
    input.elf[0x788..0x790].copy_from_slice(&0x80110000u64.to_le_bytes());
    input.elf[0x8e0..0x8e8].copy_from_slice(&0x7d0u64.to_le_bytes());
    input.elf[0x7ba] = 12;
    input.elf[0x798] = 6;
    let mut m = model(&input, &[2, 1, 1]);
    m.md.types[0].flags = 9;
    m.md.types[0].name = "Position`1".into();
    m.md.fields[1].name = "left".into();
    m.md.fields[2].name = "right".into();
    let mut arg = m.md.methods[0].parameters[0].clone();
    arg.type_index = 3;
    arg.name = "index".into();
    m.md.methods[0].parameters.push(arg);
    let scale = 0x52800189; // mov w9,#12
    let mul = 0x9b290028; // smaddl x8,w1,w9,x0
    let read = 0xbd402500; // ldr s0,[x8,#36]
    let next = 0xbd402901;
    let ret = 0xd65f03c0;
    for (add, cast) in [
        (mul, "(int)"),
        (0x9ba90028, "(uint)"),
        (0x9b210128, "(int)"),
    ] {
        let text = access_source(&mut m, 10, &[scale, add, read, next, ret]);
        assert!(
            text.contains("].left")
                && text.contains("].right")
                && text.contains(cast)
                && !text.contains("Native.ldr"),
            "{text}"
        );
    }
    let store = access_source(&mut m, 10, &[0x1e2e1000, scale, mul, 0xbd002500, ret]);
    assert!(store.contains("].left = (float)"), "{store}");
    for words in [
        [0x52800109, mul, read, next, ret],       // wrong stride
        [0x52800189, mul, read, 0xaa0803e0, ret], // pointer escapes
        [scale, mul, read, 0xb9402901, ret],      // one unknown lane
        [scale, 0x9b298028, read, next, ret],     // smsubl
        [scale, 0x9b290428, read, next, ret],     // wrong addend
        [scale, 0x52800109, mul, read, ret],      // redefinition
    ] {
        let text = access_source(&mut m, 10, &words);
        assert!(!text.contains("].left"), "{text}");
    }
}

#[test]
fn whole_record_storage_requires_closed_arguments_and_an_exact_size() {
    let input = fixture();
    let mut m = model(&input, &[2, 1]);
    m.md.types[0].flags = 8;
    assert!(complete_value(&m, m.info(5).unwrap(), 8)); // Marker<int>
    for (ty, bytes) in [(0, 8), (6, 8), (7, 8), (8, 8), (5, 16)] {
        assert!(!complete_value(&m, m.info(ty).unwrap(), bytes));
    }
    m.md.types[0].flags = 16;
    assert!(!complete_value(&m, m.info(5).unwrap(), 8));
}

fn shared_class(input: &Inputs) -> Model<'_> {
    let mut m = generic_class(input);
    m.md.generic_parameters[0].constraint_count = 0;
    let method = &mut m.md.methods[0];
    method.flags = 6;
    method.declaring_type = 0;
    method.generic_container = -1;
    m.addresses[0] = Some(0x1800);
    m.reference_owners[0] = 1;
    m
}

#[test]
fn shared_class_requires_matching_body_and_owner() {
    let input = ref_layout_fixture();
    let mut m = shared_class(&input);
    let found = shared_fields(&m, 0, 0x1800).unwrap();
    assert_eq!(found.len(), 2);
    assert_eq!((found[0].ty, found[0].offset, found[0].width), (1, 16, 8));
    assert_eq!((found[1].ty, found[1].offset, found[1].width), (3, 24, 4));
    assert!(fields(&m, 0).unwrap().is_empty());
    assert!(generic_reference_field(&m, 0, 16).is_none());
    assert!(shared_fields(&m, 0, 0x1810).is_none());
    for invalid in [0, 2, 255] {
        m.reference_owners[0] = invalid;
        assert!(shared_fields(&m, 0, 0x1800).is_none());
    }
    m.reference_owners[0] = 1;
    m.md.methods[0].flags |= 16;
    assert!(shared_fields(&m, 0, 0x1800).is_none());
    m.md.methods[0].flags = 6;
    m.md.methods[0].generic_container = 0;
    assert!(shared_fields(&m, 0, 0x1800).is_none());
    m.md.methods[0].generic_container = -1;
    m.md.generic_parameters[0].flags = 8;
    assert!(shared_fields(&m, 0, 0x1800).is_none());
    m.md.generic_parameters[0].flags = 0;
    m.md.generic_parameters[0].owner = 1;
    assert!(shared_fields(&m, 0, 0x1800).is_none());
}

#[test]
fn shared_parent_uses_actual_extent_and_rechecks_argument_kind() {
    for (arg, expected) in [(0x790u64, true), (0x7b0, false)] {
        let mut input = ref_layout_fixture();
        input.elf[0x820..0x828].copy_from_slice(&0x810u64.to_le_bytes());
        input.elf[0x848..0x850].copy_from_slice(&arg.to_le_bytes());
        let mut m = shared_class(&input);
        // Derived<T> : Parent<T> or Parent<int>. Parent owns one
        // four-byte scalar. A byte on Derived follows immediately.
        m.md.types[0].parent_type = 5;
        m.md.types[1].generic_container = 1;
        m.md.types[1].field_start = 2;
        m.md.types[1].field_count = 1;
        m.md.generic_containers.push(GenericContainer {
            owner: 1,
            parameter_start: 1,
            ..m.md.generic_containers[0].clone()
        });
        m.md.generic_parameters.push(GenericParameter {
            owner: 1,
            ..m.md.generic_parameters[0].clone()
        });
        m.md.fields[0].type_index = 2;
        m.md.fields[1].type_index = 1;
        m.md.fields.push(FieldDef {
            name: "base".into(),
            type_index: 3,
            token: 0,
        });
        let result = shared_fields(&m, 0, 0x1800);
        assert_eq!(result.is_some(), expected);
        if let Some(fields) = result {
            assert_eq!(fields.len(), 2);
            assert_eq!((fields[0].offset, fields[1].offset), (20, 24));
        }
    }
}

#[test]
fn constant_vector_store_checks_each_closed_member_before_writing() {
    let mut input = ref_layout_fixture();
    input.elf[0x788..0x790].copy_from_slice(&0x8011_0000u64.to_le_bytes());
    input.elf[0x6e0..0x6e8].copy_from_slice(&16u64.to_le_bytes());
    input.elf[0x7ba] = 12; // Marker<float>
    input.elf[0x7b8] = 6;
    input.elf[0x798] = 6;
    let emit = |input: &Inputs, pad: bool| {
        let mut m = holder(input);
        let mut field = m.md.fields[0].clone();
        field.type_index = 3;
        field.name = "left".into();
        m.md.fields[0] = field.clone();
        for name in ["mid", "right"] {
            field.name = name.into();
            m.md.fields.insert(1, field.clone());
        }
        if pad {
            m.md.fields[1].type_index = 2;
        }
        m.md.types[0].field_count = 4;
        m.md.types[0].flags = 9;
        m.md.types[1].field_start = 4;
        m.md.methods[0].declaring_type = 1;
        m.md.methods[0].flags = 6;
        m.md.methods[0].return_type = 3;
        let bytes = [0x4f03f600u32, 0x3d800400, 0xd65f03c0]
            .into_iter()
            .flat_map(u32::to_le_bytes)
            .collect::<Vec<_>>();
        let g = crate::graph::Graph::build(0x2000, &bytes, |_| 0, 0).unwrap();
        let facts = crate::usage::analyze(&g, &m);
        let a = crate::infer::Analysis::new(&g, &m, 0, &facts);
        crate::emit::render(&m, &g, 0, facts, a).unwrap().0
    };
    let src = emit(&input, false);
    assert!(src.contains("(this.record.left, this.record.right, this.record.mid, this.record.number) = (1.0F, 1.0F, 1.0F, 1.0F)") && !src.contains("Native.str16"),"{src}");
    assert!(emit(&input, true).contains("Native.str16"));
    for (index, bits) in [(0x798, 0x26), (0x798, 1), (0x7d8, 0x20)] {
        let old = input.elf[index];
        input.elf[index] = bits;
        let src = emit(&input, false);
        assert!(
            src.contains("Native.str16") && !src.contains(".record.left"),
            "{src}"
        );
        input.elf[index] = old;
    }
}

#[test]
fn direct_zero_record_requires_a_closed_single_register_layout() {
    let mut input = fixture();
    input.elf[0x7ba] = 12; // float
    let mut m = pair_model(&input);
    m.md.types[0].name = "Optional`1".into();
    let run = |m: &mut Model<'_>, ty, op| {
        m.md.methods[0].parameters[0].type_index = ty;
        m.md.methods[0].return_type = 2;
        pair_source(m, &[op, 0x9400003f, 0xd65f03c0])
    };
    let body = run(&mut m, 5, 0xaa1f03e0);
    assert!(body.contains("Relay(default(Optional<float>))"), "{body}");
    for (ty, op) in [
        (5, 0x52800020), // hasValue alone does not recover the payload
        (7, 0xaa1f03e0), // another register supplies the upper part
        (8, 0xaa1f03e0), // recursive (invalid) instantiation
        (1, 0xaa1f03e0), // open variable
    ] {
        let body = run(&mut m, ty, op);
        assert!(!body.contains("Relay(default("), "{body}");
    }
}

#[test]
fn direct_enum_argument_requires_the_registered_underlying_field() {
    let input = fixture();
    let mut m = model(&input, &[3]);
    let d = &mut m.md.types[0];
    d.name = "Mode".into();
    d.bitfield = 3;
    d.generic_container = -1;
    m.md.fields[0].name = "value__".into();
    let f = &mut m.md.methods[0];
    f.flags = 16;
    f.generic_container = -1;
    f.name = "Select".into();
    f.parameters[0].type_index = 0;
    f.return_type = 2;
    m.address_map
        .insert(0x1100, crate::model::AddressMethods::Single(0));
    let call = |m: &Model<'_>, op| pair_source(m, &[op, 0x9400003f, 0xd65f03c0]);
    let small = call(&m, 0x52800080);
    assert!(small.contains(".Select((global::Ns.Mode)4)"), "{small}");
    m.md.fields[0].name = "mask".into();
    assert!(call(&m, 0x52800080).contains(".Select(4)"));
}

#[test]
fn unboxed_nested_generic_requires_addressable_storage_and_public_leaves() {
    let mut input = fixture();
    // Index 9 is a managed reference to Marker<Marker<int>>.
    input.elf[0x810..0x818].copy_from_slice(&0x880u64.to_le_bytes());
    input.elf[0x818..0x820].copy_from_slice(&0xa0150000u64.to_le_bytes());
    input.elf[0x798] = 6;
    let build = |m: &mut Model<'_>| {
        m.md.types[0].flags = 8;
        m.md.fields[0].name = "flag".into();
        m.md.fields[1].name = "item".into();
    };
    let mut m = model(&input, &[2, 1]);
    build(&mut m);
    let path = ".item.item";
    for word in [0xb9400800, 0xb900081f] {
        let source = access_source(&mut m, 9, &[word, 0xd65f03c0]);
        assert!(source.contains(path), "{source}");
        // Same managed type in X0/X1 is a by-value pair, not a pointer.
        assert!(!access_source(&mut m, 7, &[word, 0xd65f03c0]).contains(path));
    }
    for word in [0xb9400400, 0x79401000, 0xb9401800] {
        assert!(!access_source(&mut m, 9, &[word, 0xd65f03c0]).contains(path));
    }
    input.elf[0x798] = 1;
    let mut m = model(&input, &[2, 1]);
    build(&mut m);
    assert!(!access_source(&mut m, 9, &[0xb9400800, 0xd65f03c0]).contains(path));
}

#[test]
fn vector_projection_checks_the_core_interface_and_exact_element() {
    let input = fixture();
    let mut m = model(&input, &[]);
    m.md.types[0].flags = 0x20;
    m.md.types[0].bitfield = 0;
    m.md.types[0].namespace = "System.Collections.Generic".into();
    m.md.images[0].name = "mscorlib.dll".into();
    let int_vector = TypeInfo {
        kind: 0x1d,
        data: 0x7b0,
        ..m.info(3).unwrap()
    };
    let target = m.info(5).unwrap();
    for name in [
        "IEnumerable`1",
        "ICollection`1",
        "IList`1",
        "IReadOnlyList`1",
        "IReadOnlyCollection`1",
    ] {
        m.md.types[0].name = name.into();
        assert_eq!(array_collection(&m, int_vector, target), Some(()));
        assert_eq!(array_collection(&m, int_vector, m.info(6).unwrap()), None);
        assert_eq!(
            array_collection(
                &m,
                int_vector,
                TypeInfo {
                    by_ref: true,
                    ..target
                }
            ),
            None
        );
    }
    for bad in [
        TypeInfo {
            kind: 0x14,
            ..int_vector
        }, // a non-vector array
        TypeInfo {
            by_ref: true,
            ..int_vector
        },
        TypeInfo {
            data: 0x790,
            ..int_vector
        }, // an open argument
        TypeInfo {
            data: 0x7c0,
            ..int_vector
        }, // pointer element
        TypeInfo {
            data: 0x1234,
            ..int_vector
        }, // unregistered
    ] {
        assert_eq!(array_collection(&m, bad, target), None);
    }
    m.md.types[0].name = "ISet`1".into();
    assert_eq!(array_collection(&m, int_vector, target), None);
    m.md.types[0].name = "IEnumerable`1".into();
    m.md.types[0].flags = 0;
    assert_eq!(array_collection(&m, int_vector, target), None);
    m.md.types[0].flags = 0x20;
    m.md.images[0].name = "Example.dll".into();
    assert_eq!(array_collection(&m, int_vector, target), None);
    m.md.images[0].name = "System.Private.CoreLib.dll".into();
    assert_eq!(array_collection(&m, int_vector, target), Some(()));
    m.md.types[0].namespace = "Example".into();
    assert_eq!(array_collection(&m, int_vector, target), None);
}

#[test]
fn vector_projection_rejects_an_open_or_erased_interface_argument() {
    // Actual T may be represented by shared object. Neither a width
    // match nor an open generic slot establishes an exact conversion.
    let mut input = fixture();
    input.elf[0x7ba] = 0x1c; // object
    input.elf[0x7aa] = 0x0e; // string
    input.elf[0x8a8..0x8b0].copy_from_slice(&0x790u64.to_le_bytes()); // T
    let mut m = model(&input, &[]);
    let d = &mut m.md.types[0];
    d.flags = 0x20;
    d.bitfield = 0;
    d.namespace = "System.Collections.Generic".into();
    d.name = "IEnumerable`1".into();
    m.md.images[0].name = "mscorlib.dll".into();
    let strings = TypeInfo {
        kind: 0x1d,
        data: 0x7a0,
        ..m.info(2).unwrap()
    };
    let open = TypeInfo {
        data: 0x790,
        ..strings
    };
    assert!(array_collection(&m, strings, m.info(6).unwrap()).is_some());
    assert!(array_collection(&m, strings, m.info(5).unwrap()).is_none());
    assert!(array_collection(&m, open, m.info(7).unwrap()).is_none());
}

fn shared_pair_input() -> Inputs {
    let mut input = ref_layout_fixture();
    // Owner<A, B> accepts a core KeyValuePair<B, A>. Its two private
    // fields have independent VAR ordinals in the record's own context.
    for (at, x) in [
        (0x790, 0_u64),
        (0x798, 0x0013_0000),
        (0x7a0, 1),
        (0x7a8, 0x0013_0000),
        (0x7b0, 2),
        (0x7b8, 0x0013_0021),
        (0x7c0, 3),
        (0x7c8, 0x0013_0021),
        (0x818, 0x8011_0000),
        (0x820, 0x810),
        (0x838, 2),
        (0x848, 0x7a0),
        (0x850, 0x790),
    ] {
        input.elf[at..at + 8].copy_from_slice(&x.to_le_bytes());
    }
    input
}
fn shared_pair_model(input: &Inputs) -> Model<'_> {
    let mut m = shared_class(input);
    m.reference_owners[0] = 2;
    m.md.generic_containers[0].parameter_count = 2;
    m.md.generic_containers.push(GenericContainer {
        owner: 1,
        parameter_start: 2,
        parameter_count: 2,
        is_method: false,
    });
    for i in 1..4 {
        let mut p = m.md.generic_parameters[0].clone();
        p.owner = i / 2;
        p.number = (i % 2) as u16;
        m.md.generic_parameters.push(p);
    }
    m.md.images[0].name = "mscorlib.dll".into();
    m.image_of_type.push(0);
    let t = &mut m.md.types[1];
    t.namespace = "System.Collections.Generic".into();
    t.name = "KeyValuePair`2".into();
    t.flags = 9;
    t.bitfield = 0xc01;
    t.generic_container = 1;
    t.field_start = 0;
    t.field_count = 2;
    for (i, f) in m.md.fields.iter_mut().enumerate() {
        f.name = ["key", "value"][i].into();
        f.type_index = 3 + i as i32;
    }
    m.md.methods[0].parameters = vec![crate::metadata::Parameter {
        name: "entry".into(),
        token: 0,
        type_index: 5,
    }];
    m
}
#[test]
fn shared_public_pair_tracks_layout_order_separately_from_generic_ordinals() {
    let mut input = shared_pair_input();
    for at in [0x7b8, 0x7c8] {
        input.elf[at..at + 8].copy_from_slice(&0x0013_0026u64.to_le_bytes());
    }
    let mut m = shared_pair_model(&input);
    m.md.types[1].name = "Entry`2".into();
    m.md.types[1].namespace = "Collections".into();
    m.md.images[0].name = "Example.dll".into();
    m.md.fields[0].name = "First".into();
    m.md.fields[1].name = "Second".into();
    m.md.fields[0].type_index = 4;
    m.md.fields[1].type_index = 3;
    assert_eq!(
        shared_reference_pair(&m, 0, 0x1800),
        Some([(1, "First".into()), (2, "Second".into())])
    );
    m.md.fields[1].name = "First".into();
    assert!(shared_reference_pair(&m, 0, 0x1800).is_none());
    m.md.fields[1].name = "Second".into();
    m.md.types[1].bitfield = 1;
    assert!(shared_reference_pair(&m, 0, 0x1800).is_none());
}
#[test]
fn shared_pair_requires_actual_generic_bindings_and_the_exact_body() {
    let input = shared_pair_input();
    let mut m = shared_pair_model(&input);
    let find = |m: &Model<'_>| shared_reference_pair(m, 0, 0x1800).map(|p| p.map(|(ty, _)| ty));
    assert_eq!(find(&m), Some([2, 1]));
    assert_eq!(shared_reference_pair(&m, 0, 0x1804), None);
    m.reference_owners[0] = 1;
    assert_eq!(find(&m), None);
    m.reference_owners[0] = 2;
    m.md.generic_parameters[1].flags = 8;
    assert_eq!(find(&m), None);
    m.md.generic_parameters[1].flags = 0;
    m.md.generic_parameters[3].owner = 0;
    assert_eq!(find(&m), None);
    m.md.generic_parameters[3].owner = 1;
    m.md.fields[0].type_index = 4;
    assert_eq!(find(&m), None);
    m.md.fields[0].type_index = 3;
    m.md.types[1].flags = 0x11;
    assert_eq!(find(&m), None);
    m.md.types[1].flags = 9;
    assert_eq!(find(&m), Some([2, 1]));
    m.md.images[0].name = "Shadow.dll".into();
    assert_eq!(find(&m), None);
    m.md.types[1].bitfield = 1;
    assert_eq!(find(&m), None);
}

#[test]
fn unboxed_reference_array_load_requires_closed_visible_field_and_correct_stride() {
    // Marker<string> contains bool, seven bytes of padding, then T.
    let mut input = collection_input();
    input.elf[0x788..0x790].copy_from_slice(&0x8011_0000u64.to_le_bytes());
    input.elf[0x8e0..0x8e8].copy_from_slice(&0x7d0u64.to_le_bytes());
    input.elf[0x7ba] = 14;
    input.elf[0x798] = 6;
    fn build(input: &Inputs) -> Model<'_> {
        let mut m = model(input, &[2, 1]);
        m.md.types[0].flags = 9;
        m.md.fields[0].name = "Flag".into();
        m.md.fields[1].name = "Payload".into();
        m
    }
    let mut m = build(&input);
    let read = [0x8b011008, 0xf9401500, 0xd65f03c0]; // add x8,x0,x1,lsl #4 ; ldr x0,[x8,#40]
    let text = access_source(&mut m, 10, &read);
    assert!(text.contains("].Payload"), "{text}");
    let text = access_source(&mut m, 10, &[0xf9401c00, 0xd65f03c0]);
    assert!(text.contains("[1].Payload"), "{text}");
    for bad in [
        [0x8b010c08, 0xf9401500, 0xd65f03c0], // scales by field size
        [0x8b011008, 0xf9401100, 0xd65f03c0], // padding
        [0x8b011008, 0xb9402900, 0xd65f03c0], // truncated reference
        [0x8b011008, 0xfd401500, 0xd65f03c0], // SIMD register
        [0x8b011008, 0xf9001500, 0xd65f03c0], // store
    ] {
        assert!(!access_source(&mut m, 10, &bad).contains("].Payload"));
    }
    for flags in [8, 17, 1] {
        // internal, explicit, auto without constructor evidence
        m.md.types[0].flags = flags;
        assert!(!access_source(&mut m, 10, &read).contains("].Payload"));
    }
    m.md.types[0].flags = 9;
    m.md.fields[0].name = "Payload".into();
    assert!(!access_source(&mut m, 10, &read).contains("].Payload"));
    input.elf[0x798] = 1;
    assert!(!access_source(&mut build(&input), 10, &read).contains("].Payload"));
    input.elf[0x798] = 6;
    input.elf[0x7ba] = 10; // same size, integer instead of reference
    assert!(!access_source(&mut build(&input), 10, &read).contains("].Payload"));
}

fn enum_test_source(backing: u8, field: &str, transfer: u32, compare: u32) -> String {
    let mut input = fixture();
    input.elf[0x7ba] = backing;
    let mut m = model(&input, &[3]);
    let d = &mut m.md.types[0];
    d.name = "Mode".into();
    d.bitfield = 3;
    d.generic_container = -1;
    m.md.fields[0].name = field.into();
    let f = &mut m.md.methods[0];
    f.flags = 16;
    f.generic_container = -1;
    f.name = "ReadMode".into();
    f.parameters.clear();
    f.return_type = 0;
    m.address_map
        .insert(0x1100, crate::model::AddressMethods::Single(0));
    pair_source(
        &m,
        &[
            0x94000040, transfer, compare, 0x54000060, 0x52800020, 0xd65f03c0, 0x52800040,
            0xd65f03c0,
        ],
    )
}
#[test]
fn enum_results_use_only_the_observed_register_bits() {
    for backing in [8, 9, 10, 11] {
        for (cmp, expected) in [
            (0x7100141f, Some("int")),
            (0xf100141f, (backing >= 10).then_some("long")),
        ] {
            let text = enum_test_source(backing, "value__", 0xd503201f, cmp);
            if let Some(t) = expected {
                let wraps = !matches!((backing, t), (8, "int") | (10, "long"));
                assert!(text.contains(&format!("({t})(__x0_")), "{backing} {text}");
                assert_eq!(
                    text.contains(&format!("unchecked(({t})(__x0_")),
                    wraps,
                    "{backing} {text}"
                );
            } else {
                assert!(!text.contains("(long)(__x0_"), "{text}");
            }
        }
    }
}
#[test]
fn enum_results_require_a_unique_word_sized_definition() {
    for (backing, field, op, expected) in [
        (8, "value__", 0xaa0003f3, true),
        (8, "mask", 0xaa0003f3, false),
        (7, "value__", 0xaa0003f3, false),
        (8, "value__", 0x52800053, false),
        (8, "value__", 0x11000413, false),
    ] {
        let text = enum_test_source(backing, field, op, 0x7100167f);
        assert_eq!(text.contains("(int)(__x0_"), expected, "{text}");
    }
}

#[test]
fn enum_zero_tests_distinguish_unread_upper_bits() {
    for (kind, compare, cast) in [
        (8, 0x34000060, false), // cbz w0
        (10, 0x34000060, true),
        (11, 0x35000060, true),
        (11, 0xb4000060, false), // cbz x0
        (8, 0x7100001f, false),  // cmp w0,#0
        (9, 0x7100001f, true),
        (8, 0x6b01001f, false), // cmp w0,w1
    ] {
        let text = enum_test_source(kind, "value__", 0xd503201f, compare);
        assert_eq!(
            text.contains("unchecked((int)(__x0_"),
            cast,
            "{kind} {compare:x} {text}"
        );
    }
}

#[test]
fn saved_word_carries_only_an_untruncated_enum() {
    for kind in [8, 9, 10, 11] {
        let word = enum_test_source(kind, "value__", 0x2a0003f3, 0x7100167f);
        assert_eq!(word.contains("(int)(__x0_"), kind <= 9, "{word}");
        let high = enum_test_source(kind, "value__", 0x2a0003f3, 0xf100167f);
        assert!(!high.contains("(long)(__x0_"), "{high}");
    }
}

#[test]
fn array_copy_checks_record_identity_stride_and_exact_barrier_slot() {
    const DIRTY: &str = "il2cpp_codegen_write_barrier_dirty";
    let build = |kind: u8, element: u64, store: u32, add: u32, registered: bool| {
        let mut input = collection_input();
        input.elf[0x788..0x790].copy_from_slice(&0x8011_0000u64.to_le_bytes());
        input.elf[0x8e0..0x8e8].copy_from_slice(&element.to_le_bytes());
        input.elf[0x7ba] = kind;
        if !registered {
            input.elf[0x728..0x730].copy_from_slice(&0x7c0u64.to_le_bytes());
        }
        let mut m = model(&input, &[2, 1]);
        m.md.types[0].flags = 9;
        m.md.types[0].name = "Marker`1".into();
        m.md.types[0].namespace = "Example".into();
        let method = &mut m.md.methods[0];
        method.flags |= 16;
        method.parameters[0].type_index = 10;
        method.return_type = 2;
        let words = [
            0xaa1e03f3u32,
            0xd10043ff,
            0x3dc003e0,
            store,
            add,
            0x94000100,
            0x52800000,
            0x910043ff,
            0xaa1303fe,
            0xd65f03c0,
        ];
        m.helpers
            .insert(0x2414, crate::helpers::Helper::new(DIRTY, 1, false));
        let data = words
            .into_iter()
            .flat_map(u32::to_le_bytes)
            .collect::<Vec<_>>();
        let g = crate::graph::Graph::build(0x2000, &data, |a| m.call_mask(a), 1).unwrap();
        let facts = crate::usage::analyze(&g, &m);
        let a = crate::infer::Analysis::new(&g, &m, 0, &facts);
        crate::emit::render(&m, &g, 0, facts, a).unwrap().0
    };
    let emit = |kind, element, store, add| build(kind, element, store, add, true);
    const STORE: u32 = 0x3d800c00; // str q0,[x0,#48]
    const SLOT: u32 = 0x9100e000; // add x0,x0,#56
    let text = emit(14, 0x7d0, STORE, SLOT);
    assert!(
        text.contains("[1] = ")
            && text.contains("Native.StackRead16<global::Example.Marker<string>>")
            && !text.contains(DIRTY),
        "{text}"
    );
    for text in [
        emit(14, 0x7d0, STORE, 0x9100c000), // element start
        emit(14, 0x7d0, STORE, 0x9100e020), // wrong base
    ] {
        assert!(text.contains("[1] = ") && text.contains(DIRTY), "{text}");
    }
    for text in [
        build(14, 0x7d0, STORE, SLOT, false), // missing closed type identity
        emit(8, 0x7d0, STORE, SLOT),          // 8-byte element
        emit(14, 0x800, STORE, SLOT),         // recursive type
        emit(14, 0x7d0, 0x3d800400, SLOT),    // array header
        emit(14, 0x7d0, 0x3c838000, SLOT),    // unaligned stur q0,[x0,#56]
        emit(14, 0x7d0, 0xfd001800, SLOT),    // partial str d0,[x0,#48]
    ] {
        assert!(
            !text.contains("Native.StackRead16<") && text.contains(DIRTY),
            "{text}"
        );
    }
}

#[test]
fn copied_record_barrier_requires_the_exact_embedded_reference() {
    const DIRTY: &str = "il2cpp_codegen_write_barrier_dirty";
    let emit = |kind: u8, add: u32, intervening: &[u32], store: u32| {
        let mut input = ref_layout_fixture();
        input.elf[0x788..0x790].copy_from_slice(&0x8011_0000u64.to_le_bytes());
        input.elf[0x6e0..0x6e8].copy_from_slice(&16u64.to_le_bytes());
        input.elf[0x7ba] = kind;
        let mut m = holder(&input);
        m.md.types[0].name = "Marker`1".into();
        let method = &mut m.md.methods[0];
        method.declaring_type = 1;
        method.flags = 6;
        method.return_type = 2;
        let mut words = vec![
            0xaa1e03f3, // mov x19,lr
            0xd10043ff, // sub sp,sp,#16
            0x3dc003e0, // ldr q0,[sp]
            store, add,
        ];
        words.extend_from_slice(intervening);
        let target = 0x2400 + words.len() as u64 * 4;
        m.helpers
            .insert(target, crate::helpers::Helper::new(DIRTY, 1, false));
        words.extend([0x94000100, 0x52800000, 0x910043ff, 0xaa1303fe, 0xd65f03c0]);
        let data = words
            .into_iter()
            .flat_map(u32::to_le_bytes)
            .collect::<Vec<_>>();
        let g = crate::graph::Graph::build(0x2000, &data, |a| m.call_mask(a), 1).unwrap();
        let facts = crate::usage::analyze(&g, &m);
        let a = crate::infer::Analysis::new(&g, &m, 0, &facts);
        crate::emit::render(&m, &g, 0, facts, a).unwrap().0
    };
    const STORE: u32 = 0x3d800400; // str q0,[x0,#16]
    const SLOT: u32 = 0x91006000; // add x0,x0,#24
    let text = emit(0x1c, SLOT, &[0xaa1f03e1], STORE);
    assert!(
        text.contains("this.record = ") && text.matches("Native.StackRead16<").count() == 1,
        "{text}"
    );
    assert!(!text.contains(DIRTY), "{text}");
    for text in [
        emit(0x1c, 0x91004000, &[], STORE), // start of the field, not its reference
        emit(0x1c, 0x91006020, &[], STORE), // different base
        emit(0x0a, SLOT, &[], STORE),       // Int64 has the same size
        emit(0x1c, SLOT, &[0xb900001f], STORE), // clobber the reference
        emit(0x1c, SLOT, &[0x94000200], STORE), // unknown call
        emit(0x1c, SLOT, &[], 0xfd000800),  // str d0,[x0,#16]
    ] {
        assert!(text.contains(DIRTY), "{text}");
    }
}

#[test]
fn embedded_auto_layout_needs_exact_registered_offsets_and_one_reference() {
    let run = |a: u32, b: u32, second: i32, size: u32, flags: u32| {
        let mut data = fixture();
        data.elf[0x7ba] = 0x1c; // object
        data.elf[0x6e0..0x6e4].copy_from_slice(&size.to_le_bytes());
        data.elf[0x6f0..0x6f4].copy_from_slice(&a.to_le_bytes());
        data.elf[0x6f4..0x6f8].copy_from_slice(&b.to_le_bytes());
        let mut m = model(&data, &[3, second]);
        m.md.types[0].generic_container = -1;
        m.md.types[0].flags = flags;
        reference_offset(&m, 0, 16)
    };
    assert_eq!(run(16, 24, 2, 32, 0), Some(Some(0)));
    for result in [
        run(16, 0, 2, 32, 0),   // missing field
        run(16, 20, 2, 32, 0),  // overlapping fields
        run(16, 24, 3, 32, 0),  // two references
        run(16, 24, 2, 24, 0),  // truncated registration
        run(16, 24, 2, 32, 16), // explicit layout
    ] {
        assert_eq!(result, None);
    }
}

#[test]
fn auto_record_leaf_requires_registered_outer_layout_and_managed_storage() {
    let mut input = ref_layout_fixture();
    for (at, value) in [
        (0x788, 0x8011_0000u64),
        (0x798, 0x0013_0006),
        (0x7d8, 0x8015_0006),
        (0x800, 1),
        (0x808, 0xa011_0000),
        (0x818, 0x8011_0000),
        (0x6e0, 16),
        (0x8e8, 0x8f0),
        (0x8f0, 24),
    ] {
        input.elf[at..at + 8].copy_from_slice(&value.to_le_bytes());
    }
    let check = |i: &Inputs, flags, param, op| {
        let mut m = holder(i);
        m.md.types[1].bitfield = 1;
        m.md.types[1].flags = flags;
        access_source(&mut m, param, &[op, 0xd65f03c0])
    };
    let load = 0xb9400400;
    let good = check(&input, 0, 8, load);
    assert!(good.contains(".record.number"), "{good}");
    for (flags, param, op) in [
        (0x10, 8, load),
        (0, 9, load),
        (0, 8, 0xb900041f),
        (0, 8, 0xbd400400),
    ] {
        let bad = check(&input, flags, param, op);
        assert!(!bad.contains(".record.number"), "{bad}");
    }
    for (at, other) in [(0x8f0, 28), (0x6e0, 20), (0x798, 1), (0x7d8, 1)] {
        let old = input.elf[at];
        input.elf[at] = other;
        let bad = check(&input, 0, 8, load);
        assert!(!bad.contains(".record.number"), "{bad}");
        input.elf[at] = old;
    }
}

#[test]
fn nested_word_enum_load_requires_unique_underlying_type_and_exact_width() {
    // Holder { Marker<Mode> record; }, Mode : int.
    let mut input = ref_layout_fixture();
    for (at, v) in [
        (0x788, 0x80110000u64),
        (0x798, 0x130006),
        (0x550, 3),
        (0x560, 3),
        (0x800, 2),
        (0x808, 0x80110000),
        (0x848, 0x800),
        (0x6e0, 16),
    ] {
        input.elf[at..at + 8].copy_from_slice(&v.to_le_bytes());
    }
    fn enum_holder(input: &Inputs) -> Model<'_> {
        let mut m = holder(input);
        let mut mode = m.md.types[0].clone();
        mode.name = "Mode".into();
        mode.byval_type = 8;
        mode.bitfield = 3;
        mode.field_start = 3;
        mode.field_count = 1;
        mode.generic_container = -1;
        m.md.types.push(mode);
        m.fields.push(Default::default());
        m.md.fields.push(FieldDef {
            name: "value__".into(),
            type_index: 3,
            token: 0,
        });
        m
    }
    let mut m = enum_holder(&input);
    assert_eq!(crate::infer::enum_storage(&m, 8), Some(3));
    let test =
        |m: &mut Model<'_>, ldr| access_source(m, 9, &[ldr, 0x7100081f, 0x1a9f17e0, 0xd65f03c0]);
    let path = ".record.number";
    let good = test(&mut m, 0xb9401400);
    assert!(
        good.contains(path) && good.contains("unchecked((int)"),
        "{good}"
    );
    for bad in [0x79402800, 0xb9401000, 0xbd401400, 0xb900141f] {
        assert!(!test(&mut m, bad).contains(path));
    }
    m.md.fields[3].name = "mask".into();
    assert!(!test(&mut m, 0xb9401400).contains(path));
    // LDRSW sign-extends W to X. An unsigned enum would widen to the
    // wrong 64-bit value even if its low word happens to agree.
    drop(m);
    input.elf[0x7ba] = 9;
    let mut m = enum_holder(&input);
    assert!(!test(&mut m, 0xb9801400).contains(path));
}

#[test]
fn unboxed_integer_array_load_checks_scale_offset_and_register_bank() {
    let mut input = collection_input();
    input.elf[0x788..0x790].copy_from_slice(&0x8011_0000u64.to_le_bytes());
    input.elf[0x8e0..0x8e8].copy_from_slice(&0x7d0u64.to_le_bytes());
    input.elf[0x798] = 6;
    fn build(input: &Inputs) -> Model<'_> {
        let mut m = model(input, &[2, 1]);
        m.md.types[0].flags = 9;
        m.md.fields[0].name = "Flag".into();
        m.md.fields[1].name = "Word".into();
        m
    }
    let mut m = build(&input);
    // ADD X8,X0,X1,LSL #3 followed by LDR W0,[X8,#36].
    let read = [0x8b010c08, 0xb9402500, 0xd65f03c0];
    let text = access_source(&mut m, 10, &read);
    assert!(text.contains("].Word"), "{text}");
    assert!(access_source(&mut m, 10, &[0xb9402c00, 0xd65f03c0]).contains("[1].Word"));
    for (add, load) in [
        (0x8b010808, read[1]),
        (read[0], 0xb9402100),
        (read[0], 0xbd402500),
        (read[0], 0xb9002500),
        (read[0], 0x79404900),
    ] {
        let text = access_source(&mut m, 10, &[add, load, read[2]]);
        assert!(!text.contains("].Word"), "{text}");
    }
    for flags in [1, 17, 8] {
        m.md.types[0].flags = flags;
        assert!(!access_source(&mut m, 10, &read).contains("].Word"));
    }
    m.md.types[0].flags = 9;
    m.md.fields[0].name = "Word".into();
    assert!(!access_source(&mut m, 10, &read).contains("].Word"));
    drop(m);
    input.elf[0x798] = 1;
    assert!(!access_source(&mut build(&input), 10, &read).contains("].Word"));
}

#[test]
fn unregistered_vector_load_tracks_the_closed_element_separately() {
    let input = collection_input();
    let m = collection(&input);
    for (owner, elem) in [(5, 3), (6, 2)] {
        let shape = array_field(&m, owner, 16).unwrap();
        assert_eq!((shape.number, shape.element), (0, elem));
        assert!(fields(&m, owner).unwrap().iter().all(|f| f.number != 0));
        for off in [0, 12, 17, 24] {
            assert!(array_field(&m, owner, off).is_none());
        }
    }
    let mut m = collection(&input);
    m.md.generic_parameters[0].owner += 1;
    assert!(array_field(&m, 5, 16).is_none());
    let mut m = collection(&input);
    m.md.types[0].flags |= 0x10;
    assert!(array_field(&m, 5, 16).is_none());
    let mut m = collection(&input);
    m.md.types[0].parent_type = 0;
    assert!(array_field(&m, 5, 16).is_none());
}

#[test]
fn stripped_generic_array_access_needs_real_element_width_and_a_reference_load() {
    let input = collection_input();
    let mut m = collection(&input);
    m.md.fields[0].name = "payload".into();
    let load = 0xf9400808; // ldr x8,[x0,#16]
    let ret = 0xd65f03c0;
    for (access, expression) in [
        (0xb9401900, ".Length"),
        (0xb9402100, "[0]"),
        (0xb9002501, "[1] = "),
    ] {
        let text = access_source(&mut m, 5, &[load, access, ret]);
        assert!(
            text.contains(".payload") && text.contains(expression) && !text.contains("Native.ldr"),
            "{text}"
        );
    }
    let null = access_source(&mut m, 5, &[load, 0xb4000048, 0xb9401900, ret]);
    assert!(
        null.contains(" is null") || null.contains(" is not null"),
        "{null}"
    );
    for words in [
        vec![load, 0xf9401100, ret],             // 8-byte read of 4-byte elements
        vec![load, 0x8b010d08, 0xb9402100, ret], // stride 8
        vec![0xb9401008, 0xb9402100, ret],       // partial reference read
        vec![0xfd400808, 0x9e660108, 0xb9402100, ret], // D register
    ] {
        let text = access_source(&mut m, 5, &words);
        assert!(
            text.contains("Native.ldr") && !text.contains("[0]"),
            "{text}"
        );
    }
}

#[test]
fn a_whole_word_record_accounts_for_its_only_card_mark() {
    const DIRTY: &str = "il2cpp_codegen_write_barrier_dirty";
    let emit = |inner: u8, slot: u32, between: u32, store: u32| {
        let mut input = ref_layout_fixture();
        input.elf[0x788..0x790].copy_from_slice(&0x8011_0000u64.to_le_bytes());
        input.elf[0x6e0..0x6e8].copy_from_slice(&16u64.to_le_bytes());
        input.elf[0x7ba] = inner;
        let mut m = holder(&input);
        m.md.types[0].name = "HolderOfOne`1".into();
        m.md.types[0].field_count = 1;
        m.md.fields[0].type_index = 1;
        let method = &mut m.md.methods[0];
        method.declaring_type = 1;
        method.flags = 6;
        method.return_type = 2;
        method.parameters[0].type_index = 5;
        let words = [
            0xaa1e03f3, store, slot, between, 0x94000100, 0x52800000, 0xaa1303fe, 0xd65f03c0,
        ];
        m.helpers
            .insert(0x2410, crate::helpers::Helper::new(DIRTY, 1, false));
        let bytes = words
            .into_iter()
            .flat_map(u32::to_le_bytes)
            .collect::<Vec<_>>();
        let g = crate::graph::Graph::build(0x2000, &bytes, |a| m.call_mask(a), 1).unwrap();
        let facts = crate::usage::analyze(&g, &m);
        let a = crate::infer::Analysis::new(&g, &m, 0, &facts);
        crate::emit::render(&m, &g, 0, facts, a).unwrap().0
    };
    const STORE: u32 = 0xf9000801;
    const SLOT: u32 = 0x91004000;
    const NOP: u32 = 0xd503201f;
    let ok = emit(0x1c, SLOT, NOP, STORE);
    assert!(ok.contains("this.record =") && !ok.contains(DIRTY), "{ok}");
    for s in [
        emit(0x0a, SLOT, NOP, STORE), // same width, no reference
        emit(0x1c, 0x91006000, NOP, STORE),
        emit(0x1c, 0x91004020, NOP, STORE),
        emit(0x1c, SLOT, 0x94000200, STORE),
        emit(0x1c, SLOT, 0xb900001f, STORE),
        emit(0x1c, SLOT, NOP, 0xb9001001), // narrow
    ] {
        assert!(s.contains(DIRTY), "{s}");
    }
}

#[test]
fn method_variables_need_their_own_reference_constraint_for_fp_placement() {
    let input = ref_layout_fixture();
    let mut m = generic_class(&input);
    let t = TypeInfo {
        kind: 0x1e,
        ..m.info(1).unwrap()
    };
    assert_ne!(method_reference(&m, 0, t), Some(true)); // class slot
    m.md.generic_containers[0].is_method = true;
    assert_eq!(method_reference(&m, 0, t), Some(true));
    assert_ne!(method_reference(&m, 1, t), Some(true));
    assert_ne!(
        method_reference(&m, 0, TypeInfo { kind: 0x13, ..t }),
        Some(true)
    );
    m.md.types[1].flags |= 0x20;
    assert_ne!(method_reference(&m, 0, t), Some(true)); // interface alone
    m.md.generic_parameters[0].flags = 4;
    assert_eq!(method_reference(&m, 0, t), Some(true));
    m.md.generic_parameters[0].flags |= 8;
    assert_ne!(method_reference(&m, 0, t), Some(true));
}
