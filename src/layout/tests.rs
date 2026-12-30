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
    let mut f = m.md.methods[0].clone();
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
    assert!(!accepts(&m, 7)); // twelve bytes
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
        assert!(!crate::specialize::register_call(&m, &f));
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
    assert!(!constructed(&m).contains_key(&(Some(0), vec![3])));
    let signature = crate::specialize::class_call(&m, ctx.declaration, 0, &ctx.arguments).unwrap();
    assert_eq!(signature.return_type, 3);
    assert!(context_type(&m, 0, 1).is_none());
    m.md.generic_parameters[0].owner = 1;
    assert!(context_type(&m, 0, 0).is_none());
    m.md.generic_parameters[0].owner = 0;
    m.md.types[0].flags = 0;
    assert!(context_type(&m, 0, 0).is_none());
}
