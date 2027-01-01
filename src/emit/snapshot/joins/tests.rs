use super::*;
use crate::{
    infer::Analysis, input::Inputs, metadata::Parameter, model::AddressMethods, usage::Facts,
};

const RET: u32 = 0xd65f03c0;
const NULL: u32 = 0xaa1f03f3;

fn input() -> Inputs {
    let mut elf = crate::native::tests::example();
    elf[0x480..0x48b].copy_from_slice(b"Example.dll");
    let mut put = |at: usize, v: u64| elf[at..at + 8].copy_from_slice(&v.to_le_bytes());
    put(0x530, 5);
    put(0x538, 0x700);
    for (i, bits) in [0x0e0000, 0x080000, 0x120000, 0x1c0000, 0x200e0000]
        .into_iter()
        .enumerate()
    {
        put(0x700 + 8 * i, 0x780 + 16 * i as u64);
        put(0x788 + 16 * i, bits);
    }
    Inputs {
        elf,
        metadata: crate::metadata::tests::fixture(31, 4),
    }
}
fn parameter(ty: i32) -> Parameter<'static> {
    Parameter {
        name: format!("arg{ty}").into(),
        type_index: ty,
        token: 0,
    }
}
fn model(input: &Inputs) -> Model<'_> {
    let mut m = Model::load(input).unwrap();
    let d = &mut m.md.types[0];
    d.flags = 1;
    d.generic_container = -1;
    d.declaring_type = -1;
    d.byval_type = 2;
    d.bitfield = 0;
    d.method_start = 0;
    d.method_count = 1;
    let f = &mut m.md.methods[0];
    f.flags = 0x16;
    f.generic_container = -1;
    f.return_type = 0;
    f.parameters = (0..3).map(parameter).collect();
    m
}
fn graph(m: &Model<'_>, words: &[u32]) -> Graph {
    let code = words
        .iter()
        .flat_map(|w| w.to_le_bytes())
        .collect::<Vec<_>>();
    Graph::build(0x4000, &code, |p| m.call_mask(p), m.return_mask(0)).unwrap()
}
fn hints(m: &Model<'_>, g: &Graph) -> (Option<String>, EdgeValues) {
    let facts = Facts::default();
    let a = Analysis::new(g, m, 0, &facts);
    let mut w = Writer::new(m, g, 0, facts, a);
    let mut edges = EdgeValues::new();
    w.plan_references(&mut edges, false, false);
    let phi = g
        .blocks
        .iter()
        .flat_map(|b| &b.phis)
        .find(|p| p.reg == 19)
        .unwrap();
    (w.reference_joins.remove(&phi.id), edges)
}
fn diamond(other: u32) -> [u32; 6] {
    // CBZ W1,other; MOV X19,X0; B join; other: ...; join: MOV X0,X19; RET.
    [0x34000061, 0xaa0003f3, 0x14000002, other, 0xaa1303e0, RET]
}
#[test]
fn replace_only_the_proven_full_width_zero_phi_edge() {
    let input = input();
    let m = model(&input);
    for arm in [NULL, 0xd2800013] {
        let g = graph(&m, &diamond(arm));
        let (ty, edges) = hints(&m, &g);
        assert_eq!(ty.as_deref(), Some("string"));
        assert_eq!(edges.len(), 1);
        assert!(
            edges
                .iter()
                .any(|(&(pc, _), v)| pc == 0x400c && v == "null")
        );
    }
    for arm in [0x2a1f03f3, 0xaa0203f3, 0xaa0303f3, 0xd2800033] {
        // A W copy, a different class, a missing definition, a nonzero word.
        let g = graph(&m, &diamond(arm));
        assert_eq!(hints(&m, &g), (None, EdgeValues::new()), "{arm:#x}");
    }
}

#[test]
fn loop_carried_copies_need_a_typed_entry_and_no_escaping_reader() {
    let input = input();
    let mut m = model(&input);
    let loop_body = |extra| {
        [
            0xaa0003f3, // MOV X19,X0
            0x340000a1, // CBZ W1,exit
            0xaa1303f4, // MOV X20,X19
            extra, 0xaa1403f3, // MOV X19,X20
            0x17fffffc, // backedge
            0xaa1303e0, RET,
        ]
    };
    for (extra, expected) in [
        (0xd503201f, Some("string")),
        (0x91000683, None),
        (0xeb02029f, None),
    ] {
        // NOP, pointer arithmetic, raw comparison with a second reference.
        let g = graph(&m, &loop_body(extra));
        assert_eq!(hints(&m, &g).0.as_deref(), expected, "{extra:#x}");
    }
    m.md.methods[0].parameters[0].type_index = 4; // ref string
    let g = graph(&m, &loop_body(0xd503201f));
    assert_eq!(hints(&m, &g).0, None);
}

#[test]
fn typed_call_reader_rejects_hidden_overload_and_byref_formal() {
    let input = input();
    let mut m = model(&input);
    m.md.methods[0].return_type = 1;
    let mut callee = m.md.methods[0].clone();
    callee.name = "Read".into();
    callee.parameters = vec![parameter(0)];
    m.md.methods.push(callee.clone());
    m.md.types[0].method_count = 2;
    m.address_map.insert(0x4100, AddressMethods::Single(1));
    m.addresses.push(Some(0x4100));
    let mut code = diamond(NULL).to_vec();
    code.insert(5, 0x9400003b);
    let read = |m: &Model<'_>| hints(m, &graph(m, &code)).0;
    assert_eq!(read(&m).as_deref(), Some("string"));
    m.md.methods[1].parameters[0].type_index = 4;
    assert_eq!(read(&m), None);
    m.md.methods[1].parameters[0].type_index = 0;
    callee.parameters[0].type_index = 3;
    m.md.methods.push(callee);
    m.md.types[0].method_count = 3;
    assert_eq!(read(&m), None);
}

#[test]
fn internal_reference_name_requires_a_valid_shared_image() {
    let input = input();
    let mut m = model(&input);
    m.md.types[0].flags = 0;
    m.md.types[0].namespace = "Widgets".into();
    m.md.types[0].name = "View".into();
    let name = |m: &Model<'_>| {
        let g = graph(m, &[RET]);
        let a = Analysis::new(&g, m, 0, &Facts::default());
        Writer::new(m, &g, 0, Facts::default(), a).result_name(m.info(2).unwrap())
    };
    assert_eq!(name(&m).as_deref(), Some("global::Widgets.View"));
    m.md.types[0].generic_container = 0;
    assert_eq!(name(&m), None);
    m.md.types[0].generic_container = -1;
    m.md.types[0].name = "<Invoke>d__1".into();
    assert_eq!(name(&m), None);
    m.md.types[0].name = "View".into();
    m.image_of_type[0] = usize::MAX;
    assert_eq!(name(&m), None);
    m.image_of_type[0] = 0;
    m.md.types.push(m.md.types[0].clone());
    m.md.images.push(m.md.images[0].clone());
    m.image_of_type.push(1);
    m.md.methods[0].declaring_type = 1;
    assert_eq!(name(&m), None);
}

#[test]
fn interface_return_needs_metadata_and_does_not_change_call_conversions() {
    let input = input();
    let mut m = model(&input);
    let dst = m.info(2).unwrap();
    let mut implementation = m.md.types[0].clone();
    implementation.name = "View".into();
    implementation.parent_type = -1;
    m.md.types.push(implementation);
    m.md.types[0].flags |= 0x20;
    let t = TypeInfo {
        data: 1,
        definition: Some(1),
        ..dst
    };
    assert!(!returns_as(&m, t, dst));
    m.md.interfaces = vec![2];
    m.md.types[1].interface_start = 0;
    m.md.types[1].interface_count = 1;
    assert!(returns_as(&m, t, dst));
    assert!(!accepts(&m, t, dst));
    assert!(!returns_as(
        &m,
        t,
        TypeInfo {
            by_ref: true,
            ..dst
        }
    ));
    m.md.types[0].flags &= !0x20;
    assert!(!returns_as(&m, t, dst));
}

#[test]
fn closed_receiver_must_prove_binding_abi_and_the_real_property_row() {
    use crate::metadata::{GenericContainer, GenericParameter, PropertyDef};
    let mut data = input();
    // Slots 0,1,2,3,4 model string, int, List<T>, List<string> and !0.
    for (offset, value) in [
        (0x7b0, 0x830u64),
        (0x7b8, 0x150000),
        (0x7c0, 0),
        (0x7c8, 0x130000),
        (0x830, 0x7a0),
        (0x838, 0x848),
        (0x848, 1),
        (0x850, 0x858),
        (0x858, 0x780),
    ] {
        data.elf[offset..offset + 8].copy_from_slice(&value.to_le_bytes());
    }
    let mut m = model(&data);
    m.md.images[0].name = "mscorlib.dll".into();
    let d = &mut m.md.types[0];
    d.namespace = "System.Collections.Generic".into();
    d.name = "List`1".into();
    d.generic_container = 0;
    d.method_start = 1;
    d.method_count = 1;
    d.property_start = 0;
    d.property_count = 1;
    m.md.generic_containers = vec![GenericContainer {
        owner: 0,
        is_method: false,
        parameter_start: 0,
        parameter_count: 1,
    }];
    m.md.generic_parameters = vec![GenericParameter {
        owner: 0,
        number: 0,
        name: "T".into(),
        flags: 0,
        constraint_start: 0,
        constraint_count: 0,
    }];
    m.md.properties = vec![PropertyDef {
        name: "Item".into(),
        get: 0,
        set: -1,
        attributes: 0,
        token: 0x17000001,
    }];
    m.md.methods[0].parameters = vec![parameter(3), parameter(1)];
    let mut f = m.md.methods[0].clone();
    f.name = "get_Item".into();
    f.flags = 0x9e6;
    f.parameters = vec![parameter(1)];
    f.return_type = 4;
    m.md.methods.push(f.clone());
    m.address_map.insert(0x4100, AddressMethods::Single(1));
    m.addresses.push(Some(0x4100));
    let test = |m: &Model<'_>| {
        let g = graph(m, &[0x94000040, RET]);
        let facts = Facts::default();
        let a = Analysis::new(&g, m, 0, &facts);
        let w = Writer::new(m, &g, 0, facts, a);
        let s = &g.steps[0];
        let t = m.info(3).unwrap();
        (
            w.typed_consumer(s, 0, t).is_some(),
            w.accessor(s, 1, "items", &["index".into()]),
        )
    };
    assert_eq!(
        test(&m),
        (true, Some("items[unchecked((int)(index))]".into()))
    );
    let specialized = |m: &Model<'_>, result, suffix: &str| {
        let g = graph(m, &[0x94000040, RET]);
        let facts = Facts::default();
        let mut a = Analysis::new(&g, m, 0, &facts);
        let mut sig = m.md.methods[1].owned_signature();
        sig.return_type = result;
        a.specialized
            .insert(g.steps[0].ins.pc, (sig, suffix.to_owned()));
        let mut w = Writer::new(m, &g, 0, facts, a);
        let call = &g.steps[0];
        w.at = 0;
        let bound = w.typed_consumer(call, 0, m.info(3).unwrap()).is_some();
        // A signature alone cannot anchor the result of a dynamic
        // receiver. Once the exact receiver has a typed declaration,
        // the closed result should survive the return edge too.
        assert_eq!(w.reference_snapshot(call, 0, 0), None);
        w.reference_types.insert(call.read(0).unwrap(), 3);
        assert_eq!(
            w.reference_snapshot(call, 0, 0).as_deref(),
            bound.then_some("string")
        );
        bound
    };
    assert!(specialized(&m, 0, ""));
    assert!(!specialized(&m, 1, ""));
    assert!(!specialized(&m, 0, "<string>"));
    m.md.properties[0].get = 1;
    assert!(!specialized(&m, 0, ""));
    assert_eq!(test(&m), (false, None));
    m.md.properties[0].get = 0;
    m.md.generic_parameters[0].owner = 1;
    assert_eq!(test(&m), (false, None));
    m.md.generic_parameters[0].owner = 0;
    m.md.methods[1].flags &= !0x20;
    assert_eq!(test(&m), (false, None));
    m.md.methods[1].flags |= 0x20;
    m.md.methods.push(f);
    m.md.types[0].method_count = 2;
    assert_eq!(test(&m), (false, None));
}

#[test]
fn static_generic_argument_requires_an_unambiguous_closed_specialization() {
    let input = input();
    let mut m = model(&input);
    let mut f = m.md.methods[0].clone();
    f.name = "Read".into();
    f.parameters = vec![parameter(0)];
    f.generic_container = 0;
    m.md.types[0].method_count = 2;
    m.md.methods.push(f.clone());
    m.address_map.insert(0x4100, AddressMethods::Single(1));
    m.addresses.push(Some(0x4100));
    let check = |m: &Model<'_>, ty: i32, suffix: &str| {
        let g = graph(m, &[0x94000040, RET]);
        let facts = Facts::default();
        let mut a = Analysis::new(&g, m, 0, &facts);
        let mut resolved = m.md.methods[1].owned_signature();
        resolved.generic_container = -1;
        resolved.parameters[0].type_index = ty;
        a.specialized
            .insert(g.steps[0].ins.pc, (resolved, suffix.to_owned()));
        Writer::new(m, &g, 0, facts, a)
            .typed_consumer(&g.steps[0], 0, m.info(0).unwrap())
            .is_some()
    };
    assert!(check(&m, 0, "<string>"));
    assert!(!check(&m, 3, "<object>"));
    assert!(!check(&m, 0, ""));
    m.md.methods[1].parameters[0].type_index = 4;
    assert!(!check(&m, 0, "<string>"));
    m.md.methods[1].parameters[0].type_index = 0;
    m.md.methods.push(f);
    m.md.types[0].method_count = 3;
    assert!(!check(&m, 0, "<string>"));
}

#[test]
fn object_store_join_needs_reference_evidence_on_every_non_null_edge() {
    let accepts = |args: &[(Option<usize>, Id)]| {
        object_join(args, |id| match id {
            0 => Some(false),
            1 | 2 => Some(true),
            _ => None,
        })
    };
    assert!(accepts(&[(Some(2), 0), (Some(4), 1)]));
    assert!(accepts(&[(Some(2), 1), (Some(4), 2)]));
    assert!(!accepts(&[(Some(2), 0), (Some(4), 0)]));
    assert!(!accepts(&[(Some(2), 1), (Some(4), 3)]));
    assert!(!accepts(&[(None, 1), (Some(4), 2)]));
}

#[test]
fn a_private_instance_field_anchors_a_receiver_only_within_its_declaration() {
    for (attr, own, store, expected) in [
        (1, true, false, true), // private
        (1, false, false, false),
        (1, true, true, true),
        (0x21, true, false, true), // initonly
        (0x21, true, true, false),
        (0x11, true, false, false), // static
        (0x41, true, false, false), // literal
        (6, false, false, true),    // public
    ] {
        let mut data = input();
        data.elf[0x798..0x7a0].copy_from_slice(&(0x80000u64 + attr).to_le_bytes());
        data.elf[0x6f0..0x6f4].copy_from_slice(&16u32.to_le_bytes());
        let mut m = model(&data);
        m.md.types[0].field_start = 0;
        m.md.types[0].field_count = 1;
        m.md.fields = vec![crate::metadata::FieldDef {
            name: "state".into(),
            token: 0,
            type_index: 1,
        }];
        m.md.methods[0].parameters = vec![parameter(2), parameter(1)];
        if !own {
            m.md.types.push(m.md.types[0].clone());
            m.md.methods[0].declaring_type = 1;
        }
        let g = graph(&m, &[if store { 0xb9001001 } else { 0xb9401001 }, RET]);
        let facts = Facts::default();
        let a = Analysis::new(&g, &m, 0, &facts);
        let w = Writer::new(&m, &g, 0, facts, a);
        assert_eq!(
            w.field_consumer(0, 0, m.info(2).unwrap()).is_some(),
            expected,
            "{attr} {own} {store} {}",
            g.dump()
        );
    }
}

fn two_strings() -> Inputs {
    let mut data = input();
    data.elf[0x788..0x790].copy_from_slice(&0x0e0001u64.to_le_bytes());
    data.elf[0x6f0..0x6f8].copy_from_slice(&(16u64 | 24 << 32).to_le_bytes());
    data.elf[0x6e0..0x6e4].copy_from_slice(&32u32.to_le_bytes());
    data
}

fn string_model(input: &Inputs) -> Model<'_> {
    let mut m = model(input);
    m.md.types[0].field_start = 0;
    m.md.types[0].field_count = 2;
    m.md.fields = ["first", "second"]
        .into_iter()
        .map(|name| crate::metadata::FieldDef {
            name: name.into(),
            token: 0,
            type_index: 0,
        })
        .collect();
    m.md.methods[0].parameters = vec![parameter(2), parameter(1)];
    m
}

#[test]
fn joined_read_preserves_both_field_choices_and_rejects_nonexact_loads() {
    let data = two_strings();
    let m = string_model(&data);
    for (other, op, ok) in [
        (0x91006008, 0xf9400100, true),  // LDR X0,[X8]
        (0x91006008, 0xb9400100, false), // partial access
        (0x91006008, 0xf9400500, false), // nonzero displacement
        (0x91006008, 0xf9000100, false), // store
        (0x91007008, 0xf9400100, false), // inside second
    ] {
        let g = graph(&m, &[0x34000061, 0x91004008, 0x14000002, other, op, RET]);
        let facts = Facts::default();
        let a = Analysis::new(&g, &m, 0, &facts);
        let src = crate::emit::render(&m, &g, 0, facts, a).unwrap().0;
        assert_eq!(
            src.contains(".first") && src.contains(".second"),
            ok,
            "{src}"
        );
        if ok {
            assert!(
                !src.contains("Native.") && !src.contains("dynamic"),
                "{src}"
            );
        }
    }
}

#[test]
fn field_choice_cannot_cross_effects_escape_or_change_the_selected_type() {
    let data = two_strings();
    for (before, after, protected, accepted) in [
        (0x52800061, RET, false, true),         // an independent constant
        (0xf9000401, RET, false, false),        // store
        (0x94000050, RET, false, false),        // call
        (0xb9400008, RET, false, false),        // another definition
        (0xf9400003, RET, false, false),        // possibly throwing read
        (0x52800061, 0xaa0803e2, false, false), // escaped pointer
        (0x52800061, RET, true, false),
    ] {
        let m = string_model(&data);
        let g = graph(
            &m,
            &[
                0x34000081, 0x91004008, before, 0x14000002, 0x91006008, 0xf9400100, after, RET,
            ],
        );
        let facts = Facts::default();
        let a = Analysis::new(&g, &m, 0, &facts);
        let mut w = Writer::new(&m, &g, 0, facts, a);
        let phi = g
            .blocks
            .iter()
            .flat_map(|b| &b.phis)
            .find(|p| p.reg == 8)
            .unwrap()
            .id;
        w.plan_references(&mut EdgeValues::new(), false, protected);
        assert_eq!(
            w.reference_joins.contains_key(&phi),
            accepted,
            "{}",
            g.dump()
        );
    }
    let mut m = string_model(&data);
    m.md.fields[1].type_index = 2;
    let g = graph(
        &m,
        &[
            0x34000061, 0x91004008, 0x14000002, 0x91006008, 0xf9400100, RET,
        ],
    );
    let facts = Facts::default();
    let a = Analysis::new(&g, &m, 0, &facts);
    assert!(
        crate::emit::render(&m, &g, 0, facts, a)
            .unwrap()
            .0
            .contains("Native.ldr8")
    );
}

#[test]
fn integer_slot_and_comparison_must_agree_with_the_enum_word() {
    let data = input();
    let m = model(&data);
    let proof = |word| {
        let g = graph(&m, &[0xb9401008, word, RET]);
        let facts = Facts::default();
        let a = Analysis::new(&g, &m, 0, &facts);
        let w = Writer::new(&m, &g, 0, facts, a);
        w.enum_readers(0, 8, m.info(2).unwrap())
    };
    assert!(proof(0x7100051f)); // CMP W8,#1
    assert!(!proof(0xf100051f)); // CMP X8,#1
    assert!(!proof(0x11000500)); // ADD W0,W8,#1
    assert!(!proof(0x6b01011f)); // CMP W8,W1
}

#[test]
fn instance_call_requires_the_full_primitive_field_on_this() {
    let mut data = two_strings();
    data.elf[0x798..0x7a0].copy_from_slice(&0x080001u64.to_le_bytes());
    let mut m = string_model(&data);
    m.md.fields[0].type_index = 1;
    m.md.methods[0].flags = 6;
    m.md.methods[0].parameters.clear();
    let mut primitive = m.md.types[0].clone();
    primitive.name = "Int32".into();
    primitive.namespace = "System".into();
    primitive.byval_type = 1;
    primitive.bitfield = 1;
    primitive.field_count = 0;
    primitive.method_start = 1;
    primitive.method_count = 1;
    m.md.types.push(primitive);
    let mut f = m.md.methods[0].clone();
    f.name = "ToString".into();
    f.declaring_type = 1;
    m.md.methods.push(f);
    m.address_map.insert(0x4100, AddressMethods::Single(1));
    m.addresses.push(Some(0x4100));
    let check = |m: &Model<'_>, word| {
        let g = graph(m, &[word, 0x9400003f, RET]);
        let facts = Facts::default();
        let a = Analysis::new(&g, m, 0, &facts);
        let w = Writer::new(m, &g, 0, facts, a);
        w.primitive_receiver(&g.steps[1], 1)
    };
    assert_eq!(check(&m, 0x91004000).as_deref(), Some("this.first"));
    // STR W1,[X0,#16]! writes the field and leaves its address in X0.
    assert_eq!(check(&m, 0xb8010c01).as_deref(), Some("this.first"));
    assert_eq!(check(&m, 0x91004400), None); // partial
    assert_eq!(check(&m, 0x91006000), None); // string
    m.md.methods[1].parameters.push(parameter(1));
    assert_eq!(check(&m, 0x91004000), None);
}
