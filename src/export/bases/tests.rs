use super::*;
use crate::{
    input::Inputs,
    metadata::{GenericContainer, GenericParameter},
};

fn image(argument: u64) -> Inputs {
    let mut elf = crate::native::tests::example();
    elf[0x480..0x48b].copy_from_slice(b"Example.dll");
    let mut put = |at: usize, word: u64| elf[at..at + 8].copy_from_slice(&word.to_le_bytes());
    put(0x530, 20);
    put(0x538, 0x740);
    for i in 0..20 {
        put(0x740 + i * 8, 0x810);
    }
    for (at, word) in [
        (0x7c0, 0x800),
        (0x808, 0x120000), // parent
        (0x818, 0x080000), // int
        (0x7c8, 0x820),
        (0x820, 0x860),
        (0x828, 0x150000), // Parent<A>
        (0x838, 0x130000), // child's type parameter
        (0x860, 0x800),
        (0x868, 0x870),
        (0x870, 1),
        (0x878, 0x880),
        (0x880, argument),
    ] {
        put(at, word);
    }
    Inputs {
        elf,
        metadata: crate::metadata::tests::fixture(31, 4),
    }
}

fn setup(input: &Inputs) -> Model<'_> {
    let mut m = Model::load(input).unwrap();
    let d = &mut m.md.types[0];
    d.bitfield = 0;
    d.flags = 1;
    d.name = "Parent".into();
    d.namespace = "Game.event".into();
    d.parent_type = -1;
    d.generic_container = -1;
    d.declaring_type = -1;
    d.byval_type = 16;
    d.interface_count = 0;
    let mut child = d.clone();
    child.name = "Child".into();
    child.parent_type = 16;
    m.md.types.push(child);
    m
}

#[test]
fn declared_base_kind_and_identity() {
    let input = image(0x810);
    let mut m = setup(&input);
    let base = " : global::Game.@event.Parent";
    assert_eq!(suffix(&m, 1), base);
    m.md.types[0].flags |= 0x100;
    assert_eq!(suffix(&m, 1), "");
    m.md.types[0].flags = 0x21;
    assert_eq!(suffix(&m, 1), "");
    m.md.interfaces = vec![16, 16, 17];
    m.md.types[1].interface_start = 0;
    m.md.types[1].interface_count = 3;
    assert_eq!(suffix(&m, 1), base);
    m.md.types[0].flags = 1;
    m.md.types[0].declaring_type = 1;
    assert_eq!(suffix(&m, 1), "");
    m.md.types[0].declaring_type = -1;
    m.md.types[0].parent_type = 16;
    assert_eq!(suffix(&m, 0), "");
    m.md.types[0].parent_type = -1;
    m.md.types[0].namespace = "System".into();
    m.md.types[0].name = "Object".into();
    assert_eq!(suffix(&m, 1), "");
    m.md.types[0].namespace = "UnityEngine".into();
    assert_eq!(suffix(&m, 1), " : global::UnityEngine.Object");
    m.md.types[1].bitfield = 1;
    assert_eq!(suffix(&m, 1), "");
}

#[test]
fn base_arguments_are_in_scope_and_arity_checked() {
    for (arg, expected) in [(0x810, "int"), (0x830, "T"), (0x820, "")] {
        let input = image(arg);
        let mut m = setup(&input);
        m.md.types[0].name = "Parent`1".into();
        m.md.types[0].generic_container = 0;
        m.md.types[1].parent_type = 17;
        m.md.types[1].generic_container = 1;
        m.md.generic_containers = (0..2)
            .map(|owner| GenericContainer {
                owner,
                is_method: false,
                parameter_count: 1,
                parameter_start: 1 - owner,
            })
            .collect();
        m.md.generic_parameters = vec![GenericParameter {
            owner: 1,
            name: "T".into(),
            number: 0,
            flags: 0,
            constraint_start: 0,
            constraint_count: 0,
        }];
        if expected.is_empty() {
            assert_eq!(suffix(&m, 1), "");
        } else {
            assert_eq!(
                suffix(&m, 1),
                format!(" : global::Game.@event.Parent<{expected}>")
            );
        }
        if arg == 0x830 {
            m.md.generic_parameters[0].owner = 0;
            assert_eq!(suffix(&m, 1), "");
        }
        m.md.generic_containers[0].parameter_count = 2;
        assert_eq!(suffix(&m, 1), "");
    }
}

fn dispatch(input: &Inputs) -> Model<'_> {
    let mut m = setup(input);
    let method = &mut m.md.methods[0];
    method.flags = 0x1c4;
    method.slot = 0;
    method.generic_container = -1;
    method.return_type = 3;
    method.parameters[0].type_index = 3;
    let mut child = method.clone();
    child.declaring_type = 1;
    child.flags = 0xc4;
    m.md.methods.push(child);
    m.addresses = vec![Some(0x1500), Some(0x1600)];
    m.image_of_type = vec![0, 0];
    for (i, d) in m.md.types.iter_mut().enumerate() {
        d.method_start = i as u32;
        d.method_count = 1;
        d.vtable_start = i as u32;
        d.vtable_count = 1;
    }
    m.md.vtable_methods = vec![0x6000_0001, 0x6000_0003];
    m
}

#[test]
fn class_dispatch_uses_real_slots_and_signatures() {
    let input = image(0x810);
    let mut m = dispatch(&input);
    assert!(m.signature(0).starts_with("protected virtual int Do("));
    assert!(m.signature(1).starts_with("protected override int Do("));
    m.md.methods[1].flags |= 0x20;
    assert!(
        m.signature(1)
            .starts_with("protected sealed override int Do(")
    );
    m.md.methods[0].flags |= 0x20;
    assert_eq!(m.dispatch_modifier(0), None); // final newslot, e.g. interface implementation
    assert_eq!(m.dispatch_modifier(1), None);
    m.md.methods[0].flags = 0x1c4;
    m.md.methods[1].flags = 0xc4;
    m.md.vtable_methods[1] = 0x6000_0001;
    assert_eq!(m.dispatch_modifier(1), None);
    m.md.vtable_methods[1] = 0x6000_0003;
    m.md.methods[0].parameters[0].type_index = 16;
    assert_eq!(m.dispatch_modifier(1), None);
    m.md.methods[0].parameters[0].type_index = 3;
    m.md.types[0].declaring_type = 1;
    assert_eq!(m.dispatch_modifier(1), None); // the exporter omits this parent
    m.md.types[0].declaring_type = -1;
    m.md.types[0].flags |= 0x100;
    assert_eq!(m.dispatch_modifier(0), None);
    assert_eq!(m.dispatch_modifier(1), None);
}

#[test]
fn abstract_and_interface_declarations_are_not_missing_implementations() {
    let input = image(0x810);
    let mut m = dispatch(&input);
    m.md.types[0].flags |= 0x80;
    m.md.methods[0].flags |= 0x400;
    m.md.vtable_methods[0] = 1;
    m.addresses[0] = None;
    assert!(m.is_abstract_declaration(0));
    assert_eq!(m.dispatch_modifier(0), Some("abstract "));
    assert_eq!(m.dispatch_modifier(1), Some("override "));
    m.md.types[1].flags |= 0x80;
    m.md.methods[1].flags |= 0x400;
    m.md.vtable_methods[1] = 1;
    m.addresses[1] = None;
    assert_eq!(m.dispatch_modifier(1), Some("abstract override "));
    m.md.types[0].flags |= 0x20;
    m.md.methods[0].flags = 0x5c6;
    m.md.types[0].vtable_count = 0;
    assert_eq!(m.dispatch_modifier(0), Some(""));
    assert_eq!(m.dispatch_modifier(1), None);
    m.md.methods[0].flags |= 0x10;
    assert!(!m.is_abstract_declaration(0));
    m.md.methods[0].flags = 0x1c6;
    assert!(!m.is_abstract_declaration(0));
}

#[test]
fn direct_base_calls_require_the_nearest_unique_concrete_implementation() {
    use crate::model::AddressMethods;
    let mut input = image(0x810);
    // An additional non-generic type between Parent and Child.
    for (at, word) in [
        (0x550, 3),
        (0x560, 3),
        (0x7d0, 0x840u64),
        (0x840, 2),
        (0x848, 0x120000),
    ] {
        input.elf[at..at + 8].copy_from_slice(&word.to_le_bytes());
    }
    let mut m = dispatch(&input);
    m.address_map.insert(0x1500, AddressMethods::Single(0));
    assert!(!m.direct_base(1, 0, 0x1500)); // dynamic arguments would not compile
    for f in &mut m.md.methods {
        f.parameters.clear();
    }
    assert!(m.direct_base(1, 0, 0x1500));
    assert!(!m.direct_base(1, 0, 0x1504));
    assert!(!m.direct_base(1, 1, 0x1600));
    m.address_map
        .insert(0x1500, AddressMethods::Shared(vec![0, 1]));
    assert!(!m.direct_base(1, 0, 0x1500));
    m.address_map.insert(0x1500, AddressMethods::Single(0));
    let mut middle = m.md.types[1].clone();
    middle.name = "Middle".into();
    middle.byval_type = 18;
    middle.method_start = 2;
    middle.method_count = 0;
    middle.vtable_start = 2;
    m.md.types.push(middle);
    m.image_of_type.push(0);
    m.md.types[1].parent_type = 18;
    m.md.vtable_methods.push(0x6000_0001);
    assert!(m.direct_base(1, 0, 0x1500)); // no intervening declaration
    let mut hidden = m.md.methods[1].clone();
    hidden.declaring_type = 2;
    hidden.flags = 0x84;
    hidden.slot = u16::MAX;
    m.md.methods.push(hidden);
    m.md.types[2].method_count = 1;
    m.addresses.push(Some(0x1700));
    m.address_map.insert(0x1700, AddressMethods::Single(2));
    assert!(!m.direct_base(1, 0, 0x1500));
    assert_eq!(m.dispatch_modifier(1), None);
    m.md.methods[2].flags = 0xc4;
    m.md.methods[2].slot = 0;
    m.md.vtable_methods[2] = 0x6000_0005;
    assert!(!m.direct_base(1, 0, 0x1500));
    assert!(m.direct_base(1, 2, 0x1700));
    m.md.types[2].parent_type = 18; // cycle
    assert_eq!(m.dispatch_modifier(1), None);
}

#[test]
fn avoid_unavailable_and_external_accessor_overrides() {
    let input = image(0x810);
    let mut m = dispatch(&input);
    m.addresses[0] = None;
    assert_eq!(m.dispatch_modifier(1), None);
    m.addresses[0] = Some(0x1500);
    m.md.methods[0].flags = 0x1c5;
    assert_eq!(m.dispatch_modifier(1), None); // protected internal within assembly
    let mut other = m.md.images[0].clone();
    other.name = "UnityEngine.Example.dll".into();
    m.md.images.push(other);
    m.image_of_type[0] = 1;
    assert_eq!(m.dispatch_modifier(1), Some("override "));
    m.md.methods[0].flags |= 0x800;
    assert_eq!(m.dispatch_modifier(1), None);
}
