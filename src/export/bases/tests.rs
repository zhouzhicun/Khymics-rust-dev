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
