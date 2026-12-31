use super::*;
use crate::{
    input::Inputs,
    metadata::{GenericContainer, GenericParameter},
};

fn input(change: Option<(usize, u64)>) -> Inputs {
    let mut elf = crate::native::tests::example();
    elf[0x480..0x48b].copy_from_slice(b"Example.dll");
    let mut put = |addr: usize, word: u64| elf[addr..addr + 8].copy_from_slice(&word.to_le_bytes());
    // Module: token 0x02000001, slot zero is a METHOD pointing at spec 1.
    for (start, words) in [
        (0x418, &[0x700][..]),
        (0x700, &[0x480, 2, 0x4a0]),
        (0x740, &[1, 0x780, 1, 0x7a0]),
        (0x780, &[0x02000001, 1]),
        (0x7a0, &[3, 0x7b0, 1]),
        // Specs C<int>.Do and C<T>.Do, both with no method arguments.
        (0x510, &[2]),
        (0x600, &[0x660, 0x840]),
        (0x840, &[1, 0x850, 0x6b0]),
        (0x540, &[2, 0x820]),
        (0x820, &[0, 0xffffffff, 0xffffffff00000001]),
        // Types 0=int, 1=C, 2=C<int>, 3=T, 4=void.
        (0x530, &[5, 0x860]),
        (0x860, &[0x680, 0x690, 0x6a0, 0x6b0, 0x7e0]),
        (0x688, &[0x80000]),
        (0x698, &[0x120000]),
        (0x6b0, &[0, 0x130000]),
        (0x6d8, &[0x660]),
        (0x7e8, &[0x10000]),
    ] {
        for (i, &word) in words.iter().enumerate() {
            put(start + 8 * i, word)
        }
    }
    if let Some((offset, word)) = change {
        put(offset, word)
    }
    Inputs {
        elf,
        metadata: crate::metadata::tests::fixture(31, 4),
    }
}

fn example(input: &Inputs) -> Model<'_> {
    let mut m = Model::load(input).unwrap();
    let d = &mut m.md.types[0];
    d.flags = 0;
    d.bitfield = 0;
    d.byval_type = 1;
    d.token = 0x02000001;
    d.generic_container = 0;
    m.md.generic_containers = vec![GenericContainer {
        owner: 0,
        is_method: false,
        parameter_start: 0,
        parameter_count: 1,
    }];
    m.md.generic_parameters = vec![GenericParameter {
        owner: 0,
        name: "T".into(),
        constraint_start: 0,
        constraint_count: 0,
        number: 0,
        flags: 0,
    }];
    let f = &mut m.md.methods[0];
    f.slot = u16::MAX;
    f.parameters[0].type_index = 3;
    f.return_type = 4;
    m
}

fn test(
    elf: Option<(usize, u64)>,
    ins: Option<(usize, u32)>,
    edit: impl FnOnce(&mut Model<'_>),
) -> bool {
    let input = input(elf);
    let mut m = example(&input);
    edit(&mut m);
    let mut code = [
        0xf9401288u32, // ldr x8,[x20,#32]
        0xf9406108,    // ldr x8,[x8,#192]
        0xf9400102,    // ldr x2,[x8]
        0xf9400448,    // ldr x8,[x2,#8]
        0xd503201f,    // nop
        0xd63f0100,    // blr x8
        0xd65f03c0,    // ret
    ];
    if let Some((i, w)) = ins {
        code[i] = w;
    }
    let bytes = code
        .into_iter()
        .flat_map(u32::to_le_bytes)
        .collect::<Vec<_>>();
    let g = Graph::build(0x1000, &bytes, |_| 0, 0).unwrap();
    let mut a = Analysis {
        tags: vec![Tag::Unknown; g.uses.len()],
        ..Default::default()
    };
    a.tags[0] = Tag::Value(2);
    a.track(&g);
    let mut facts = Facts::default();
    facts.methods.insert(20, 0);
    facts.specs.insert(20, 0);
    a.bind_context_methods(&g, &m, &facts);
    a.calls.get(&0x1014) == Some(&0) && a.specialized[&0x1014].0.parameters[0].type_index == 0
}

#[test]
fn context_method_requires_closed_owner_and_identity_instantiation() {
    assert!(test(None, None, |_| {}));
    for change in [
        (0x7a0, 2),          // CLASS, not METHOD
        (0x7b0, 2),          // out-of-range spec
        (0x850, 0x680),      // concrete argument in place of VAR
        (0x6b8, 0x20130000), // by-ref VAR
        (0x6b0, 1),          // wrong variable
        (0x6b8, 0x1e0000),   // MVAR, not VAR
        (0x828, 0),          // unexpected method instantiation on the owner
        (0x830, 0),          // unexpected method instantiation on the callee
        (0x6d8, 0x840),      // receiver disagrees with the source spec
    ] {
        assert!(!test(Some(change), None, |_| {}), "{change:x?}");
    }
    assert!(!test(None, None, |m| m.md.methods[0].flags |= 0x10));
    assert!(!test(None, None, |m| m.md.methods[0].return_type = 0));
    assert!(!test(None, None, |m| m.md.generic_parameters[0].owner = 1));
    assert!(!test(None, None, |m| m.md.types[0].flags |= 0x20));
}

#[test]
fn runtime_pointer_chain_needs_exact_loads_and_same_hidden_method() {
    for change in [
        (0, 0xf94012a8), // unrelated owner
        (1, 0xf9405d08), // static_fields
        (2, 0xb9400102), // narrow slot
        (2, 0xf9400502), // adjacent slot
        (3, 0xf9400048), // methodPointer
        (4, 0xf9000260), // store between read and BLR
        (4, 0xaa1303e2), // replace hidden argument
        (4, 0xaa0203e1), // pass MethodInfo as an ordinary argument
        (4, 0xaa0803e1), // method target as argument
        (4, 0xaa1303e0), // untyped receiver
        (5, 0xd61f0100), // BR
        (6, 0xaa0003f3), // void call with live X0
    ] {
        assert!(!test(None, Some(change), |_| {}), "{change:x?}");
    }
}

fn direct_case(fp: bool, tail: bool, change: Option<(usize, u32)>, fixed: bool) -> bool {
    let input = input(fp.then_some((0x688, 0xc0000))); // C<float> or C<int>
    let mut m = example(&input);
    let pc = 0x1014;
    let dst = pc + 0x80;
    m.address_map
        .insert(dst, crate::model::AddressMethods::Single(0));
    let mut ops = [
        0xf9401288u32, // ldr x8,[x20,#32]
        0xf9406108,    // ldr x8,[x8,#192]
        if fp { 0xf9400101 } else { 0xf9400102 },
        0x1e204120, // fmov s0,s9
        0xd503201f,
        if tail { 0x14000020 } else { 0x94000020 },
        0xd65f03c0,
    ];
    if let Some((i, opcode)) = change {
        ops[i] = opcode;
    }
    let data = ops
        .into_iter()
        .flat_map(u32::to_le_bytes)
        .collect::<Vec<_>>();
    let mut g = Graph::build(0x1000, &data, |_| 3, 0).unwrap();
    let mut a = Analysis {
        tags: vec![Tag::Unknown; g.uses.len()],
        ..Default::default()
    };
    a.tags[0] = Tag::Value(2);
    a.track(&g);
    let mut facts = Facts::default();
    facts.methods.insert(20, 0);
    facts.specs.insert(20, 0);
    if fixed {
        facts.fixed_specs.insert(20);
    }
    let before = g.uses.clone();
    a.direct_pairs(&mut g, &m, 0, &facts);
    if a.context_reads.is_empty() {
        assert_eq!(before, g.uses);
        assert!(a.specialized.is_empty());
        return false;
    }
    assert_eq!(a.context_reads.len(), 4);
    assert_eq!(a.specialized[&pc].0.parameters[0].type_index, 0);
    let call = &g.steps[5];
    if fp {
        let arg = g.steps[3].written(crate::graph::V0).unwrap();
        assert_eq!(call.read(1), None);
        assert_eq!(call.read(crate::graph::V0), Some(arg));
        assert_eq!(g.uses[arg as usize], 1);
        assert_eq!(g.uses[g.steps[2].written(1).unwrap() as usize], 0);
    } else {
        assert_eq!(call.read(1), Some(1));
        assert_eq!(g.uses, before);
    }
    true
}

#[test]
fn direct_context_keeps_integer_inputs_and_moves_floating_arguments() {
    for tail in [false, true] {
        for fp in [false, true] {
            assert!(direct_case(fp, tail, None, true), "{fp} {tail}");
            assert!(!direct_case(fp, tail, None, false));
        }
    }
}

#[test]
fn direct_context_refuses_aliases_wrong_width_and_unproven_slots() {
    for (i, ins) in [
        (0, 0xf9401688), // wrong owner offset
        (1, 0xf9405d08), // static storage
        (2, 0xf9400501), // slot 1 is outside the class range
        (2, 0xb9400101), // narrow pointer
        (3, 0x1e604120), // fmov d0,d9
        (3, 0xd503201f), // no definition in the block
        (4, 0xaa0103e3), // hidden input escapes
        (4, 0xaa0803e3), // table escapes
        (4, 0xf900014b), // intervening store
        (4, 0xaa0903e1), // argument clobber
        (4, 0x1e604140), // d0 clobber
        (5, 0x94000021), // not the registered method
    ] {
        assert!(
            !direct_case(true, false, Some((i, ins)), true),
            "{i}: {ins:x}"
        );
    }
    assert!(!direct_case(false, true, Some((2, 0xf9400101)), true));
}
