use super::*;
use crate::{
    helpers::Helper,
    input::Inputs,
    metadata::{GenericContainer, GenericParameter},
};

// Single virtual Read<T>() with one MethodSpec, Read<int>().
fn bound(words: &[u32], interface: bool, mutate: impl FnOnce(&mut Model<'_>)) -> bool {
    let mut elf = crate::native::tests::example();
    elf[0x480..0x48b].copy_from_slice(b"Example.dll");
    let mut put = |addr: usize, n: u64| elf[addr..addr + 8].copy_from_slice(&n.to_le_bytes());
    put(0x530, 5);
    put(0x538, 0x700);
    for (i, t) in [0x680, 0x690, 0x6a0, 0x6b0, 0x750].into_iter().enumerate() {
        put(0x700 + i * 8, t);
    }
    put(0x750, 0x690);
    put(0x758, 0x1d0000); // 4: int[]; slot 3 is !!0[]
    put(0x640, 0xffff_ffff_0000_0000);
    put(0x670, 0x690);
    put(0x688, 0x120000); // reference
    put(0x698, 0x080000); // int
    put(0x6a0, 0);
    put(0x6a8, 0x1e0000); // !!0
    let pair = Inputs {
        elf,
        metadata: crate::metadata::tests::fixture(31, 4),
    };
    let mut m = Model::load(&pair).unwrap();
    let d = &mut m.md.types[0];
    d.bitfield = 0;
    d.flags = if interface { 0x20 } else { 0 };
    d.byval_type = 0;
    d.generic_container = -1;
    d.vtable_start = 0;
    d.vtable_count = 1;
    d.method_count = 1;
    m.md.vtable_methods = vec![0x60000001];
    m.md.generic_containers = vec![GenericContainer {
        owner: 0,
        is_method: true,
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
    let method = &mut m.md.methods[0];
    method.name = "Read".into();
    method.flags = 0x46;
    method.generic_container = 0;
    method.return_type = 2;
    method.slot = 0;
    method.parameters.clear();
    let mut caller = method.clone();
    caller.name = "Caller".into();
    caller.return_type = 1;
    caller.generic_container = -1;
    m.md.methods.push(caller);
    let lookup = 0x1000 + 6 * 4 + 0x200;
    m.helpers.insert(
        lookup,
        Helper::new("il2cpp_codegen_get_interface_invoke_data", 3, true),
    );
    let resolver = 0x1000 + (if interface { 9 } else { 6 }) * 4 + 0x280;
    m.helpers.insert(
        resolver,
        Helper::new("il2cpp_codegen_get_generic_virtual_method", 2, true),
    );
    mutate(&mut m);
    let bytes = words
        .iter()
        .copied()
        .flat_map(u32::to_le_bytes)
        .collect::<Vec<_>>();
    let g = Graph::build(0x1000, &bytes, |addr| m.call_mask(addr), 1).unwrap();
    let mut facts = Facts::default();
    let spec = if interface {
        g.steps[3].written(21)
    } else {
        g.steps[1].written(1)
    }
    .unwrap();
    facts.methods.insert(spec, 0);
    facts.specs.insert(spec, 0);
    let a = Analysis::new(&g, &m, 1, &facts);
    let site = g.steps[if interface { 16 } else { 10 }].ins.pc;
    if !a.calls.contains_key(&site) {
        assert!(!a.specialized.contains_key(&site));
        return false;
    }
    assert_eq!(a.calls[&site], 0);
    let (signature, suffix) = &a.specialized[&site];
    assert_eq!(suffix, "<int>");
    assert_eq!(
        signature.return_type,
        if m.md.methods[0].return_type == 3 {
            4
        } else {
            1
        }
    );
    true
}

#[test]
fn generic_class_call_requires_receiver_slot_and_matching_spec() {
    let words = [
        0xaa0003f3, 0xf94002e1, // receiver x19, spec x1
        0x7940a029, 0xf9400268, // slot, klass
        0x8b091108, 0xf940a100, // klass + slot * 16 + 320
        0x940000a0, 0xaa0003e1, 0xf9400428, // resolve, hidden MethodInfo, pointer
        0xaa1303e0, 0xd63f0100, 0xd65f03c0,
    ];
    assert!(bound(&words, false, |_| {}));
    assert!(!bound(&words, false, |m| m.md.vtable_methods[0] = 1));
    for (i, word) in [
        (2, 0x7940a829), // offset 84
        (2, 0x7940a049), // another MethodInfo
        (3, 0xf9400288), // other receiver
        (4, 0x8b090d08), // wrong stride
        (5, 0xf9409d00), // methodPointer in place of method
        (7, 0xaa1403e1), // wrong hidden argument
        (8, 0xf9400028), // methodPointer rather than virtualMethodPointer
        (9, 0xaa1403e0), // another call receiver
    ] {
        let mut changed = words;
        changed[i] = word;
        assert!(!bound(&changed, false, |_| {}), "{i}");
    }
}

const TAIL: [u32; 17] = [
    0xa9bf7bf3, 0xa9bf57f4, 0xaa0003f3, 0xf94002f5, // frame, receiver, spec
    0xf94012a1, 0x7940a2a2, 0x94000080, // lookup
    0xf9400400, 0xaa1503e1, 0x940000a0, // pair.method, spec, resolver
    0xaa0003e1, 0xf9400428, 0xaa1303e0, 0xd503201f, // MethodInfo, target, receiver
    0xa8c157f4, 0xa8c17bf3, 0xd61f0100, // restore and BR
];
#[test]
fn generic_tail_keeps_the_hidden_result_and_caller_contract() {
    let words = TAIL;
    assert!(bound(&words, true, |_| {}));
    assert!(!bound(&words, true, |m| m.md.methods[1].return_type = 0));
    for (i, word) in [
        (7, 0xf9400000),  // wrong half of pair
        (8, 0xaa1403e1),  // wrong spec
        (10, 0xaa1503e1), // original spec rather than resolver result
        (11, 0xf9400028), // wrong pointer
        (13, 0xf9000261), // store after reading target
        (15, 0xd503201f), // missing LR restore
    ] {
        let mut changed = words;
        changed[i] = word;
        assert!(!bound(&changed, true, |_| {}), "{i}");
    }
}

#[test]
fn an_array_return_must_close_against_the_actual_spec() {
    let array = |m: &mut Model<'_>| {
        m.md.methods[0].return_type = 3;
        m.md.methods[1].return_type = 4;
    };
    assert!(bound(&TAIL, true, array));
    assert!(!bound(&TAIL, true, |m| {
        array(m);
        m.md.generic_parameters[0].owner = 1;
    }));
    assert!(!bound(&TAIL, true, |m| {
        array(m);
        m.md.methods[1].return_type = 3;
    }));
}
