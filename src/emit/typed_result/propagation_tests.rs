use super::*;
use crate::infer::Analysis;
use crate::{input::Inputs, metadata::GenericContainer, model::AddressMethods, usage::Facts};

// Two closed instantiations share the same Pair`2 definition. Give
// them different argument lists in the native registration, so a lookup
// keyed only by the definition (or by the rendered name) cannot pass.
fn fixture(second: u64) -> Inputs {
    let mut elf = crate::native::tests::example();
    elf[0x480..0x48b].copy_from_slice(b"Example.dll");
    let mut put = |p: usize, v: u64| elf[p..p + 8].copy_from_slice(&v.to_le_bytes());
    let types = [
        (0, 0x120000),     // Pair<T,U>
        (1, 0x80110000),   // Point
        (0x790, 0x1d0000), // Point[]
        (0, 0x0c0000),     // float
        (0x830, 0x150000), // Pair<Point[], second>
        (0x870, 0x150000), // Pair<float, Point[]>
        (0, 0x130000),     // !0
        (0, 0x200c0000),   // ref float
        (0x800, 0x1d0000), // cycle in the element pointer
        (1, 0x130000),     // !1
    ];
    put(0x530, types.len() as u64);
    put(0x538, 0x700);
    put(0x550, 2);
    put(0x560, 2);
    for (i, (data, tag)) in types.into_iter().enumerate() {
        put(0x700 + i * 8, 0x780 + i as u64 * 16);
        put(0x780 + i * 16, data);
        put(0x788 + i * 16, tag);
    }
    for (base, a, b) in [(0x830, 0x7a0, second), (0x870, 0x7b0, 0x7a0)] {
        put(base, 0x780);
        put(base + 8, base as u64 + 24);
        put(base + 24, 2);
        put(base + 32, base as u64 + 40);
        put(base + 40, a);
        put(base + 48, b);
    }
    Inputs {
        elf,
        metadata: crate::metadata::tests::fixture_with_value_type(),
    }
}

fn model(data: &Inputs) -> Model<'_> {
    let mut m = Model::load(data).unwrap();
    for (i, t) in m.md.types.iter_mut().enumerate() {
        t.namespace = "Shapes".into();
        t.name = if i == 0 { "Pair`2" } else { "Point" }.into();
        t.flags = 1;
        t.bitfield = i as u32;
        t.generic_container = if i == 0 { 0 } else { -1 };
        t.declaring_type = -1;
        t.byval_type = i as i32;
    }
    m.md.generic_containers = vec![GenericContainer {
        owner: 0,
        is_method: false,
        parameter_start: 0,
        parameter_count: 2,
    }];
    let f = &mut m.md.methods[0];
    f.flags = 0x16;
    f.declaring_type = 1;
    f.generic_container = -1;
    f.parameters.clear();
    f.return_type = 4;
    m.addresses[0] = Some(0x4100);
    m.address_map.insert(0x4100, AddressMethods::Single(0));
    m
}

#[test]
fn class_substitution_uses_the_variable_owner_and_ordinal() {
    let data = fixture(0x7b0);
    let mut m = model(&data);
    m.md.generic_parameters = (0..2)
        .map(|number| crate::metadata::GenericParameter {
            owner: 0,
            number,
            name: format!("T{number}"),
            flags: 0,
            constraint_start: 0,
            constraint_count: 0,
        })
        .collect();
    let method = &mut m.md.methods[0];
    method.declaring_type = 0;
    method.parameters.push(crate::metadata::Parameter {
        name: "first".into(),
        type_index: 6,
        token: 0,
    });
    method.return_type = 9;
    let signature = |m: &Model<'_>, ty| {
        let f = crate::specialize::class_signature(m, ty, 0)?;
        Some((f.parameters.first()?.type_index, f.return_type))
    };
    assert_eq!(signature(&m, 4), Some((2, 3)));
    assert_eq!(signature(&m, 5), Some((3, 2)));
    m.md.generic_parameters[0].owner = 1;
    assert_eq!(signature(&m, 4), None);
    m.md.generic_parameters[0].owner = 0;
    m.md.generic_parameters[1].number = 0;
    assert_eq!(signature(&m, 4), None);
}

fn name(m: &Model<'_>, index: u32) -> Option<String> {
    m.public_name(m.info(index)?)
}

const FORWARD: &str = "global::Shapes.Pair<global::Shapes.Point[], float>";
const REVERSE: &str = "global::Shapes.Pair<float, global::Shapes.Point[]>";

#[test]
fn closed_instances_preserve_registered_argument_order_and_array_rank() {
    let data = fixture(0x7b0);
    let mut m = model(&data);
    assert_eq!(name(&m, 4).as_deref(), Some(FORWARD));
    assert_eq!(name(&m, 5).as_deref(), Some(REVERSE));
    assert_eq!(name(&m, 0), None);
    m.md.types[1].flags = 0;
    assert_eq!(name(&m, 4), None);
}

#[test]
fn reject_open_byref_cyclic_and_unregistered_generic_arguments() {
    for second in [0x7e0, 0x7f0, 0x800, 0x820, 0] {
        let data = fixture(second);
        let m = model(&data);
        assert_eq!(name(&m, 4), None, "argument at {second:#x}");
        assert_eq!(name(&m, 5).as_deref(), Some(REVERSE));
    }
}

#[test]
fn generic_owner_kind_arity_and_spelling_must_agree() {
    let data = fixture(0x7b0);
    for (owner, method, count, spelling) in [
        (1, false, 2, "Pair`2"),
        (0, true, 2, "Pair`2"),
        (0, false, 1, "Pair`2"),
        (0, false, 2, "Pair`1"),
        (0, false, 2, "Not-Valid`2"),
    ] {
        let mut m = model(&data);
        let c = &mut m.md.generic_containers[0];
        c.owner = owner;
        c.is_method = method;
        c.parameter_count = count;
        m.md.types[0].name = spelling.into();
        assert_eq!(name(&m, 4), None, "{owner} {method} {count} {spelling}");
    }
}

#[test]
fn homogeneous_result_requires_the_whole_register_window() {
    let data = fixture(0x7b0);
    let mut m = model(&data);
    let members = ["x".to_string(), "y".to_string()];
    let mask = bit(V0) | bit(V0 + 1);
    assert_eq!(
        hfa_name(&m, 1, mask, Some(&members)).as_deref(),
        Some("global::Shapes.Point")
    );
    for wrong in [bit(V0), bit(V0) | bit(V0 + 2), mask | bit(0)] {
        assert_eq!(hfa_name(&m, 1, wrong, Some(&members)), None);
    }
    assert_eq!(hfa_name(&m, 1, mask, None), None);
    assert_eq!(hfa_name(&m, 4, mask, Some(&members)), None);
    m.md.types[1].flags = 0;
    assert_eq!(hfa_name(&m, 1, mask, Some(&members)), None);
}

fn graph(words: &[u32], result: u128) -> Graph {
    let bytes = words
        .iter()
        .flat_map(|w| w.to_le_bytes())
        .collect::<Vec<_>>();
    Graph::build(0x4000, &bytes, |_| 0, result).unwrap()
}

#[test]
fn snapshot_requires_the_exact_closed_call_and_return_types() {
    let data = fixture(0x7b0);
    let mut m = model(&data);
    let g = graph(&[0x94000040, 0xd65f03c0], 1);
    let reader = |model: &Model<'_>, ty| {
        let facts = Facts::default();
        let a = Analysis::new(&g, model, 0, &facts);
        let w = Writer::new(model, &g, 0, facts, a);
        w.reference_snapshot(&g.steps[0], 0, ty)
    };
    assert_eq!(reader(&m, 4).as_deref(), Some(FORWARD));
    assert_eq!(reader(&m, 5), None);
    let mut callee = m.md.methods[0].clone();
    callee.return_type = 5;
    m.md.methods.push(callee);
    m.address_map.insert(0x4100, AddressMethods::Single(1));
    assert_eq!(reader(&m, 5), None);
    m.md.methods[0].return_type = 5;
    assert_eq!(reader(&m, 5).as_deref(), Some(REVERSE));
}

#[test]
fn scalar_copy_needs_a_complete_move_and_consistent_lane_width() {
    let data = fixture(0x7b0);
    let mut m = model(&data);
    m.md.methods[0].return_type = 3;
    m.md.methods[0].parameters.push(crate::metadata::Parameter {
        type_index: 3,
        token: 0,
        name: "a".into(),
    });
    for (copy, op, expected) in [
        (0x4ea01c01, 0x1e212820, Some("float")), // MOV V1.16B,V0.16B and FADD S0,S1,S1
        (0x4ea01c01, 0x1e612820, None),          // D1 aliases S1 with conflicting width
        (0x4ea21c01, 0x1e212820, None),          // ORR with two different inputs
        (0x0ea01c01, 0x1e212820, None),          // 64-bit copy
    ] {
        let g = graph(&[copy, op, 0xd65f03c0], bit(V0));
        let a = Analysis::new(&g, &m, 0, &Facts::default());
        let types = flow_types::plan(&g, &m, 0, &a, &Facts::default());
        let id = g.steps[0].written(V0 + 1).unwrap();
        assert_eq!(types.name(id), expected, "{copy:#x} {op:#x}");
    }
}

#[test]
fn outgoing_abi_requires_a_closed_generic_reference_and_spare_context_register() {
    use crate::metadata::Parameter;
    let data = fixture(0x7b0);
    let mut m = model(&data);
    let parameter = Parameter {
        name: "a".into(),
        type_index: 4,
        token: 0,
    };
    m.md.methods[0].parameters = vec![parameter.clone(); 7];
    assert_eq!(m.outgoing_stack(0x4100), Some(0));
    m.md.methods[0].parameters.push(parameter.clone());
    assert_eq!(m.outgoing_stack(0x4100), None);
    m.md.methods[0].parameters = vec![parameter.clone()];
    m.md.types[0].bitfield = 1;
    assert_eq!(m.outgoing_stack(0x4100), None);
    let open = fixture(0x7e0);
    let mut m = model(&open);
    m.md.methods[0].parameters = vec![parameter];
    assert_eq!(m.outgoing_stack(0x4100), None);
}
