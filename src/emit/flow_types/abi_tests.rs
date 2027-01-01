use super::*;
use crate::{
    input::Inputs,
    metadata::{FieldDef, Parameter},
    model::AddressMethods,
    usage::Facts,
};

const RET: u32 = 0xd65f03c0;

// A two-lane, sequential value record with independently measurable
// fields. The test model uses the same registration table as the decoder.
fn fixture(second_offset: u32) -> Inputs {
    let mut elf = crate::native::tests::example();
    elf[0x480..0x48b].copy_from_slice(b"Example.dll");
    let mut put = |p: usize, w: u64| elf[p..p + 8].copy_from_slice(&w.to_le_bytes());
    put(0x530, 5);
    put(0x538, 0x700);
    for (i, kind) in [0x80110000, 0x000c0006, 0x000d0006, 0x00080006, 0xa0110000]
        .into_iter()
        .enumerate()
    {
        put(0x700 + 8 * i, 0x780 + 16 * i as u64);
        put(0x788 + 16 * i, kind);
    }
    put(0x6e0, 24);
    put(0x6f0, 16 | (u64::from(second_offset) << 32));
    Inputs {
        elf,
        metadata: crate::metadata::tests::fixture(31, 4),
    }
}

fn model<'a>(input: &'a Inputs, params: &[i32], ret: i32) -> Model<'a> {
    let mut m = Model::load(input).unwrap();
    let d = &mut m.md.types[0];
    d.flags = 9;
    d.generic_container = -1;
    d.bitfield = 1;
    d.byval_type = 0;
    d.field_count = 2;
    m.md.fields = ["first", "second"]
        .into_iter()
        .map(|name| FieldDef {
            name: name.into(),
            token: 0,
            type_index: 1,
        })
        .collect();
    let f = &mut m.md.methods[0];
    f.flags = 0x16;
    f.generic_container = -1;
    f.parameters = params
        .iter()
        .map(|&ty| Parameter {
            name: "arg".into(),
            token: 0,
            type_index: ty,
        })
        .collect();
    f.return_type = ret;
    m
}

fn analyze(m: &Model<'_>, words: &[u32]) -> (Graph, Types) {
    let bytes = words
        .iter()
        .flat_map(|w| w.to_le_bytes())
        .collect::<Vec<_>>();
    let g = Graph::build(0x4000, &bytes, |p| m.call_mask(p), m.return_mask(0)).unwrap();
    let facts = Facts::default();
    let a = Analysis::new(&g, m, 0, &facts);
    let types = plan(&g, m, 0, &a, &facts);
    (g, types)
}

#[test]
fn phi_with_a_record_projection_requires_every_arm_to_match() {
    let data = fixture(20);
    let m = model(&data, &[0, 3], 1);
    assert_eq!(shape(&m, 0), (SINGLE, 2));
    assert_eq!(shape(&m, 4), (CONFLICT, 1));
    for (arm, expected) in [
        (0x1e2703e2, Some("float")), // FMOV S2,WZR
        (0x9e6703e2, None),          // FMOV D2,XZR
        (0x1e270002, None),          // FMOV S2,W0 is an unknown bitcast
    ] {
        // CBZ W0,other; FMOV S2,S0; B join; other: ...; join: FADD S0,S2,S1
        let (g, types) = analyze(
            &m,
            &[0x34000060, 0x1e204002, 0x14000002, arm, 0x1e212840, RET],
        );
        let phi = g
            .blocks
            .iter()
            .flat_map(|b| &b.phis)
            .find(|p| p.reg == V0 + 2)
            .unwrap();
        assert_eq!(phi.args.len(), 2);
        assert_eq!(types.name(phi.id), expected, "{arm:#x}");
        assert_eq!(types.name(g.steps[4].written(V0).unwrap()), expected);
    }
}

#[test]
fn call_result_needs_complete_unambiguous_layout_and_lane_count() {
    for (offset, ty, expected) in [
        (20, 0, Some("float")),
        (24, 0, None),
        (20, 1, None),
        (20, 4, None),
    ] {
        let data = fixture(offset);
        let mut m = model(&data, &[], 1);
        let mut producer = m.md.methods[0].clone();
        producer.return_type = ty;
        m.md.methods.push(producer);
        m.addresses.push(Some(0x4100));
        m.address_map.insert(0x4100, AddressMethods::Single(1));
        // BL producer; FADD S0,S1,S0. A scalar result cannot define S1.
        let (g, types) = analyze(&m, &[0x94000040, 0x1e202820, RET]);
        assert_eq!(
            types.name(g.steps[1].written(V0).unwrap()),
            expected,
            "{offset} {ty}"
        );
    }
}

#[test]
fn fmov_materializes_a_literal_only_for_a_proven_bit_pattern() {
    let data = fixture(20);
    let m = model(&data, &[1], 1);
    // MOVZ W8,#imm,LSL#16; FMOV S1,W8; FADD S0,S0,S1
    for (word, expected) in [
        (0x52a87688, Some("float")), // 360f
        (0x52aff808, None),          // noncanonical NaN has no folded C# literal
        (0x2a0003e8, None),          // W0 has no known bits
    ] {
        let (g, types) = analyze(&m, &[word, 0x1e270101, 0x1e212800, RET]);
        assert_eq!(
            types.name(g.steps[1].written(V0 + 1).unwrap()),
            expected,
            "{word:#x}"
        );
        assert_ne!(types.name(g.steps[0].written(8).unwrap()), Some("float"));
    }
}

#[test]
fn conversion_separates_source_and_destination_width() {
    let data = fixture(20);
    let m = model(&data, &[2], 1);
    // FADD D0,D0,D0; FCVT S0,D0; RET
    let (g, types) = analyze(&m, &[0x1e602800, 0x1e624000, RET]);
    assert_eq!(types.name(g.steps[0].written(V0).unwrap()), Some("double"));
    assert_eq!(types.name(g.steps[1].written(V0).unwrap()), Some("float"));
}

fn arrays() -> Inputs {
    let mut data = fixture(20);
    // Slot 4 describes Int32[], pointing at the exact Int32 in slot 3.
    data.elf[0x7c0..0x7c8].copy_from_slice(&0x7b0u64.to_le_bytes());
    data.elf[0x7c8..0x7d0].copy_from_slice(&0x1d0000u64.to_le_bytes());
    data.elf[0x7a8..0x7b0].copy_from_slice(&0x0a0000u64.to_le_bytes());
    data
}

#[test]
fn array_length_is_a_typed_load_before_arithmetic_without_phis() {
    let data = arrays();
    // LDR W8,[X0,#24]; ADD W0,W8,#1; RET
    for (source, load, expected) in [
        (4, 0xb9401808, Some("int")),
        (4, 0xb9401408, None), // not the length
        (4, 0xf9400c08, None), // LongLength is not an int
        (4, 0xbd401808, None), // LDR S8 cannot type a GP reader
        (3, 0xb9401808, None), // scalar is not an array
    ] {
        let m = model(&data, &[source], 3);
        let (g, types) = analyze(&m, &[load, 0x11000500, RET]);
        assert_eq!(
            types.name(g.steps[1].written(0).unwrap()),
            expected,
            "{source} {load:x}"
        );
    }
}

#[test]
fn length_declaration_requires_matching_return_width() {
    let data = arrays();
    for (load, result, declaration) in [
        (0xb9401800, 3, "int"),
        (0xf9400c00, 2, "long"),
        (0xf9400c00, 3, "dynamic"),
    ] {
        let m = model(&data, &[4], result);
        let (g, _) = analyze(&m, &[load, RET]);
        let facts = Facts::default();
        let a = Analysis::new(&g, &m, 0, &facts);
        let src = crate::emit::render(&m, &g, 0, facts, a).unwrap().0;
        assert!(src.contains(&format!("    {declaration} __x0_")), "{src}");
    }
}

#[test]
fn inline_copy_to_incompatible_return_blocks_narrowing_before_a_merge() {
    // A value sent through an inlined MOV to a noninteger return site
    // cannot become Int32 merely because one predecessor is a length.
    let mut data = arrays();
    // Slot 1 now names a Boolean result, distinct from the integer register ABI.
    data.elf[0x798..0x7a0].copy_from_slice(&0x20000u64.to_le_bytes());
    let m = model(&data, &[4], 1);
    let (g, types) = analyze(
        &m,
        &[
            0xb9401808, // LDR W8,[X0,#24]
            0x34000068, // CBZ W8,other
            0x2a0803e9, // MOV W9,W8
            0x14000002, // B join
            0x52800009, // other: MOV W9,#0
            0x2a0903e0, // join: MOV W0,W9
            RET,
        ],
    );
    let phi = g
        .blocks
        .iter()
        .flat_map(|b| &b.phis)
        .find(|p| p.reg == 9)
        .unwrap();
    assert_eq!(types.name(phi.id), None);
    assert_eq!(types.name(g.steps[0].written(8).unwrap()), None);
}

#[test]
fn floating_array_loads_use_the_registered_element_and_return_view() {
    for (element, load, result, name) in [
        (12u64, 0xbd402000u32, 1, "float"), // LDR S0,[X0,#32]
        (13, 0xfd401000, 2, "double"),      // LDR D0,[X0,#32]
        (12, 0xbd402000, 2, "dynamic"),     // S0 read as D0
    ] {
        let mut data = arrays();
        data.elf[0x7b8..0x7c0].copy_from_slice(&(element << 16).to_le_bytes());
        data.elf[0x7a8..0x7b0].copy_from_slice(&0x0d0000u64.to_le_bytes());
        let m = model(&data, &[4], result);
        let (g, _) = analyze(&m, &[load, RET]);
        let facts = Facts::default();
        let a = Analysis::new(&g, &m, 0, &facts);
        let src = crate::emit::render(&m, &g, 0, facts, a).unwrap().0;
        assert!(src.contains(&format!("    {name} __v0_")), "{src}");
    }
}

#[test]
fn separate_boxes_keep_the_aggregate_and_float_abi() {
    let data = fixture(20);
    let mut m = model(&data, &[0, 1], 3);
    m.md.methods[0].parameters[1].name = "weight".into();
    let helper = crate::helpers::Helper::new("il2cpp_value_box", 2, true);
    m.helpers.insert(0x4100, helper);
    let prove = |pair, offset: u32, kind, conflict: bool| {
        let (g, _) = analyze(
            &m,
            &[
                0xd10083ff,
                0x4ea21c48, // reserve 32 bytes and preserve S2
                0xf9400280,
                pair,
                0x910023e1,
                0x9400003b, // +8, box the two field parameter
                0xf94002a0,
                0xbd0003e8 | (offset << 8),
                0x910003e1 | (offset << 10),
                0x94000037,
                0x910083ff,
                RET,
            ],
        );
        let mut facts = Facts::default();
        for (at, ty, va) in [(2, 0, 0x710), (6, kind, 0x718)] {
            let id = g.steps[at].written(0).unwrap();
            facts.class_slots.insert(id, va);
            facts.classes.insert(id, ty);
        }
        if conflict {
            facts
                .default_classes
                .push((g.steps[2].written(0).unwrap(), None, "Single"));
        }
        let a = Analysis::new(&g, &m, 0, &facts);
        crate::stack::Plan::for_method(&g, |_| Some(0), Some((&m, &a)), Some(&facts), Some(0))
    };
    let ok = prove(0x2d0107e0, 16, 1, false);
    assert_eq!(ok.boxed_arguments.len(), 2);
    for (pc, n) in [(0x400c, 0), (0x400c, 1), (0x401c, 0)] {
        assert_eq!(ok.action(pc, n), crate::stack::Action::Drop);
    }
    for p in [
        prove(0x2d0103e1, 16, 1, false),
        prove(0x2d0107e0, 12, 1, false),
        prove(0x2d0107e0, 16, 3, false),
        prove(0x2d0107e0, 16, 1, true),
    ] {
        assert!(p.boxed_arguments.is_empty());
        assert_eq!(p.action(0x400c, 0), crate::stack::Action::Keep);
    }
}

#[test]
fn scalar_array_fields_require_a_matching_return_view() {
    let mut data = arrays();
    // Point the array descriptor at the sequential pair of Single fields.
    data.elf[0x7c0..0x7c8].copy_from_slice(&0x780u64.to_le_bytes());
    data.elf[0x7a8..0x7b0].copy_from_slice(&0x0d0000u64.to_le_bytes());
    for (return_type, expected) in [(1, "float"), (2, "dynamic")] {
        let m = model(&data, &[4], return_type);
        let (g, _) = analyze(&m, &[0xbd402400, RET]); // ldr s0,[x0,#36]
        let facts = Facts::default();
        let a = Analysis::new(&g, &m, 0, &facts);
        let src = crate::emit::render(&m, &g, 0, facts, a).unwrap().0;
        assert!(src.contains(&format!("    {expected} __v0_")), "{src}");
    }
}
