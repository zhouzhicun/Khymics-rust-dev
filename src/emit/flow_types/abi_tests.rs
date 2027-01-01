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
