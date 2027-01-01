use super::*;
use crate::{
    infer::Analysis,
    input::Inputs,
    metadata::{FieldDef, Parameter},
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
    for (i, kind) in [0x80110000, 0x000c0006, 0x000d0006, 0x00080006, 0x1d0000]
        .into_iter()
        .enumerate()
    {
        put(0x700 + 8 * i, 0x780 + 16 * i as u64);
        put(0x788 + 16 * i, kind);
    }
    put(0x7c0, 0x780);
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
    d.name = "Point".into();
    d.namespace = "Test".into();
    d.declaring_type = -1;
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

fn render(words: &[u32], offset: u32) -> String {
    let data = fixture(offset);
    let m = model(&data, &[4], 1);
    let bytes = words
        .iter()
        .flat_map(|w| w.to_le_bytes())
        .collect::<Vec<_>>();
    let g = Graph::build(0x4000, &bytes, |p| m.call_mask(p), m.return_mask(0)).unwrap();
    let facts = Facts::default();
    let a = Analysis::new(&g, &m, 0, &facts);
    crate::emit::render(&m, &g, 0, facts, a).unwrap().0
}
const PAIR: [u32; 11] = [
    0xb9401809, // ldr w9,[x0,#24]
    0xaa1f03f4, // mov x20,xzr
    0x91009015, // add x21,x0,#36
    0xeb09029f, // cmp x20,x9
    0x540000c2, // b.hs exit
    0xd503201f, // nop
    0x2d7f86a0, // ldp s0,s1,[x21,#-4]
    0x91000694, // add x20,x20,#1
    0x910022b5, // add x21,x21,#8
    0x17fffffa, // b cmp
    RET,
];
#[test]
fn two_contiguous_lanes_require_private_cursor_and_exact_induction() {
    let ok = render(&PAIR, 20);
    assert!(ok.contains("].first") && ok.contains("].second"), "{ok}");
    for (i, word) in [
        (8, 0x910032b5), // stride disagrees with record
        (7, 0x91000a94), // counter step != 1
        (7, 0x11000694), // truncated counter
        (5, 0xaa1503f1), // pointer escapes
        (6, 0x2d4006a0), // second lane crosses into the next element
        (6, 0x6d7f86a0), // double lanes
        (2, 0x91009415), // misaligned start
        (2, 0x9100a015), // different base index
    ] {
        let mut words = PAIR;
        words[i] = word;
        let bad = render(&words, 20);
        assert!(!bad.contains("].first"), "{word:#x} {bad}");
    }
    assert!(!render(&PAIR, 21).contains("].first"));
}

#[test]
fn high_word_of_length_is_shifted_in_a_64_bit_register() {
    let mut words = [
        0xb9401808, 0xb2607fe9, 0x8b088129, 0xf100053f, 0x5400004b, 0x2a1f03e0, RET,
    ];
    let good = render(&words, 20);
    assert!(good.contains("1L) << 32"), "{good}");
    words[2] = 0x8b087d29; // shift by 31
    assert!(!render(&words, 20).contains("1L) << 32"));
}

#[test]
fn post_index_stores_preserve_lane_order_and_reject_bank_reinterpretation() {
    let mut words = [
        0xb9401809, // ldr w9,[x0,#24]
        0xaa1f03f4, // mov x20,xzr
        0x91008015, // add x21,x0,#32
        0xeb09029f, // cmp x20,x9
        0x540000c2, // b.hs exit
        0x1e202800, // fadd s0,s0,s0
        0x1e213801, // fsub s1,s0,s1
        0x2c8106a0, // stp s0,s1,[x21],#8
        0x91000694, // add x20,x20,#1
        0x17fffffa, // b cmp
        RET,
    ];
    let good = render(&words, 20);
    assert!(
        matches!((good.find("].first ="),good.find("].second =")),(Some(a),Some(b)) if a<b),
        "{good}"
    );
    words[6] = 0x1e613801; // fsub d1,d0,d1
    assert!(!render(&words, 20).contains("].first ="));
}
