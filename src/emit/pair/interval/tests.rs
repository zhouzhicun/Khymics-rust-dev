use super::*;
use crate::{
    input::Inputs,
    metadata::{FieldDef, GenericContainer, Parameter},
    model::AddressMethods,
    usage::Facts,
};

fn fixture(kind: u64) -> Inputs {
    let mut elf = crate::native::tests::example();
    elf[0x480..0x48b].copy_from_slice(b"Example.dll");
    let mut put = |p: usize, v: u64| elf[p..p + 8].copy_from_slice(&v.to_le_bytes());
    put(0x530, 7);
    put(0x538, 0x700);
    put(0x6f0, 0);
    for (n, (data, tag)) in [
        (0, 0x80110000),
        (0, 0x80000),
        (0, kind << 16),
        (0x7a0, 0x1d0000),
        (0, 0x180000),
        (0x820, 0x80150000),
        (0, 0x10000),
    ]
    .into_iter()
    .enumerate()
    {
        put(0x700 + 8 * n, 0x780 + 16 * n as u64);
        put(0x780 + 16 * n, data);
        put(0x788 + 16 * n, tag);
    }
    for (p, w) in [
        (0x820, 0x780),
        (0x828, 0x838),
        (0x838, 1),
        (0x840, 0x848),
        (0x848, 0x7a0),
    ] {
        put(p, w);
    }
    Inputs {
        elf,
        metadata: crate::metadata::tests::fixture(31, 4),
    }
}

fn model<'a>(input: &'a Inputs, name: &str) -> Model<'a> {
    let mut m = Model::load(input).unwrap();
    m.md.images[0].name = "mscorlib.dll".into();
    let d = &mut m.md.types[0];
    d.flags = 8;
    d.bitfield = 1;
    d.generic_container = 0;
    d.field_count = 2;
    d.byval_type = 0;
    d.namespace = "System".into();
    d.name = name.into();
    let mut helper = d.clone();
    helper.generic_container = -1;
    helper.name = "ThrowHelper".into();
    m.md.types.push(helper);
    m.image_of_type.push(0);
    m.md.generic_containers = vec![GenericContainer {
        owner: 0,
        is_method: false,
        parameter_start: 0,
        parameter_count: 1,
    }];
    m.md.fields = [4, 1]
        .into_iter()
        .map(|type_index| FieldDef {
            type_index,
            token: 0,
            name: Default::default(),
        })
        .collect();
    let f = &mut m.md.methods[0];
    f.flags = 0x16;
    f.name = "Slice".into();
    f.return_type = 5;
    f.parameters = [("data", 3), ("start", 1), ("length", 1)]
        .into_iter()
        .map(|(n, type_index)| Parameter {
            name: n.into(),
            type_index,
            token: 0,
        })
        .collect();
    let mut throw = f.clone();
    throw.declaring_type = 1;
    throw.name = "ThrowArgumentOutOfRangeException".into();
    throw.return_type = 6;
    throw.parameters.clear();
    m.md.methods.push(throw);
    m.address_map
        .insert(0x41c4, AddressMethods::Single(m.md.methods.len() - 1));
    m
}

fn emit(m: &Model<'_>, words: &[u32]) -> String {
    let bytes = [0xf81f0ffe]
        .into_iter() // str lr,[sp,#-16]!
        .chain(words.iter().copied())
        .chain([0xf84107fe, 0xd65f03c0]) // restore lr and return
        .flat_map(u32::to_le_bytes)
        .collect::<Vec<_>>();
    let g = Graph::build(0x40fc, &bytes, |t| m.call_mask(t), m.return_mask(0)).unwrap();
    let facts = Facts::default();
    let a = crate::infer::Analysis::new(&g, m, 0, &facts);
    crate::emit::render(m, &g, 0, facts, a).unwrap().0
}

// Static Slice(T[] data, int start, int length) with independent snapshots.
const WORDS: [u32; 21] = [
    0xaa0003f6, 0xaa0203f3, 0x93407c34,
    0xb4000176, // preserve array/length, sign-extend start, cbz array
    0xb9401ac8, 0x6b140108, 0x54000063, // length - start; b.lo fail
    0x6b13011f, 0x54000062, // remaining >= length
    0xaa1f03e0, 0x94000027, // fail
    0x8b1402c8, 0x91008100, 0x14000007, // array + start + 32
    0x2a140268, 0x34000068, // null input requires (length | start) == 0
    0xaa1f03e0, 0x94000020, 0xaa1f03e0, 0xaa1f03f3, // default
    0xaa1303e1, // join
];

#[test]
fn checked_interval_keeps_null_and_unsigned_range_tests() {
    for (name, kind, shift, label) in [
        ("Span`1", 5, 0, "System.Span<byte>"),
        ("ReadOnlySpan`1", 8, 2, "System.ReadOnlySpan<int>"),
    ] {
        let data = fixture(kind);
        let m = model(&data, name);
        let mut code = WORDS;
        code[11] |= shift << 10;
        if shift != 0 {
            code[14] = 0x2a130288; // commuted OR
        }
        let s = emit(&m, &code);
        assert!(s.contains(&format!("return new {label}(")), "{s}");
        assert!(
            s.contains(" is null") && s.contains(".Length") && s.contains("(uint)"),
            "{s}"
        );
        assert_eq!(s.matches("ThrowArgumentOutOfRangeException()").count(), 2);
        assert!(!s.contains("Native."), "{s}");
    }
}

#[test]
fn interval_refuses_unproven_extent_type_or_extra_address_uses() {
    let data = fixture(5);
    let mut m = model(&data, "Span`1");
    for (i, word) in [
        (2, 0xd3407c34),  // zero extension instead of signed element index
        (3, 0xb4000173),  // unrelated null test
        (4, 0xb94016c8),  // not the array length
        (5, 0x6b130108),  // subtract wrong offset
        (6, 0x5400006b),  // signed b.lt
        (7, 0x6b14011f),  // compare remaining to wrong quantity
        (8, 0x54000068),  // wrong inclusive boundary
        (11, 0x8b140ac8), // stride four on byte array
        (11, 0x8b1302c8), // scale the count
        (12, 0x91006100), // incorrect header size
        (13, 0xf9000000), // address escapes
        (14, 0x0a140268), // AND cannot prove both operands zero
        (17, 0x94000021), // unknown failure target
        (19, 0xd2800033), // nonzero null result length
        (20, 0xaa1403e1), // return start instead of count
    ] {
        let mut code = WORDS;
        code[i] = word;
        assert!(
            !emit(&m, &code).contains("return new System.Span"),
            "mutation {i}"
        );
    }
    let mut escaped = WORDS.to_vec();
    escaped.push(0xf90002c0); // str x0,[x22] also observes the address phi
    assert!(emit(&m, &escaped).contains("Native.FromWords"));
    m.md.methods.last_mut().unwrap().name = "Other".into();
    assert!(emit(&m, &WORDS).contains("Native.FromWords"));
    m.md.methods.last_mut().unwrap().name = "ThrowArgumentOutOfRangeException".into();
    m.md.images[0].name = "Other.dll".into();
    assert!(emit(&m, &WORDS).contains("Native.FromWords"));
}

#[test]
fn same_stride_does_not_establish_the_array_element_type() {
    let mut data = fixture(5);
    data.elf[0x7b0..0x7b8].copy_from_slice(&0x7f0u64.to_le_bytes());
    data.elf[0x7f8..0x800].copy_from_slice(&0x00040000u64.to_le_bytes()); // sbyte[]
    let m = model(&data, "Span`1");
    assert!(emit(&m, &WORDS).contains("Native.FromWords"));
}
