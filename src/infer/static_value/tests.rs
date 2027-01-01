use super::*;

fn body(
    g: &Graph,
    storage: i64,
    bits: u8,
    lanes: u8,
    bss: impl Fn(u64) -> bool,
) -> Option<(Id, i64)> {
    super::body(g, storage, GetterShape::Aggregate(bits, lanes), bss)
}

#[test]
fn scalar_getter_requires_exact_abi_result_and_no_other_operations() {
    for (kind, load, expected) in [
        (8, 0xb9403140, true),  // ldr w0,[x10,#48]
        (10, 0xf9401940, true), // ldr x0,[x10,#48]
        (12, 0xbd403140, true),
        (13, 0xfd401940, true),
        (8, 0xbd403140, false), // float ABI
        (8, 0xb9403141, false), // wrong destination
        (8, 0xb9403160, false), // class, not storage
        (8, 0xb9003140, false), // store
        (8, 0xf9401940, false), // wrong width
    ] {
        let mut words = code(2, 32);
        words[15] = load;
        let check = |words: &[u32]| {
            super::body(&graph(words), 176, GetterShape::Scalar(kind), |_| true).map(|r| r.1)
        };
        assert_eq!(check(&words), expected.then_some(48));
        words.insert(16, 0x94000020);
        assert!(check(&words).is_none());
    }
}

fn code(lanes: u8, bits: u8) -> Vec<u32> {
    // x21 and x22 hold a slot pointer and a publication flag page.
    let mut words = vec![
        0xf81e0ffe,
        0xa9015bf5,
        0x90000016,
        0x90000015,
        0x394002c9,
        0xf9400ab5,
        0x370000c9,
        0x90000000,
        0xf9400800,
        0x94000020,
        0x52800029,
        0x390002c9,
        0xf94002ab,
        0xa9415bf5,
        0xf940596a,
        if bits == 32 { 0x2d410540 } else { 0x6d410540 },
    ];
    match (lanes, bits) {
        (3, 32) => words.push(0xbd401142),
        (4, 32) => words.push(0x2d420d42),
        (3, 64) => words.push(0xfd401142),
        (4, 64) => words.push(0x6d420d42),
        _ => {}
    }
    words.extend([0xf84207fe, 0xd65f03c0]);
    words
}
fn graph(words: &[u32]) -> Graph {
    let raw = words
        .iter()
        .flat_map(|x| x.to_le_bytes())
        .collect::<Vec<_>>();
    Graph::build(0x1000, &raw, |_| 1, 15 << 32).unwrap()
}
#[test]
fn return_lanes_must_cover_exactly_one_flat_record() {
    for bits in [32, 64] {
        for lanes in [2, 3, 4] {
            let words = code(lanes, bits);
            let g = graph(&words);
            let (id, off) = body(&g, 176, bits, lanes, |a| a == 0x1000).unwrap();
            assert_eq!(off, i64::from(bits / 4));
            assert_eq!(Some(id), g.steps[12].written(11));
            assert_eq!(body(&g, 176, bits, lanes, |_| false), None);
            assert_eq!(body(&g, 184, bits, lanes, |_| true), None);
            assert_eq!(
                body(&g, 176, bits, if lanes == 2 { 3 } else { 2 }, |_| true),
                None
            );
            assert_eq!(body(&g, 176, 96 - bits, lanes, |_| true), None);
        }
    }
}

#[test]
fn reject_wrong_slot_spills_outputs_gaps_and_extra_effects() {
    for (i, w) in [
        (0, 0xf81f0ffe),  // smaller frame
        (1, 0xa9015bf6),  // not distinct
        (4, 0x394002a9),  // flag read through a different page register
        (10, 0x52800033), // clobber an unsaved x19
        (7, 0xb0000000),  // resolver uses a different page
        (8, 0xf9400c00),  // or offset
        (12, 0xf94006ab), // wrong class slot
        (13, 0xa94157f6), // swapped restore
        (14, 0xf940598a), // unrelated base
        (15, 0x2d410940), // noncontiguous return bank
        (16, 0xbd401542), // gap
        (16, 0xbd401143), // wrong last lane
        (16, 0xbd401162), // wrong base
        (16, 0xbd001142), // store
        (17, 0xf84107fe), // partial deallocation
    ] {
        let mut words = code(3, 32);
        words[i] = w;
        assert_eq!(body(&graph(&words), 176, 32, 3, |_| true), None, "word {i}");
    }
    let mut words = code(4, 64);
    words.insert(16, 0xd503201f);
    assert_eq!(body(&graph(&words), 176, 64, 4, |_| true), None);
}

#[test]
fn an_inline_tail_can_use_a_different_register_but_needs_the_same_base() {
    let g = graph(&[0xbd40114b, 0xd65f03c0]); // ldr s11,[x10,#16]
    let s = &g.steps[0];
    assert!(tail_read(s, 10, 8, 4, 3, false));
    for (id, start, width, lanes, abi) in [
        (10, 8, 4, 3, true),
        (10, 4, 4, 3, false),
        (11, 8, 4, 3, false),
        (10, 0, 8, 3, false),
        (10, 8, 4, 4, false),
    ] {
        assert!(!tail_read(s, id, start, width, lanes, abi));
    }
}

#[test]
fn a_high_pair_must_be_completed_by_the_missing_low_lanes() {
    let g = graph(&[0x2d40ad0c, 0xbd40010d]);
    let base = g.steps[0].read(8).unwrap();
    let (at, first) = remaining_lanes(4, 4, 3, 1).unwrap();
    assert_eq!((at, first), (0, 0));
    assert!(continuation(&g.steps[1], base, at, 4, 3, false));
    assert!(!continuation(&g.steps[1], base, at + 4, 4, 3, false));
    assert!(!continuation(&g.steps[1], base, at, 4, 4, false));
    assert_eq!(remaining_lanes(24, 8, 4, 2), Some((8, 0)));
    assert_eq!(remaining_lanes(8, 4, 4, 1), None);
    assert_eq!(remaining_lanes(8, 4, 2, 0), None);
}
