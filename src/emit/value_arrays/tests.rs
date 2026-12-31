use super::*;
fn graph(words: &[u32]) -> Graph {
    let raw = words
        .iter()
        .copied()
        .chain([0xd65f03c0])
        .flat_map(u32::to_le_bytes)
        .collect::<Vec<_>>();
    Graph::build(0x1000, &raw, |_| 0, 0).unwrap()
}

#[test]
fn contiguous_transfer_requires_two_disjoint_chunks_of_the_same_value() {
    let g = graph(&[0xfc42c280, 0xbd403681, 0xfd001260, 0xbd002a61]);
    let (from, offset, width, src) = span(&g.steps[..2], true).unwrap();
    let (to, start, size, dst) = span(&g.steps[2..4], false).unwrap();
    assert_eq!((from, offset, width), (20, 44, 12));
    assert_eq!((to, start, size), (19, 32, 12));
    assert_eq!(src, dst);
    for second in [
        0xbd403661, // different array
        0xbd403281, // overlap
        0xbd403a81, // gap
        0xbd003681, // store
        0xbc40c681, // writeback
    ] {
        let g = graph(&[0xfc42c280, second]);
        assert!(span(&g.steps[..2], true).is_none(), "{second:08x}");
    }
    let g = graph(&[0xfc42c280, 0xbd403681, 0xfd001260, 0xbd002a62]);
    assert_ne!(
        span(&g.steps[..2], true).unwrap().3,
        span(&g.steps[2..4], false).unwrap().3
    );
}

#[test]
fn post_index_must_write_every_field_before_advancing_one_record() {
    let p = Phi {
        reg: 24,
        id: 24,
        args: vec![],
    };
    let g = graph(&[0x2d3f0700, 0xbc00c702]);
    assert_eq!(
        writeback(&g.steps[..2], &p, 8),
        Some((12, [V0, V0 + 1, V0 + 2].map(Id::from)))
    );
    assert!(writeback(&g.steps[..2], &p, 4).is_none());
    for (a, b) in [
        (0x2d3f0700, 0xbc010702), // wrong stride
        (0x2d3f0700, 0xbc00c6e2), // wrong pointer
        (0x2d3f0700, 0xbd000302), // no writeback
        (0x2d3f8700, 0xbc00c702), // gap or overlap
        (0x6d3f0700, 0xbc00c702), // doubles
    ] {
        let g = graph(&[a, b]);
        assert!(writeback(&g.steps[..2], &p, 8).is_none());
    }
}

#[test]
fn length_keeps_only_original_low_bits_and_rejects_partial_fields() {
    use crate::arm64::Bitfield;
    for n in 1..32 {
        let w = 0x3300_0001 | ((32 - n) << 16) | ((31 - n) << 10);
        let field = Bitfield::from_word(w).unwrap();
        for old in [0, 1, 7, u32::MAX] {
            let lo = old & ((1 << n) - 1);
            let text = inserted_length(field, old.into(), "Count()").unwrap();
            assert_eq!(text, format!("unchecked(((uint)(Count()) << {n}) | {lo}U)"));
            for x in [0u32, 1, 0x8000_0000, u32::MAX] {
                assert_eq!(field.eval(x.into(), old.into()), u64::from((x << n) | lo));
            }
        }
    }
    for w in [0x331f_7501, 0x3300_7901, 0xb37c_0c20, 0x531f_7917] {
        let field = Bitfield::from_word(w).unwrap();
        assert!(inserted_length(field, 0, "x").is_none());
    }
}
