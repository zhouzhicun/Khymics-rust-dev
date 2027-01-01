//! Confirm the width and upper bound of NewFull's dimension loop in
//! addition to the unambiguous il2cpp_array_new_full export anchor.
use super::*;

pub(super) fn body(n: &Native<'_>, entry: u64) -> bool {
    let Some(end) = n.function_end(entry) else {
        return false;
    };
    let Some(size) = end.checked_sub(entry) else {
        return false;
    };
    let Some(bytes) = n.bytes_at(entry, size.min(512) as usize) else {
        return false;
    };
    let words: Vec<_> = bytes
        .as_chunks::<4>()
        .0
        .iter()
        .map(|v| u32::from_le_bytes(*v))
        .collect();
    verifies_shape(&words, size / 4)
}

// Match the saved klass / lengths registers before the first call. The
// exported API establishes their roles; the loop alone is not an identity.
fn verifies_shape(words: &[u32], body_words: u64) -> bool {
    let Some(stop) = words.iter().position(|w| w >> 26 == 0b100101) else {
        return false;
    };
    let entry = &words[..stop];
    words.windows(9).enumerate().any(|(i, w)| {
        if i <= stop || !rank_loop(w) {
            return false;
        }
        let fail = i as u64 + 4 + u64::from((w[4] >> 5) & 0x7ffff);
        let lengths = (w[1] >> 16) & 31;
        let rank = w[6] & 31;
        fail < body_words
            && (19..=29).contains(&lengths)
            && entry.contains(&(0xaa0103e0 | lengths))
            && words[stop..i].iter().any(|&b| {
                let klass = (b >> 5) & 31;
                b & 0xffc0001f == 0x39400000 | rank
                    && (19..=29).contains(&klass)
                    && klass != lengths
                    && entry.contains(&(0xaa0003e0 | klass))
            })
    })
}

fn rank_loop(w: &[u32]) -> bool {
    let &[one, copy, load, shift, check, mul, dec, add, back] = w else {
        return false;
    };
    let product = one & 31;
    let pointer = copy & 31;
    let length = load & 31;
    let limit = shift & 31;
    let count = dec & 31;
    let mut seen = 0u32;
    for reg in [product, pointer, length, limit, count] {
        if reg == 31 || seen & (1 << reg) != 0 {
            return false;
        }
        seen |= 1 << reg;
    }
    // product=1; p=lengths; do { n=*p; if (n>>31) overflow();
    // product*=n; --rank; ++p; } while(rank);
    one == 0x52800020 | product
        && copy & !0x1f0000 == 0xaa0003e0 | pointer
        && (copy >> 16) & 31 != 31
        && load == 0xf9400000 | pointer << 5 | length
        && shift == 0xd35ffc00 | length << 5 | limit
        && check & 0xff00001f == 0xb5000000 | limit
        && (5..0x40000).contains(&((check >> 5) & 0x7ffff))
        && mul == 0x9b007c00 | product << 16 | length << 5 | product
        && dec == 0xf1000400 | count << 5 | count
        && add == 0x91002000 | pointer << 5 | pointer
        && back == 0x54ffff41
}

#[test]
fn only_the_zero_bounds_adapter_to_new_full_with_native_word_lengths() {
    let w = Wrapper {
        target: 0,
        end: 8,
        adapter: Adapter::ZeroBounds,
    };
    assert_eq!(
        w.caller(api("il2cpp_array_new_full").unwrap()),
        Some(RECTANGULAR)
    );
    assert_eq!(w.caller(api("il2cpp_array_new_specific").unwrap()), None);
    assert_eq!(w.callee(RECTANGULAR), None);
    let seq = [
        0x52800039, 0xaa1503e9, 0xf940012a, 0xd35ffd4b, 0xb5000b2b, 0x9b197d59, 0xf1000508,
        0x91002129, 0x54ffff41,
    ];
    assert!(rank_loop(&seq));
    let mut body = vec![0xaa0103f5, 0xaa0003f3, 0x94000010, 0x3944ca68];
    body.extend(seq);
    assert!(verifies_shape(&body, 128));
    assert!(!verifies_shape(&body, 24));
    for i in [0, 1, 3] {
        let mut bad = body.clone();
        bad[i] ^= 1;
        assert!(!verifies_shape(&bad, 128));
    }

    for i in 0..seq.len() {
        let mut bad = seq;
        bad[i] ^= 1;
        assert!(!rank_loop(&bad));
    }
}
