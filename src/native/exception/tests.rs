use super::*;
use crate::native::tests::example;

const VA: u64 = 0x41c0;
const TABLE: u64 = 0x4120;

// Stripped image with one FDE at 0x4194. Both the start and the LSDA
// use signed PC-relative offsets. The latter points backwards.
fn sample(bytes: &[u8]) -> Vec<u8> {
    let mut b = example();
    b[56] = 4;
    for (i, word) in [
        u64::from(elf::PT_GNU_EH_FRAME) | (4u64 << 32),
        0x160,
        0x4160,
        0,
        20,
        20,
        4,
    ]
    .iter()
    .enumerate()
    {
        b[232 + 8 * i..240 + 8 * i].copy_from_slice(&word.to_le_bytes());
    }
    b[0x160..0x174].copy_from_slice(&[
        1, 0x1b, 3, 0x3b, 0x1c, 0, 0, 0, 1, 0, 0, 0, 0x60, 0, 0, 0, 0x34, 0, 0, 0,
    ]);
    b[0x180..0x194].copy_from_slice(&[
        16, 0, 0, 0, 0, 0, 0, 0, 1, b'z', b'L', b'R', 0, 1, 0x78, 30, 2, 0x1b, 0x1b, 0,
    ]);
    b[0x194..0x1ac].copy_from_slice(&[
        20, 0, 0, 0, 24, 0, 0, 0, 0x24, 0, 0, 0, 0x20, 0, 0, 0, 4, 0x7b, 0xff, 0xff, 0xff, 0, 0, 0,
    ]);
    b[0x120..0x120 + bytes.len()].copy_from_slice(bytes);
    b
}

fn decode(bytes: &[u8]) -> Option<Vec<ExceptionSite>> {
    let b = sample(bytes);
    let n = Native::parse(&b, &[]).unwrap();
    let f = n.function_frame(VA)?;
    parse(&n, &f, TABLE, bytes)
}

#[test]
fn exact_fde_preserves_gaps_zero_handlers_and_multiple_sites() {
    let b = sample(&[0xff, 0xff, 1, 12, 0, 4, 24, 0, 8, 4, 0, 0, 12, 4, 24, 0]);
    let n = Native::parse(&b, &[]).unwrap();
    let f = n.function_frame(VA).unwrap();
    assert_eq!((f.start, f.end, f.has_lsda()), (VA, VA + 32, true));
    assert_eq!(n.exception_sites(VA + 4), Err(ExceptionError::MissingFrame));
    assert_eq!(n.frame_exception_sites(&f), n.exception_sites(VA));
    let sites = n.exception_sites(VA).unwrap().unwrap();
    assert_eq!(sites.len(), 3);
    assert_eq!(sites[0].landing_pad, Some(VA + 24));
    assert!(sites[0].covers(VA));
    assert!(!sites.iter().any(|s| s.covers(VA + 4)));
    assert_eq!(sites[1].landing_pad, None);
    assert!(sites[0].cleanup_only() && !sites[1].cleanup_only() && sites[2].cleanup_only());
}

#[test]
fn absent_frame_null_pointer_empty_table_and_failure_are_distinct() {
    use ExceptionError::*;
    let plain = example();
    assert_eq!(
        Native::parse(&plain, &[]).unwrap().exception_sites(VA),
        Err(MissingFrame)
    );
    let mut b = sample(&[0xff, 0xff, 1, 0]);
    assert_eq!(
        Native::parse(&b, &[]).unwrap().exception_sites(VA),
        Ok(Some(vec![]))
    );
    b[0x122] = 0xff;
    assert_eq!(
        Native::parse(&b, &[]).unwrap().exception_sites(VA),
        Err(Malformed)
    );
    b[0x1a5..0x1a9].fill(0);
    let n = Native::parse(&b, &[]).unwrap();
    assert_eq!(n.exception_sites(VA), Ok(None));
    assert!(!n.function_frame(VA).unwrap().has_lsda());
}

#[test]
fn type_slots_distinguish_null_unresolved_and_relocated() {
    // Chain begins at record 3. Its signed link from byte 4 points to record 1.
    let mut t = vec![0xff, 0x9b, 14, 1, 4, 0, 4, 24, 3, 0, 0, 1, 0x7d, 0, 0, 0, 0];
    for (target, expected) in [
        (0, CatchType::Any),
        (0x860, CatchType::Indirect(0x860)),
        (0x4a0, CatchType::Address(0x4100)),
    ] {
        let raw = if target == 0 {
            0i32
        } else {
            target - (TABLE as i32 + 13)
        };
        t[13..].copy_from_slice(&raw.to_le_bytes());
        let site = decode(&t).unwrap().pop().unwrap();
        assert!(!site.cleanup_only());
        assert_eq!(
            site.actions,
            [
                ExceptionAction::Catch {
                    filter: 1,
                    target: expected
                },
                ExceptionAction::Cleanup
            ]
        );
    }
    t[11] = 0;
    assert!(decode(&t).unwrap()[0].cleanup_only());
    for end in 0..t.len() {
        assert!(decode(&t[..end]).is_none(), "{end}");
    }
}

#[test]
fn explicit_lpstart_changes_only_the_pad_base() {
    let mut t = vec![0x1b];
    t.extend_from_slice(&(-0x21i32).to_le_bytes()); // LPStart = 0x4100
    t.extend_from_slice(&[0xff, 0x12, 7, 4, 0, 8, 0, 12, 0, 0]);
    let site = decode(&t).unwrap().pop().unwrap();
    assert_eq!(
        (site.start, site.end, site.landing_pad),
        (VA + 4, VA + 12, Some(0x410c))
    );
    t[1..5].fill(0);
    assert!(decode(&t).is_none());
    t[1..5].copy_from_slice(&(-0x3f21i32).to_le_bytes()); // writable data
    assert!(decode(&t).is_none());
}

#[test]
fn any_invalid_site_or_action_rejects_the_whole_table() {
    let mut t = [
        0xff, 3, 18, 1, 8, 0, 4, 24, 0, 4, 4, 24, 3, 0, 0, 1, 0x7d, 0, 0, 0, 0,
    ];
    assert!(decode(&t).is_some());
    for (index, b) in [
        (2, 8),     // type base inside sites
        (3, 5),     // unsupported format
        (4, 7),     // row truncated
        (9, 0),     // overlap
        (9, 32),    // body overrun
        (10, 0),    // no instructions
        (10, 7),    // misaligned end
        (11, 0),    // action without a landing pad
        (11, 25),   // misaligned pad
        (11, 32),   // out of range
        (12, 28),   // outside action data
        (15, 0x7f), // negative filter (exception specification)
        (15, 2),    // type entry overlaps action chain
        (16, 0x7f), // cycle
        (16, 0x7c), // points into the call-site table
    ] {
        let old = t[index];
        t[index] = b;
        assert!(decode(&t).is_none(), "{index} {b}");
        t[index] = old;
    }
    assert!(decode(&[0xff, 0xff, 1, 0x80]).is_none());
    assert!(decode(&[0xff, 0xff, 9, 4, 0x7f, 4, 24, 0]).is_none());
}

#[test]
fn known_sections_bound_the_table_and_must_match_segments() {
    let data = sample(&[0xff, 0xff, 1, 4, 0, 4, 24, 0]);
    let mut n = Native::parse(&data, &[]).unwrap();
    let valid = (TABLE, 8, 0x120);
    n.exceptions.tables.push(valid);
    assert_eq!(n.exception_sites(VA).unwrap().unwrap().len(), 1);
    for invalid in [(TABLE, 7, 0x120), (TABLE + 16, 8, 0x130), (TABLE, 8, 0x121)] {
        n.exceptions.tables[0] = invalid;
        assert_eq!(n.exception_sites(VA), Err(ExceptionError::Malformed));
    }
    n.exceptions.tables = vec![valid, valid];
    assert_eq!(n.exception_sites(VA), Err(ExceptionError::Malformed));
}
