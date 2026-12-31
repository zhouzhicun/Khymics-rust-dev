use super::*;
use Action::*;
const PC: u64 = 0x1000;
const CALL: u32 = 0x94000008;
const PTR: u32 = 0x910003e9;
const COPY: u32 = 0xf90007e9;

fn check(
    middle: &[u32],
    outgoing: Option<u64>,
    edit: impl FnOnce(&mut [Option<i64>; 20]),
) -> (Graph, Plan) {
    with_width(middle, outgoing, edit, |_| None)
}

fn with_width(
    middle: &[u32],
    outgoing: Option<u64>,
    edit: impl FnOnce(&mut [Option<i64>; 20]),
    size: impl Fn(Site) -> Option<i64>,
) -> (Graph, Plan) {
    with_prefix(middle, outgoing, edit, size, |_| None)
}

fn with_prefix(
    middle: &[u32],
    outgoing: Option<u64>,
    edit: impl FnOnce(&mut [Option<i64>; 20]),
    size: impl Fn(Site) -> Option<i64>,
    prefix: impl Fn(u64) -> Option<i64>,
) -> (Graph, Plan) {
    let mut words = vec![
        0xd10103ff, // sub sp,sp,#64
        0xf90013fe, // str lr,[sp,#32]
        0xa9034ff4, // stp x20,x19,[sp,#48]
        0xb9002fe8, // str w8,[sp,#44] in the other half of LR's unit
    ];
    words.extend_from_slice(middle);
    words.extend([0xa9434ff4, 0xf94013fe, 0x910103ff, 0xd65f03c0]);
    let bytes = words
        .into_iter()
        .flat_map(u32::to_le_bytes)
        .collect::<Vec<_>>();
    let g = Graph::build(PC, &bytes, |_| 0xff, 0).unwrap();
    let mut scan = Scan::default();
    walk(&g, |block, i, s, e| {
        scan.observe(&g, Site { block, i, n: 0 }, s, e, &|_| outgoing, None)
    });
    let mut plan = Plan::default();
    let mut offsets = [None; 20];
    offsets[0] = Some(-8);
    offsets[1] = Some(-16);
    offsets[11] = Some(-32);
    edit(&mut offsets);
    assert!(!scan.invalid, "{}", g.dump());
    scan.mark_overlaps();
    scan.saved_area(&g, &mut plan, &offsets, None, prefix, size);
    (g, plan)
}

#[test]
fn unwind_slots_exclude_the_application_word_and_local_pointer_copy() {
    let (g, p) = check(&[PTR, COPY, CALL, 0xb9402fe1], None, |_| {});
    for (i, n) in [(1, 0), (2, 0), (2, 1), (8, 0), (8, 1), (9, 0)] {
        assert_eq!(p.action(PC + 4 * i, n), Drop, "{}", g.dump());
    }
    for i in [3, 5, 7] {
        assert_eq!(p.action(PC + 4 * i, 0), Keep);
    }
    assert_eq!(p.locals(), 0);
    assert!(!p.silent(g.steps[4].written(9).unwrap()));
    let p = Plan::new(&g, |_| None);
    assert_eq!(p.action(PC + 4, 0), Keep); // no unwind corroboration
}

#[test]
fn reject_unmatched_or_exposed_saved_locations() {
    for middle in [
        vec![0x910083e0, CALL],                         // direct address of LR
        vec![0x910083e9, COPY, CALL],                   // copy of address of LR
        vec![PTR, COPY, CALL, 0xf94007e1],              // reloaded pointer
        vec![PTR, COPY, 0x910023e0, CALL],              // alias of the pointer slot
        vec![0xb90027e8, CALL],                         // partial write to the LR slot
        vec![CALL, 0xb94027e8],                         // partial read
        vec![CALL, 0xb4000060, 0x910103ff, 0xd10103ff], // pop on only one path
        vec![CALL, 0xd10043ff, CALL, 0x910043ff],       // changing SP across calls
    ] {
        let (g, p) = check(&middle, None, |_| {});
        assert_eq!(p.action(PC + 4, 0), Keep, "{}", g.dump());
    }
    let (_, p) = check(&[CALL], Some(40), |_| {});
    assert_eq!(p.action(PC + 4, 0), Keep);
    for (reg, offset) in [
        (11, None),
        (0, Some(-16)),
        (1, None),
        (11, Some(-31)),
        (3, Some(i64::MIN)),
    ] {
        let (_, p) = check(&[CALL], None, |a| a[reg] = offset);
        assert_eq!(p.action(PC + 4, 0), Keep);
    }
}

#[test]
fn unwind_requires_the_exact_low_half_of_each_saved_simd_register() {
    // Add D8 at SP+16 to the existing frame, below LR and the X pair.
    let middle = [0xfd000be8, CALL, 0xfd400be8];
    let (g, p) = check(&middle, None, |a| a[12] = Some(-48));
    for i in [4, 6] {
        assert_eq!(p.action(PC + 4 * i, 0), Drop, "{}", g.dump());
    }
    assert_eq!(p.action(PC + 12, 0), Keep);
    for (i, off) in [(13, -48), (12, -40), (12, -32)] {
        let (_, p) = check(&middle, None, |a| a[i] = Some(off));
        assert_eq!(p.action(PC + 16, 0), Keep);
    }
    let (_, p) = check(&[0x3d8007e8, CALL, 0x3dc007e8], None, |a| a[12] = Some(-48));
    assert_eq!(p.action(PC + 16, 0), Keep);
}

#[test]
fn unwind_can_validate_disjoint_integer_saves_when_the_lower_region_is_exposed() {
    // An argument points into the padding above D8 but below LR.
    let middle = [0xfd000be8, 0x910063e0, CALL, 0xfd400be8];
    let (_, p) = check(&middle, None, |a| a[12] = Some(-48));
    assert_eq!(p.action(PC + 4, 0), Drop);
    assert_eq!(p.action(PC + 16, 0), Keep);
    let (_, p) = check(&middle, None, |a| a[12] = Some(-32));
    assert_eq!(p.action(PC + 4, 0), Keep);
}

#[test]
fn unwind_checks_reachable_byte_reads_of_reused_pointer_storage() {
    const WIDE: u32 = 0x3dc003e0; // ldr q0,[sp] covers sp+8..sp+15
    const LAST: u32 = 0x39403fe3; // ldrb w3,[sp,#15]
    const OUTSIDE: u32 = 0x394043e3; // ldrb w3,[sp,#16]
    for middle in [
        vec![WIDE, PTR, COPY, OUTSIDE, CALL],
        vec![0xf94007e1, PTR, COPY, CALL], // previous lifetime, same width
        // The wide read has a larger PC but is on the other arm.
        vec![0xb4000080, PTR, COPY, 0x14000002, WIDE, CALL],
    ] {
        let (g, p) = check(&middle, None, |_| {});
        assert_eq!(p.action(PC + 4, 0), Drop, "{}", g.dump());
        assert_eq!(p.action(PC + 8, 1), Drop);
        for i in 0..middle.len() {
            assert_eq!(p.action(PC + (4 + i as u64) * 4, 0), Keep);
        }
        assert_eq!(p.locals(), 0);
    }
    for middle in [
        vec![PTR, COPY, WIDE, CALL],
        vec![PTR, COPY, CALL, LAST],
        vec![PTR, COPY, 0xa9400be1, CALL], // second LDP element
        vec![WIDE, PTR, COPY, 0xb5ffffa0, CALL], // loop to WIDE
        vec![PTR, COPY, 0xb4000040, LAST, CALL], // one successor reads
        vec![PTR, COPY, LAST, PTR, COPY, CALL], // two lifetimes
        vec![WIDE, PTR, COPY, 0x910023e0, CALL], // borrowed copy
    ] {
        let (g, p) = check(&middle, None, |_| {});
        assert_eq!(p.action(PC + 4, 0), Keep, "{}", g.dump());
    }
    let (_, p) = check(&[WIDE, PTR, COPY, CALL], Some(16), |_| {});
    assert_eq!(p.action(PC + 4, 0), Keep);
}

#[test]
fn private_terminal_pair_needs_the_entire_unwind_proof() {
    let check = |start: u32, body: &[u32], stop: bool, outgoing, lr, other| {
        let words = [&[start][..], body, &[CALL]].concat();
        let bytes = words
            .into_iter()
            .flat_map(u32::to_le_bytes)
            .collect::<Vec<_>>();
        let g = Graph::build_with_islands(PC, &bytes, |_| 0xff, 0, |_| stop, |_| None).unwrap();
        let mut scan = Scan::default();
        walk(&g, |block, i, s, e| {
            scan.observe(&g, Site { block, i, n: 0 }, s, e, &|_| outgoing, None)
        });
        let mut offsets = [None; 20];
        offsets[11] = lr;
        offsets[0] = other;
        let mut plan = Plan::default();
        scan.mark_overlaps();
        scan.saved_area(&g, &mut plan, &offsets, None, |_| None, |_| None);
        plan.action(PC, 1)
    };
    let save = 0xa9bf4ffe; // stp x30,x19,[sp,#-16]!
    let zero = Some(0);
    let lr = Some(-16);
    let other = Some(-8);
    assert_eq!(check(save, &[CALL], true, zero, lr, other), Drop);
    assert_eq!(check(save, &[], true, zero, None, other), Keep);
    assert_eq!(check(save, &[], true, zero, lr, Some(-4)), Keep);
    assert_eq!(check(save, &[], false, zero, lr, other), Keep);
    assert_eq!(check(save, &[], true, None, lr, other), Keep);
    assert_eq!(check(save, &[], true, Some(8), lr, other), Keep);
    assert_eq!(check(0xa9bf53fe, &[], true, zero, lr, other), Keep); // wrong register
    for op in [0xf94007e0, 0xb9400fe0, 0x910023e0, 0xf90007e0] {
        assert_eq!(check(save, &[op], true, zero, lr, other), Keep);
    }
}

#[test]
fn a_full_overwrite_must_dominate_all_reads_of_the_copied_address() {
    const CLEAR: u32 = 0xf90007ff; // str xzr,[sp,#8]
    const LOW: u32 = 0xb9000bff; // str wzr,[sp,#8]
    const WIDE: u32 = 0x3d8003e0; // str q0,[sp]
    const LAST: u32 = 0x39403fe3; // ldrb w3,[sp,#15]
    const SKIP: u32 = 0xb4000040; // cbz x0,+8
    for body in [
        vec![CLEAR, LAST],
        vec![WIDE, LAST],
        vec![SKIP, LOW, CLEAR, LAST],
        vec![0xb4000060, CLEAR, 0x14000002, WIDE, LAST],
    ] {
        let (g, p) = check(&[&[PTR, COPY, CALL][..], &body].concat(), None, |_| {});
        assert_eq!(p.action(PC + 4, 0), Drop, "{}", g.dump());
        for i in 4..7 + body.len() {
            assert_eq!(p.action(PC + 4 * i as u64, 0), Keep);
        }
    }
    for body in [
        vec![LOW, LAST],
        vec![LAST, CLEAR],
        vec![SKIP, CLEAR, LAST],
        vec![SKIP, LAST, CLEAR],
    ] {
        let (g, p) = check(&[&[PTR, COPY, CALL][..], &body].concat(), None, |_| {});
        assert_eq!(p.action(PC + 4, 0), Keep, "{}", g.dump());
    }
}

#[test]
fn unwind_keeps_the_bounded_output_and_excludes_all_overlaps() {
    let arg = |r: u32, off: u32| 0x910003e0 | (off << 10) | r; // ADD Xr, SP, #off
    for (off, n, accepted) in [
        (40, 8, true),
        (40, 4, true),
        (44, 4, true),
        (39, 4, false),
        (44, 8, false),
        (32, 8, false),
        (48, 4, false),
        (40, 16, false),
        (60, 8, false),
    ] {
        let (g, p) = with_width(&[arg(0, off), CALL], None, |_| {}, |_| Some(n));
        let action = if accepted { Drop } else { Keep };
        assert_eq!(p.action(PC + 4, 0), action, "{}", g.dump());
        assert_eq!(p.action(PC + 8, 1), action);
        assert_eq!(p.action(PC + 12, 0), Keep);
        assert_eq!(p.action(PC + 20, 0), Keep);
    }
    for n in [Some(4), None, Some(8)] {
        let (_, p) = with_width(
            &[arg(0, 40), arg(1, 44), CALL],
            None,
            |_| {},
            |site| if site.n == 0 { Some(4) } else { n },
        );
        assert_eq!(p.action(PC + 4, 0), if n == Some(4) { Drop } else { Keep });
    }
    let (_, p) = with_width(&[arg(0, 40), PTR, COPY, CALL], None, |_| {}, |_| Some(8));
    assert_eq!(p.action(PC + 4, 0), Keep);
}
#[test]
fn unwind_at_sp_requires_zero_outgoing_bytes() {
    let bytes = [
        0xd10083ffu32,
        0xf90003fe,
        0xa9014ff4,
        0x910023e0,
        CALL,
        0xa9414ff4,
        0xf94003fe,
        0x910083ff,
        0xd65f03c0,
    ]
    .into_iter()
    .flat_map(u32::to_le_bytes)
    .collect::<Vec<_>>();
    let g = Graph::build(PC, &bytes, |_| 1, 0).unwrap();
    for outgoing in [Some(0), Some(8), None] {
        let mut scan = Scan::default();
        walk(&g, |block, i, s, e| {
            scan.observe(&g, Site { block, i, n: 0 }, s, e, &|_| outgoing, None)
        });
        scan.mark_overlaps();
        let mut offsets = [None; 20];
        offsets[0] = Some(-8);
        offsets[1] = Some(-16);
        offsets[11] = Some(-32);
        let mut plan = Plan::default();
        scan.saved_area(&g, &mut plan, &offsets, None, |_| None, |_| Some(8));
        assert_eq!(
            plan.action(PC + 4, 0),
            if outgoing == Some(0) { Drop } else { Keep }
        );
    }
}

#[test]
fn unwind_uses_separate_proofs_for_dead_reloads_and_observable_saves() {
    let words = [0x9100a3e0, CALL]; // Only the address of LR's 8-byte gap escapes.
    let (_, p) = check(&words, None, |_| {});
    for n in 0..2 {
        assert_eq!(p.action(PC + 8, n), Keep);
        assert_eq!(p.action(PC + 24, n), Drop);
    }
    assert_eq!(p.action(PC + 4, 0), Keep);
    assert_eq!(p.action(PC + 28, 0), Keep);
    let (_, wrong) = check(&words, None, |o| o[1] = o[0]);
    assert_eq!(wrong.action(PC + 24, 1), Keep);
    // An extra read or write of the saved word keeps it observable.
    for op in [0xf9401be3, 0xf9001be3] {
        let (_, q) = check(&[words[0], CALL, op], None, |_| {});
        assert_eq!(q.action(PC + 28, 0), Keep);
    }
}

#[test]
fn vector_alignment_gap_requires_matching_lr_and_d_register_unwind_rules() {
    let mut rules = [None; 20];
    rules[11] = Some(-48);
    for r in 40..=47 {
        rules[12 + usize::from(r - 40)] = Some(-64);
        for (name, view, start, link, valid) in [
            (r, b'd', -64, Some(-48), true),
            (r, b'q', -64, Some(-48), false),
            (r, b'd', -56, Some(-48), false),
            (r, b'd', -64, Some(-40), false),
            (r, b'd', -64, None, false),
            (r - 1, b'd', -64, Some(-48), false),
        ] {
            assert_eq!(padded_vector_save(name, view, start, link, &rules), valid);
        }
        rules[12 + usize::from(r - 40)] = None;
    }
    assert!(!padded_vector_save(40, b'd', -64, Some(-48), &rules));
    rules[11] = None;
    rules[12] = Some(-64);
    assert!(!padded_vector_save(40, b'd', -64, None, &rules));
}

#[test]
fn indirect_return_only_hides_the_abi_saves_after_dominating_full_overwrite() {
    const X8: u32 = 0x910003e8;
    const READ: u32 = 0x3dc003e0; // ldr q0, [sp]
    const LOOP: u32 = 0xb5ffff60; // cbnz x0, .-20
    let check = |body: &[u32], n| {
        let (g, p) = with_prefix(body, None, |_| {}, |_| None, |_| n);
        for step in g.steps.iter().skip(4).take(body.len()) {
            assert_eq!(p.action(step.ins.pc, 0), Keep);
        }
        p.action(PC + 4, 0)
    };
    let body = [X8, CALL, READ, PTR, COPY, LOOP];
    assert_eq!(check(&body, Some(16)), Drop);
    for bad in [None, Some(8), Some(15), Some(40)] {
        assert_eq!(check(&body, bad), Keep);
    }
    // A backedge directly to READ bypasses the result-producing call.
    assert_eq!(
        check(&[X8, CALL, READ, PTR, COPY, 0xb5ffffa0], Some(16)),
        Keep
    );
    assert_eq!(check(&[PTR, COPY, READ, X8, CALL], Some(16)), Keep);
    assert_eq!(check(&[PTR, COPY, 0x910003e7, CALL, READ], Some(16)), Keep);
    assert_eq!(check(&[PTR, COPY, X8, 0xd63f0000, READ], Some(16)), Keep);
}

#[test]
fn copied_address_has_to_stay_private_on_every_register_and_memory_path() {
    const LOAD: u32 = 0xf94007e8; // ldr x8,[sp,#8]
    const DEREF: u32 = 0xf9400108; // ldr x8,[x8]
    const OTHER: u32 = 0xf9400103; // ldr x3,[x8]
    const KILL: u32 = 0xaa1f03e8; // mov x8,xzr
    for middle in [
        vec![PTR, COPY, LOAD, DEREF, CALL],
        vec![PTR, COPY, LOAD, OTHER, KILL, CALL],
        vec![PTR, COPY, CALL, LOAD, OTHER, 0xb4000040, KILL],
    ] {
        let (g, p) = check(&middle, None, |_| {});
        assert_eq!(p.action(PC + 4, 0), Drop, "{}", g.dump());
        for i in 4..4 + middle.len() {
            assert_eq!(p.action(PC + 4 * i as u64, 0), Keep);
        }
    }
    for middle in [
        vec![PTR, COPY, LOAD, OTHER, CALL], // possible hidden result address
        vec![PTR, COPY, LOAD, OTHER, 0xb4000040, KILL, CALL], // bypasses kill
        vec![PTR, COPY, LOAD, 0xf9400508, CALL], // offset dereference
        vec![PTR, COPY, LOAD, DEREF, 0x39403fe3, CALL], // later partial read
        vec![PTR, COPY, 0x390023e4, LOAD, DEREF, CALL], // partially changed pointer
        vec![PTR, COPY, LOAD, 0xaa0803e1, DEREF, CALL], // second register use
    ] {
        let (g, p) = check(&middle, None, |_| {});
        assert_eq!(p.action(PC + 4, 0), Keep, "{}", g.dump());
    }
}

#[test]
fn wider_argument_must_fit_completely_below_the_record() {
    let arg = |r: u32, off: u32| 0x910003e0 | (off << 10) | r;
    for (off, width, accept) in [
        (0, Some(32), true),
        (8, Some(24), true),
        (8, Some(32), false),
        (8, None, false),
        (24, Some(16), false),
    ] {
        let (_, p) = with_width(
            &[arg(0, off), arg(1, 44), CALL],
            None,
            |_| {},
            |s| if s.n == 1 { Some(4) } else { width },
        );
        for pc in [PC + 4, PC + 8] {
            assert_eq!(p.action(pc, 0), if accept { Drop } else { Keep });
        }
        assert_eq!(p.action(PC + 12, 0), Keep);
    }
}

#[test]
fn indexed_reads_keep_their_load_and_block_overlapping_unwind_words() {
    // With SP at -64, read one word below SP, at SP, and at LR.
    for (base, index, load, action) in [
        (0x910003e9, 0x92800008, 0xf8687934, Drop), // X8 = -1, LSL #3
        (0x910023e9, 0x12800008, 0xf868d934, Drop), // W8 = -1, SXTW #3
        (0x9100a3e9, 0x12800008, 0xf868d934, Keep), // exact LR alias
        (0x910003e9, 0x52800088, 0xf8687934, Keep), // +4 words
        (0x910003e9, 0x52800328, 0xf8686934, Keep), // byte +25 straddles LR
    ] {
        let (g, p) = check(&[base, index, load, CALL], None, |_| {});
        assert_eq!(p.action(PC + 4, 0), action, "{}", g.dump());
        assert_eq!(p.action(PC + 24, 0), Keep);
        assert!(!p.silent(g.steps[4].written(9).unwrap()));
    }
}

#[test]
fn only_an_exact_index_can_bound_a_read() {
    for index in [0xaa0003e8, 0x12800008, 0x92800008] {
        // MOV X8,X0 is unknown. MOVN W8 does not sign-extend into X8.
        let words = [0xd10103ffu32, 0x910003e9, index, 0xf8687934, 0xd65f03c0];
        let bytes = words
            .into_iter()
            .flat_map(u32::to_le_bytes)
            .collect::<Vec<_>>();
        let g = Graph::build(PC, &bytes, |_| 0xff, 0).unwrap();
        walk(&g, |block, i, s, _| {
            if i == 3 {
                let off = Scan::indexed_read(&g, Site { block, i, n: 0 }, s);
                assert_eq!(off, (index == 0x92800008).then_some(-72));
            }
        });
    }
}

#[test]
fn lone_lr_and_payload_share_a_push_but_not_a_lifetime() {
    let check = |push: u32, alias: u32, outgoing: Option<u64>, width: Option<i64>, row: i64| {
        let words = [push, alias, CALL, 0xf84107fe, 0xd65f03c0];
        let bytes = words
            .into_iter()
            .flat_map(u32::to_le_bytes)
            .collect::<Vec<_>>();
        let g = Graph::build(PC, &bytes, |_| 0xff, 0).unwrap();
        let mut scan = Scan::default();
        walk(&g, |block, i, s, e| {
            scan.observe(&g, Site { block, i, n: 0 }, s, e, &|_| outgoing, None)
        });
        let mut plan = Plan::default();
        let mut offsets = [None; 20];
        offsets[11] = Some(row);
        assert!(!scan.invalid);
        scan.mark_overlaps();
        scan.saved_area(&g, &mut plan, &offsets, None, |_| None, |_| width);
        assert_eq!(plan.action(PC, 1), Keep);
        assert_eq!(plan.action(PC + 8, 0), Keep);
        assert_eq!(plan.action(PC, 0), plan.action(PC + 12, 0));
        plan.action(PC, 0)
    };
    let push = 0xa9bf0ffe; // STP X30,X3,[SP,#-16]!
    let payload = 0x910023e0;
    assert_eq!(check(push, payload, Some(0), Some(8), -16), Drop);
    assert_eq!(check(push, 0x910003e0, Some(0), Some(8), -16), Keep);
    assert_eq!(check(push, payload, None, Some(8), -16), Keep);
    assert_eq!(check(push, payload, Some(8), Some(8), -16), Keep);
    assert_eq!(check(push, payload, Some(0), None, -16), Keep);
    assert_eq!(check(push, payload, Some(0), Some(16), -16), Keep);
    assert_eq!(check(push, payload, Some(0), Some(8), -8), Keep);
}

#[test]
fn an_isolated_frame_register_must_match_its_own_unwind_offset() {
    // X29 may be used as an ordinary non-volatile register when CFA tracks SP.
    let middle = [0xf9000bfd, CALL, 0xf9400bfd]; // x29 at -48 below LR at -32
    let (_, p) = check(&middle, None, |a| a[10] = Some(-48));
    for i in [4, 6] {
        assert_eq!(p.action(PC + 4 * i, 0), Drop);
    }
    assert_eq!(p.action(PC + 12, 0), Keep);
    for (reg, off) in [(9, -48), (10, -40), (10, -32)] {
        let (_, q) = check(&middle, None, |a| a[reg] = Some(off));
        assert_eq!(q.action(PC + 16, 0), Keep);
    }
    for middle in [
        vec![0xf9000bfd, 0x910043e0, CALL, 0xf9400bfd], // passes &x29
        vec![0xf9000bfd, 0xb90017e0, CALL, 0xf9400bfd], // partial overwrite
        vec![0xf9000bfd, CALL, 0xf9400bfd, 0xaa1d03e0], // result of reload is used
        vec![0xf9000bfd, CALL, 0xf9400bfc],             // mismatched register
    ] {
        let (_, q) = check(&middle, None, |a| a[10] = Some(-48));
        assert_eq!(q.action(PC + 16, 0), Keep);
    }
}

#[test]
fn single_gpr_at_a_shared_alignment_unit_uses_only_its_own_word() {
    // X24 at SP+16. SP+24 is a real application word, not padding.
    let middle = [0xf9000bf8, 0xf9000fe0, CALL, 0xf9400fe0, 0xf9400bf8];
    let (_, p) = check(&middle, None, |a| a[5] = Some(-48));
    for i in [4, 8] {
        assert_eq!(p.action(PC + 4 * i, 0), Drop);
    }
    for i in [5, 7] {
        assert_eq!(p.action(PC + 4 * i, 0), Keep);
    }
    let (_, p) = check(&middle, Some(24), |a| a[5] = Some(-48));
    assert_eq!(p.action(PC + 16, 0), Keep);
    let (_, p) = check(&middle, None, |a| a[6] = Some(-48));
    assert_eq!(p.action(PC + 16, 0), Keep);
}

#[test]
fn shared_integer_cell_rejects_copied_addresses_and_moving_frames() {
    for middle in [
        vec![0xf9000bf8, PTR, COPY, CALL, 0xf9400bf8],
        vec![0xf9000bf8, 0xd10043ff, CALL, 0x910043ff, 0xf9400bf8],
        vec![0xf9000bf8, 0x910043e0, CALL, 0xf9400bf8],
    ] {
        let (_, p) = check(&middle, None, |a| a[5] = Some(-48));
        assert_eq!(p.action(PC + 16, 0), Keep);
    }
}

#[test]
fn scalar_vector_save_may_share_an_aligned_unit_with_a_local() {
    // Save D8 at -48, with an actual local in the high word.
    let check = |save, restore, tail, write| {
        let words = [
            0xd10103ffu32,
            save,
            0xa9024ffe,
            write,
            0x910063e0, // pass &local in X0
            CALL,
            0xa9424ffe,
            restore,
            tail,
            0x910103ff,
            0xd65f03c0,
        ];
        let bytes = words
            .into_iter()
            .flat_map(u32::to_le_bytes)
            .collect::<Vec<_>>();
        let g = Graph::build(PC, &bytes, |_| 1, 0).unwrap();
        let mut scan = Scan::default();
        walk(&g, |block, i, s, e| {
            scan.observe(&g, Site { block, i, n: 0 }, s, e, &|_| Some(0), None)
        });
        scan.mark_overlaps();
        scan.padded_candidate(&g, -32)
    };
    let (store, load, nop, local) = (0xfd000be8, 0xfd400be8, 0xd503201f, 0xf9000fe0);
    assert!(check(store, load, nop, local));
    assert!(!check(store, load + 1, nop, local));
    assert!(!check(store - 1, load - 1, nop, local));
    assert!(!check(store, load, 0x1e604100, local));
    assert!(!check(store, load, nop, 0xb90017e0));
    assert!(!check(0x3d8007e8, 0x3dc007e8, nop, nop));
}

#[test]
fn vector_writeback_requires_a_matching_frame_and_a_bounded_window() {
    let check = |load, extra, outgoing| {
        let words = [
            0xfc1d0fe8u32,
            0xa9014ffe,
            0xa90257f4,
            0xf90007e0,
            0x910023e0,
            CALL,
            extra,
            0xa94257f4,
            0xa9414ffe,
            load,
            0xd65f03c0,
        ];
        let bytes = words
            .into_iter()
            .flat_map(u32::to_le_bytes)
            .collect::<Vec<_>>();
        let g = Graph::build(PC, &bytes, |_| 1, 0).unwrap();
        let mut scan = Scan::default();
        walk(&g, |block, i, s, e| {
            scan.observe(&g, Site { block, i, n: 0 }, s, e, &|_| outgoing, None)
        });
        scan.mark_overlaps();
        !scan.invalid && scan.padded_candidate(&g, -32)
    };
    let (pop, nop) = (0xfc4307e8, 0xd503201f);
    assert!(check(pop, nop, Some(0)));
    assert!(!check(pop, nop, None));
    assert!(!check(pop, nop, Some(8)));
    assert!(!check(pop + 1, nop, Some(0)));
    assert!(!check(0xfc4207e8, nop, Some(0)));
    assert!(!check(pop, 0x910043ff, Some(0)));
}
