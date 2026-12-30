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
    scan.saved_area(&g, &mut plan, &offsets);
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
