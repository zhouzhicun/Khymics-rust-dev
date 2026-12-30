use super::*;

fn check(replace: Option<(usize, u32)>, class: Id, iface: Id, slot: u16) -> bool {
    let mut words = [
        0xf940590a_u32, // ldr x10,[x8,#176]
        0x9100214a,     // add x10,x10,#8
        0xf85f814b,     // loop: ldur x11,[x10,#-8]
        0xeb01017f,     // cmp x11,x1
        0x54000080,     // b.eq fast
        0x9100414a,     // add x10,x10,#16
        0xb5ffff89,     // cbnz x9,loop
        0xd65f03c0,
        0xb9400149, // fast: ldr w9,[x10]
        0x11000929, // add w9,w9,#2
        0xd65f03c0,
    ];
    if let Some((i, word)) = replace {
        words[i] = word;
    }
    let bytes = words
        .into_iter()
        .flat_map(u32::to_le_bytes)
        .collect::<Vec<_>>();
    let g = Graph::build(0x1000, &bytes, |_| 0, 0).unwrap();
    let mut analysis = Analysis::default();
    analysis.track(&g);
    let fast = g.index[&0x1020];
    let subscript = g.steps[9].written(9).unwrap();
    analysis
        .indexed_slot(&g, fast, subscript, slot, iface, class)
        .is_some()
}

#[test]
fn inline_lookup_needs_matching_slot_table_and_equality_edge() {
    assert!(check(None, 8, 1, 2));
    assert!(!check(None, 8, 1, 3)); // wrong slot
    assert!(!check(None, 7, 1, 2)); // wrong class table
    assert!(!check(None, 8, 2, 2)); // wrong interface
    for change in [
        (0, 0xf9405d0a), // static fields instead of interface offsets
        (3, 0x6b01017f), // cmp w11,w1 truncates pointers
        (4, 0x54000081), // b.ne
        (5, 0x9100214a), // different stride
        (8, 0xb9400549), // adjacent field mismatch
        (9, 0x11000d29), // different slot
    ] {
        assert!(!check(Some(change), 8, 1, 2));
    }
}

const PAIR: u32 = 0xa9400448; // ldp x8,x1,[x2]
const PTR: u32 = 0xf9400048; // ldr x8,[x2]
const INFO: u32 = 0xf9400441; // ldr x1,[x2,#8]
const CALL: u32 = 0xd63f0100; // blr x8
const RET: u32 = 0xd65f03c0;

fn consumed(words: &[u32], prove: bool, refine: bool) -> usize {
    let bytes = words
        .iter()
        .copied()
        .flat_map(u32::to_le_bytes)
        .collect::<Vec<_>>();
    let mut g = Graph::build(0x1000, &bytes, |_| 0, 0).unwrap();
    let mut a = Analysis::default();
    a.track(&g);
    let call = g
        .steps
        .iter()
        .find(|s| s.ins.flow == Flow::CallIndirect)
        .unwrap();
    if prove && let Some(addr) = a.loads.get(&op_id(call, 0).unwrap()).copied() {
        a.confirm_pair(call, addr, 1);
    }
    a.calls.insert(call.ins.pc, 42);
    if refine {
        g.refine_arguments(1, |_| Some((1, 0)));
    }
    a.consumed_dispatch(&g).len()
}

#[test]
fn only_bound_pairs_can_be_retired_after_signature_refinement() {
    for refine in [false, true] {
        for body in [
            vec![PAIR, CALL, RET],
            vec![PTR, INFO, CALL, RET],
            vec![INFO, PTR, 0xaa1303e0, CALL, RET],
        ] {
            assert_eq!(consumed(&body, true, refine), 2);
            assert_eq!(consumed(&body, false, refine), 0);
        }
    }
}

#[test]
fn other_consumers_or_intervening_effects_retain_both_reads() {
    for body in [
        vec![PAIR, 0xaa0803e3, CALL, RET],      // mov x3,x8
        vec![PAIR, 0xaa0103e3, CALL, RET],      // mov x3,x1
        vec![PAIR, 0xd5033bbf, CALL, RET],      // dmb ish
        vec![PTR, 0xf9000043, INFO, CALL, RET], // str x3,[x2]
        vec![PAIR, 0xb4000043, CALL, RET],      // cbz x3,exit
        vec![PTR, 0xf9400841, CALL, RET],       // wrong companion offset
        vec![0xa9400440, 0xd63f0000, RET],      // x0 doubles as receiver
        vec![0xa8c10448, CALL, RET],            // post-index writeback
    ] {
        assert_eq!(consumed(&body, true, true), 0, "{body:x?}");
    }
}

#[test]
fn moved_companion_requires_a_single_copy_and_no_other_user() {
    let pair = 0xa9400c48; // ldp x8,x3,[x2]
    let copy = 0xaa0303e1; // mov x1,x3
    assert_eq!(consumed(&[pair, copy, CALL, RET], true, true), 2);
    assert_eq!(
        consumed(&[pair, copy, 0xaa0303e4, CALL, RET], true, true),
        0
    );
    assert_eq!(
        consumed(&[pair, copy, 0xaa0103e4, CALL, RET], true, true),
        0
    );
    assert_eq!(
        consumed(&[pair, 0xd5033bbf, copy, CALL, RET], true, true),
        0
    );
}

#[test]
fn proven_adjacent_class_load_has_no_external_use() {
    // klass = [x0]; ldp x9,x8,[klass,#0x178]; mov x1,x8; blr x9.
    let ldr = 0xf9400008;
    let pair = 0xa957a109;
    let call = 0xd63f0120;
    assert_eq!(consumed(&[ldr, pair, 0xaa0803e1, call, RET], true, true), 3);
    assert_eq!(
        consumed(&[ldr, 0xaa0803e4, pair, 0xaa0803e1, call, RET], true, true),
        2
    );
}
