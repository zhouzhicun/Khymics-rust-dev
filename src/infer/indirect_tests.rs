use super::*;

fn check(replace: Option<(usize, u32)>, class: Id, iface: Id, slot: Slot) -> bool {
    check_inputs(replace, class, iface, slot)
}

fn check_inputs(
    changes: impl IntoIterator<Item = (usize, u32)>,
    class: Id,
    iface: Id,
    slot: Slot,
) -> bool {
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
    for (i, word) in changes {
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
    use Slot::Constant;
    assert!(check(None, 8, 1, Constant(2)));
    assert!(!check(None, 8, 1, Constant(3))); // wrong slot
    assert!(!check(None, 7, 1, Constant(2))); // wrong class table
    assert!(!check(None, 8, 2, Constant(2))); // wrong interface
    assert!(check(Some((9, 0x0b020129)), 8, 1, Slot::Loaded(2)));
    assert!(check(Some((9, 0x0b090049)), 8, 1, Slot::Loaded(2)));
    // The correct slot plus an unrelated register is not a table offset.
    assert!(!check(Some((9, 0x0b020069)), 8, 1, Slot::Loaded(2)));
    assert!(!check(Some((9, 0x0b030129)), 8, 1, Slot::Loaded(2)));
    for change in [
        (0, 0xf9405d0a), // static fields instead of interface offsets
        (3, 0x6b01017f), // cmp w11,w1 truncates pointers
        (4, 0x54000081), // b.ne
        (5, 0x9100214a), // different stride
        (8, 0xb9400549), // adjacent field mismatch
        (9, 0x11000d29), // different slot
    ] {
        assert!(!check(Some(change), 8, 1, Constant(2)));
    }
}

const PAIR: u32 = 0xa9400448; // ldp x8,x1,[x2]
const PTR: u32 = 0xf9400048; // ldr x8,[x2]
const INFO: u32 = 0xf9400441; // ldr x1,[x2,#8]
const CALL: u32 = 0xd63f0100; // blr x8
const RET: u32 = 0xd65f03c0;

fn consumed(words: &[u32], prove: bool, refine: bool) -> usize {
    with_fixed_slot(words, prove, refine, None)
}
fn with_fixed_slot(words: &[u32], prove: bool, refine: bool, at: Option<usize>) -> usize {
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
    let mut facts = Facts::default();
    if let Some(i) = at {
        facts
            .fixed_slot_addresses
            .insert(g.steps[i].written(10).unwrap());
    }
    a.consumed_dispatch(&g, &facts).len()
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

#[test]
fn enum_abi_requires_one_integral_field_and_a_free_hidden_register() {
    use crate::{
        input::Inputs,
        metadata::{FieldDef, Parameter},
    };
    let mut elf = crate::native::tests::example();
    elf[0x480..0x48b].copy_from_slice(b"Example.dll");
    let mut put = |p: usize, v: u64| elf[p..p + 8].copy_from_slice(&v.to_le_bytes());
    put(0x530, 10);
    put(0x538, 0x700);
    put(0x6f0, 0);
    for i in 0..10 {
        put(0x700 + i * 8, 0x780 + i as u64 * 16);
        put(0x780 + i * 16, 0);
        put(
            0x788 + i * 16,
            match i {
                0 => 0x80110000,
                1 => 0x00080000,
                2 => 0x000c0000,
                3 => 0x00080010,
                _ => 0x00010000,
            },
        );
    }
    let input = Inputs {
        elf,
        metadata: crate::metadata::tests::fixture(31, 4),
    };
    let mut m = Model::load(&input).unwrap();
    let d = &mut m.md.types[0];
    d.bitfield = 3;
    d.field_count = 1;
    d.field_start = 0;
    d.generic_container = -1;
    d.byval_type = 0;
    m.md.fields = vec![FieldDef {
        name: "value__".into(),
        token: 0,
        type_index: 1,
    }];
    let mut method = m.md.methods[0].clone();
    method.name = "Apply".into();
    method.flags = 64;
    method.return_type = 0;
    method.generic_container = -1;
    let param = Parameter {
        name: "mode".into(),
        type_index: 0,
        token: 0,
    };
    method.parameters = vec![param.clone()];
    assert!(register_call(&m, &method));
    for index in [2, 3] {
        m.md.fields[0].type_index = index;
        assert!(!register_call(&m, &method));
    }
    m.md.fields[0].type_index = 1;
    m.md.fields.push(m.md.fields[0].clone());
    m.md.types[0].field_count = 2;
    assert!(!register_call(&m, &method));
    m.md.types[0].field_count = 1;
    method.parameters = vec![param; 7];
    assert!(!register_call(&m, &method));
}

#[test]
fn only_a_proven_scalar_literal_can_cross_the_pair() {
    let words = [PAIR, 0xbd400120, CALL, RET]; // ldr s0,[x9]
    let code = words
        .into_iter()
        .flat_map(u32::to_le_bytes)
        .collect::<Vec<_>>();
    let g = Graph::build(0x1000, &code, |_| 0, 0).unwrap();
    let mut a = Analysis::default();
    a.track(&g);
    let call = &g.steps[2];
    assert!(a.confirm_pair(call, a.loads[&op_id(call, 0).unwrap()], 1));
    a.calls.insert(call.ins.pc, 42);
    let mut facts = Facts::default();
    assert!(a.consumed_dispatch(&g, &facts).is_empty());
    facts
        .derefs
        .insert(g.steps[1].written(crate::graph::V0).unwrap(), "0.1F".into());
    assert_eq!(a.consumed_dispatch(&g, &facts).len(), 2);
}

#[test]
fn offset_must_be_the_loaded_word_and_not_the_address_writeback() {
    // ldr w9,[x10,#0]! ; add w9,w10,#2
    assert!(!check_inputs(
        [(8, 0xb8400d49), (9, 0x11000949)],
        8,
        1,
        Slot::Constant(2)
    ));
    // A post-index load updates the table cursor on the fast path.
    assert!(!check(Some((8, 0xb8404549)), 8, 1, Slot::Constant(2)));
}

#[test]
fn branch_target_cannot_occupy_a_managed_argument_register() {
    // ldp x1,x2,[x3] ; blr x1 ; ret, with MethodInfo in x2.
    let bytes = [0xa9400861u32, 0xd63f0020, RET]
        .into_iter()
        .flat_map(u32::to_le_bytes)
        .collect::<Vec<_>>();
    let g = Graph::build(0x1000, &bytes, |_| 0, 0).unwrap();
    let mut a = Analysis::default();
    a.track(&g);
    let call = &g.steps[1];
    let origin = a.loads[&op_id(call, 0).unwrap()];
    assert!(!a.confirm_pair(call, origin, 2));
}

#[test]
fn split_vtable_reads_must_exhaust_both_uses_of_the_class_pointer() {
    const CLASS: u32 = 0xf9400002; // ldr x2,[x0]
    const ENTRY: u32 = 0xf940bc48; // ldr x8,[x2,#0x178]
    const COMPANION: u32 = 0xf940c041; // ldr x1,[x2,#0x180]
    for (a, b) in [(ENTRY, COMPANION), (COMPANION, ENTRY)] {
        for refine in [false, true] {
            // Until argument refinement x2 is also a possible argument.
            assert_eq!(
                consumed(&[CLASS, a, b, CALL, RET], true, refine),
                if refine { 3 } else { 2 }
            );
            assert_eq!(consumed(&[CLASS, a, b, CALL, RET], false, refine), 0);
        }
        assert_eq!(
            consumed(&[CLASS, 0xaa0203e4, a, b, CALL, RET], true, true),
            2
        );
        assert_eq!(
            consumed(&[CLASS, 0xd5033bbf, a, b, CALL, RET], true, true),
            2
        );
        assert_eq!(
            consumed(&[CLASS, a, 0xd5033bbf, b, CALL, RET], true, true),
            0
        );
        assert_eq!(
            consumed(&[CLASS, 0xaa0203e3, a, b + 32, CALL, RET], true, true),
            2
        );
    }
}

#[test]
fn private_virtual_loads_may_span_pure_computation_and_fixed_got_addresses() {
    const CLASS: u32 = 0xf9400002;
    const ENTRY: u32 = 0xf940bc48;
    const COMPANION: u32 = 0xf940c041;
    const GOT: u32 = 0xf940012a; // ldr x10,[x9]
    for i in 1..=3 {
        let mut ops = vec![CLASS, ENTRY, COMPANION, CALL, RET];
        ops.insert(i, GOT);
        assert_eq!(with_fixed_slot(&ops, true, true, Some(i)), 3);
        assert_eq!(consumed(&ops, true, true), if i == 1 { 2 } else { 0 });
        assert_eq!(with_fixed_slot(&ops, false, true, Some(i)), 0);
        ops[i] = 0x4a0b014a; // eor w10,w10,w11
        assert_eq!(consumed(&ops, true, true), 3);
        ops[i] = 0xf900012a; // str x10,[x9]
        assert_eq!(consumed(&ops, true, true), if i == 1 { 2 } else { 0 });
    }
    // A pure operation reading the class or target is an additional use.
    for (word, count) in [(0xca0b004a, 2), (0xca0b010a, 0)] {
        assert_eq!(
            consumed(&[CLASS, ENTRY, COMPANION, word, CALL, RET], true, true),
            count
        );
    }
}

#[test]
fn two_slot_reads_with_a_scheduled_argument_require_a_checked_receiver() {
    // cbz x0,ret; ldr x2,[x0]; ldr x4,[x3]; ldr x8,[x2,#24];
    // ldr x1,[x2,#32]; blr x8; ret
    let mut words = [
        0xb40000c0, 0xf9400002, 0xf9400064, 0xf9400c48, 0xf9401041, CALL, RET,
    ];
    assert_eq!(consumed(&words, true, true), 3);
    words[0] = 0xb40000c3; // different checked receiver
    assert_eq!(consumed(&words, true, true), 2);
    words[0] = 0xb40000c0;
    words[2] = 0xf9400044; // extra use of the class
    assert_eq!(consumed(&words, true, true), 2);
}

#[test]
fn private_virtual_reads_can_interleave_with_checked_argument_loads() {
    // cbz x0,ret; ldr x2,[x0]; ldr x8,[x2,#24]; ldr x1,[x2,#32]; blr x8; ret
    for (a, b) in [(0xf9400c48, 0xf9401041), (0xf9401041, 0xf9400c48)] {
        for pos in 2..=4 {
            let mut body = vec![0xb40000e0, 0xf9400002, a, b, CALL, RET];
            // An independent load on each side of the selected position.
            body.splice(pos..pos, [0xf9400064, 0xb94004a6]);
            assert_eq!(consumed(&body, true, true), 3, "{body:x?}");
            assert_eq!(consumed(&body, false, true), 0);
            body[0] = 0xb40000e3;
            assert!(consumed(&body, true, true) < 3);
        }
    }
    // ldp x8,x1,[x2,#24]; fadd s10,s1,s9; fcvt s2,d9
    let pair = [
        0xb40000c0, 0xf9400002, 0xa9418448, 0x1e29282a, 0x1e624122, CALL, RET,
    ];
    assert_eq!(consumed(&pair, true, true), 3);
}

#[test]
fn scheduled_dispatch_stops_at_writes_barriers_and_escaping_ssa_values() {
    let mut ops = [
        0xb40000e0, 0xf9400002, 0xf9400c48, 0xf9400064, 0xf9401041, 0xf9400064, CALL, RET,
    ];
    assert_eq!(consumed(&ops, true, true), 3);
    for op in [
        0xf9000064, // str x4,[x3]
        0xd5033bbf, // dmb ish
        0xc8dffc64, // ldar x4,[x3]
        0xf8408464, // ldr x4,[x3],#8
        0xf9400044, // ldr x4,[x2], second consumer of class
        0xaa0803e4, // mov x4,x8, copy of target
        0xaa0203e4, // mov x4,x2, copy of class
    ] {
        ops[3] = op;
        assert_eq!(consumed(&ops, true, true), 0, "{op:x}");
    }
    ops[3] = 0xf9400064;
    ops[5] = 0xaa0103e4; // mov x4,x1, copy of MethodInfo
    assert_eq!(consumed(&ops, true, true), 0);
}
