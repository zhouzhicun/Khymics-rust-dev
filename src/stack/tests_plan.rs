use super::{Action::*, Plan};
use crate::graph::{Graph, SP};

const ALLOC: u32 = 0xd10083ff; // sub sp,sp,#32
const FREE: u32 = 0x910083ff;
const PUT: u32 = 0xf90003e0; // str x0,[sp]
const GET: u32 = 0xf94003e1; // ldr x1,[sp]
const SAVE: u32 = 0xa9bf7bfd; // stp fp,lr,[sp,#-16]!
const RESTORE: u32 = 0xa8c17bfd;
const CALL: u32 = 0x94000008;
const RET: u32 = 0xd65f03c0;
const PC: u64 = 0x1000;

fn plan(words: &[u32], size: Option<u64>) -> (Graph, Plan) {
    let bytes = words
        .iter()
        .copied()
        .flat_map(u32::to_le_bytes)
        .collect::<Vec<_>>();
    let g = Graph::build(PC, &bytes, |_| 0xff, 0).unwrap();
    let p = Plan::new(&g, |_| size);
    (g, p)
}

#[test]
fn matching_abi_area_and_post_increment_are_not_application_state() {
    let (g, p) = plan(
        &[
            0xa9be53f3, // stp x19,x20,[sp,#-32]!
            0xa9017bfd, // stp fp,lr,[sp,#16]
            0x910043fd, // add fp,sp,#16
            CALL, 0xd63f0120, // blr x9
            0xa9417bfd, 0xa8c253f3, // ldp x19,x20,[sp],#32
            RET,
        ],
        None,
    );
    assert!(p.silent(g.steps[0].written(SP).unwrap()), "{}", g.dump());
    for i in [0, 1, 5, 6] {
        for n in 0..2 {
            assert_eq!(p.action(PC + i * 4, n), Drop, "{}", g.dump());
        }
    }
    assert_eq!(p.locals(), 0);
}

#[test]
fn floating_point_preserved_registers_are_distinct_from_gprs() {
    let (g, p) = plan(
        &[
            0x6dbe27e8, // stp d8,d9,[sp,#-32]!
            0xa9017bfd, CALL, 0xa9417bfd, 0x6cc227e8, // ldp d8,d9,[sp],#32
            RET,
        ],
        None,
    );
    for n in 0..2 {
        assert_eq!(p.action(PC, n), Drop, "{}", g.dump());
        assert_eq!(p.action(PC + 16, n), Drop, "{}", g.dump());
    }
}

#[test]
fn bad_restores_or_arguments_are_observable() {
    for (words, size) in [
        (vec![SAVE, CALL, RESTORE, RET], Some(16)),
        (vec![SAVE, 0x910003e0, CALL, RESTORE, RET], None), // mov x0,sp
        (vec![SAVE, CALL, 0xa8c107e0, RET], None),          // ldp x0,x1,...
        (vec![SAVE, CALL, RESTORE, 0xaa1d03e0, RET], None), // read fp outside epilogue
        (vec![SAVE, 0xf90007e0, CALL, RESTORE, RET], None), // overwrite lr
        (vec![SAVE, CALL, 0x910043ff, RET], None),          // missing restore
    ] {
        let (g, p) = plan(&words, size);
        assert_eq!(p.action(PC, 0), Keep, "{}", g.dump());
    }
}

#[test]
fn normalized_alias_is_local_and_pure_frame_values_are_silent() {
    let (g, p) = plan(
        &[ALLOC, 0x910003f3, 0xf9000261, CALL, GET, FREE, RET],
        Some(0),
    );
    assert_eq!(p.locals(), 1, "{}", g.dump());
    assert_eq!(p.action(PC + 8, 0), Save(0));
    assert_eq!(p.action(PC + 16, 0), Load(0));
    assert!(p.silent(g.steps[0].written(SP).unwrap()));
    assert!(p.silent(g.steps[1].written(19).unwrap()));
}

#[test]
fn every_path_must_initialize_before_use() {
    let (g, p) = plan(
        &[
            ALLOC, 0xb4000060, // cbz x0,else
            PUT, 0x14000002, // b done
            0xf90003e1, // else: str x1,[sp]
            GET, FREE, RET,
        ],
        Some(0),
    );
    assert_eq!(p.action(PC + 20, 0), Load(0), "{}", g.dump());
    for middle in [
        vec![0xb4000040, PUT, GET],        // cbz skips store
        vec![GET, PUT, 0xb5ffffc0],        // first loop read is uninitialized
        vec![PUT, FREE, ALLOC, GET],       // released and later reused
        vec![PUT, 0xf84207e2, ALLOC, GET], // ldr x2,[sp],#32 also pops
    ] {
        let words = [&[ALLOC][..], &middle, &[FREE, RET]].concat();
        let (g, p) = plan(&words, Some(0));
        assert_eq!(p.locals(), 0, "{}", g.dump());
    }
}

#[test]
fn unknown_effects_escape_and_overlaps_do_not_forward_old_values() {
    for middle in [
        vec![CALL],
        vec![0xd63f0120],
        vec![0xffff_ffff],
        vec![0xb90007e1],                                     // str w1,[sp,#4]
        vec![0xf8696be1],                                     // ldr x1,[sp,x9]
        vec![0x910003f3, 0xf9000053],                         // mov x19,sp; str x19,[x2]
        vec![0x910003f3, 0xb4000040, 0x910023f3, 0xf9400262], // disagreeing alias PHI
        vec![0x910003f3, 0xc8dffe62],                         // ldar x2,[x19]
        vec![0x398003e2],                                     // ldrsb x2,[sp]
    ] {
        let words = [&[ALLOC, PUT][..], &middle, &[GET, FREE, RET]].concat();
        let (g, p) = plan(&words, None);
        assert_eq!(p.locals(), 0, "{}", g.dump());
        assert_eq!(p.action(PC + 4, 0), Keep, "{}", g.dump());
    }
    for ptr in [0x910003e0, 0x910003e8] {
        let (g, p) = plan(&[ALLOC, PUT, ptr, CALL, GET, FREE, RET], Some(0));
        assert_eq!(p.locals(), 0, "{}", g.dump());
        if ptr == 0x910003e0 {
            assert!(!p.silent(g.steps[0].written(SP).unwrap()));
        }
    }
}

#[test]
fn caller_arguments_and_outgoing_window_are_kept() {
    let (g, p) = plan(
        &[
            ALLOC, PUT, 0xf90007e0, // str x0,[sp,#8]
            CALL, GET, 0xf94007e0, 0xf94013e2, // ldr x2,[sp,#32] (incoming)
            FREE, RET,
        ],
        Some(8),
    );
    assert_eq!(p.action(PC + 4, 0), Keep);
    assert_eq!(p.action(PC + 16, 0), Keep);
    assert_eq!(p.action(PC + 8, 0), Save(0), "{}", g.dump());
    assert_eq!(p.action(PC + 20, 0), Load(0));
    assert_eq!(p.get(&(PC + 24)), None);
    assert!(!p.silent(g.steps[0].written(SP).unwrap()));
}

#[test]
fn partial_escape_or_unresolved_live_exit_keeps_the_entire_pair() {
    for words in [
        vec![SAVE, 0x910003e0, CALL, RESTORE, RET], // address of fp also exposes lr
        vec![SAVE, 0xb4000040, 0xd61f0120, RESTORE, RET], // br x9 with a live frame
    ] {
        let (g, p) = plan(&words, None);
        for n in 0..2 {
            assert_eq!(p.action(PC, n), Keep, "{}", g.dump());
        }
    }
}

#[test]
fn tail_exit_and_return_must_both_restore_the_pair() {
    for tail in [0x14000100, 0xd61f0120] {
        let (g, p) = plan(&[SAVE, CALL, 0xb4000060, RESTORE, RET, RESTORE, tail], None);
        for i in [0, 3, 5] {
            for n in 0..2 {
                assert_eq!(p.action(PC + i * 4, n), Drop, "{}", g.dump());
            }
        }
    }
}

#[test]
fn an_aligned_single_lr_save_may_have_one_unused_word() {
    let (g, p) = plan(
        &[
            0xf81e0ffe, // str lr,[sp,#-32]!
            0xa9014ff4, // stp x20,x19,[sp,#16]
            CALL, 0xa9414ff4, // ldp x20,x19,[sp,#16]
            0xf84207fe, // ldr lr,[sp],#32
            RET,
        ],
        None,
    );
    for (i, n) in [(0, 0), (1, 0), (1, 1), (3, 0), (3, 1), (4, 0)] {
        assert_eq!(p.action(PC + i * 4, n), Drop, "{}", g.dump());
    }
    let (_, p) = plan(&[0xf81f0ffe, CALL, 0xf84107fe, RET], None);
    assert_eq!(p.action(PC, 0), Drop);
}

#[test]
fn padding_cannot_hide_a_real_slot_or_stack_escape() {
    for mid in [
        vec![0xf90007e0, CALL], // explicit outgoing argument
        vec![CALL, 0xf90007e0], // store of the call result
        vec![0x910023e0, CALL], // &padding escapes to the callee
        vec![CALL, 0xf90003e0], // overwritten saved lr
    ] {
        let words = [
            &[0xf81e0ffe, 0xa9014ff4][..],
            &mid,
            &[0xa9414ff4, 0xf84207fe, RET],
        ]
        .concat();
        let (g, p) = plan(&words, None);
        assert_eq!(p.action(PC, 0), Keep, "{}", g.dump());
        assert_eq!(p.action(PC + 12, 0), Keep);
    }
    // An arbitrary larger hole does not prove adjacency of the save area.
    let (_, p) = plan(
        &[0xf81d0ffe, 0xa9024ff4, CALL, 0xa9424ff4, 0xf84307fe, RET],
        None,
    );
    assert_eq!(p.action(PC, 0), Keep);
}

#[test]
fn escaped_local_below_a_padded_save_is_still_observable_across_calls() {
    let (g, p) = plan(
        &[
            0xd100c3ff, // sub sp,sp,#48
            0xf9000bfe, // str lr,[sp,#16]
            0xa9024ff4, // stp x20,x19,[sp,#32]
            0xf90003e1, // str x1,[sp]
            0x910003e0, // mov x0,sp
            CALL, 0xf90003e0, // str x0,[sp]
            GET, 0xa9424ff4, // ldp x20,x19,[sp,#32]
            0xf9400bfe, // ldr lr,[sp,#16]
            0x9100c3ff, // add sp,sp,#48
            RET,
        ],
        None,
    );
    for i in [1, 2, 8, 9] {
        assert_eq!(p.action(PC + 4 * i, 0), Drop, "{}", g.dump());
    }
    for i in [3, 6, 7] {
        assert_eq!(p.action(PC + 4 * i, 0), Keep, "{}", g.dump());
    }
    assert_eq!(p.locals(), 0);
}

#[test]
fn unobserved_pointer_copy_keeps_locals_but_not_the_separate_save_area() {
    let start = [
        ALLOC, 0xa9017bfd, // stp fp,lr,[sp,#16]
        0x910003e9, // mov x9,sp
        0xa90027ff, // stp xzr,x9,[sp]
    ];
    let end = [CALL, GET, 0xa9417bfd, FREE, RET];
    let (g, p) = plan(&[&start[..], &end].concat(), Some(0));
    assert_eq!(p.action(PC + 4, 0), Drop, "{}", g.dump());
    assert_eq!(p.action(PC + 24, 1), Drop);
    assert_eq!(p.action(PC + 12, 0), Keep);
    assert_eq!(p.action(PC + 12, 1), Keep);
    assert_eq!(p.action(PC + 20, 0), Keep);
    assert!(!p.silent(g.steps[2].written(9).unwrap()));
    for other in [
        vec![0xf94007ea], // ldr x10,[sp,#8]
        vec![0xb9400fea], // partial reload
        vec![0xb9000fea], // overlapping store
        vec![0xf9000009], // externally stored frame pointer
    ] {
        let (g, p) = plan(&[&start[..], &other, &end].concat(), Some(0));
        assert_eq!(p.action(PC + 4, 0), Keep, "{}", g.dump());
    }
    let (_, p) = plan(&[&start[..], &end].concat(), None);
    assert_eq!(p.action(PC + 4, 0), Keep); // unknown stack arguments
    let alias_read = [0x910003e0, CALL, 0xf9400800, 0xa9417bfd, FREE, RET]; // returned pointer alias
    let (_, p) = plan(&[&start[..], &alias_read].concat(), Some(0));
    assert_eq!(p.action(PC + 4, 0), Keep);
    let mut alias = start;
    alias[2] = 0x910043e9; // pointer into the save area
    let (_, p) = plan(&[&alias[..], &end].concat(), Some(0));
    assert_eq!(p.action(PC + 4, 0), Keep);
}

#[test]
fn a_proven_nonreturning_cold_path_can_have_a_private_lr_spill() {
    let test = |middle: &[u32], stops: bool, outgoing| {
        let mut words = vec![0xb4000040u32, RET, 0xf81f0ffe]; // cbz x0,cold; ret; str lr,[sp,#-16]!
        words.extend(middle);
        words.push(CALL);
        let bytes = words
            .into_iter()
            .flat_map(u32::to_le_bytes)
            .collect::<Vec<_>>();
        let g = Graph::build_with_islands(PC, &bytes, |_| 0xff, 0, |_| stops, |_| None).unwrap();
        Plan::new(&g, |_| outgoing).action(PC + 8, 0)
    };
    assert_eq!(test(&[], true, Some(0)), Drop);
    assert_eq!(test(&[], false, Some(0)), Keep);
    assert_eq!(test(&[], true, None), Keep);
    assert_eq!(test(&[], true, Some(8)), Keep);
    assert_eq!(test(&[0x910003e0], true, Some(0)), Keep);
    assert_eq!(test(&[GET], true, Some(0)), Save(0)); // live read still observes the stored value
}

#[test]
fn a_join_cannot_bound_the_extent_of_an_escaped_pointer() {
    for other in [
        0x910023e0, // add x0,sp,#8, a 16-byte read could reach fp
        0x91003fe0, // add x0,sp,#15, even a halfword read overlaps fp
        0xaa1f03e0, // non-stack alternative
        0x910043e0, // add x0,sp,#16 points at saved fp
    ] {
        let words = [
            ALLOC, 0xa9017bfd, 0xb4000061, // cbz x1,else
            0x910003e0, // mov x0,sp
            0x14000002, // b call
            other, CALL, GET, 0xa9417bfd, FREE, RET,
        ];
        let (g, p) = plan(&words, None);
        assert_eq!(p.action(PC + 4, 0), Keep, "{}", g.dump());
        assert_eq!(p.action(PC + 28, 0), Keep);
        let mut load = words;
        load[6] = 0xf9400001; // ldr x1,[x0] still cannot be localized
        let (_, p) = plan(&load, None);
        assert_eq!(p.get(&(PC + 24)), None);
        assert_eq!(p.action(PC + 4, 0), Keep);
    }
}

#[test]
fn aligned_low_mask_orr_preserves_the_frame_origin() {
    let read = |base, mask| {
        let words = [
            ALLOC, base, mask, 0xf90007e0, // str x0,[sp,#8]
            0xf9400121, // ldr x1,[x9]
            FREE, RET,
        ];
        plan(&words, None).1
    };
    for base in [0x910003f3, 0x910023f3] {
        // sp or sp + 8
        let p = read(base, 0xb27d0269); // orr x9,x19,#8
        assert_eq!(p.get(&(PC + 16)), Some(&-24));
        assert_eq!(p.action(PC + 12, 0), Save(0));
        assert_eq!(p.action(PC + 16, 0), Load(0));
    }
    for mask in [0xb27c0269, 0x321d0269, 0xaa010269] {
        // bit 4, W register, register mask
        let p = read(0x910003f3, mask);
        assert_eq!(p.get(&(PC + 16)), None);
        assert_eq!(p.action(PC + 12, 0), Keep);
    }
}

fn managed_input() -> crate::input::Inputs {
    let mut elf = crate::native::tests::example();
    elf[0x480..0x48b].copy_from_slice(b"Example.dll");
    let mut put =
        |addr: usize, value: u64| elf[addr..addr + 8].copy_from_slice(&value.to_le_bytes());
    put(0x530, 4);
    put(0x538, 0x700);
    for (i, bits) in [0x80110000, 0x00020000, 0x00180000, 0x00130000]
        .into_iter()
        .enumerate()
    {
        put(0x700 + i * 8, 0x780 + i as u64 * 16);
        put(0x788 + i * 16, bits);
    }
    crate::input::Inputs {
        elf,
        metadata: crate::metadata::tests::fixture(31, 4),
    }
}

#[test]
fn scratch_x8_is_dead_only_for_a_direct_proven_result() {
    use crate::model::{AddressMethods, Model};
    let input = managed_input();
    let mut m = Model::load(&input).unwrap();
    m.md.types[0].bitfield = 1;
    let (g, _) = plan(
        &[
            ALLOC, PUT, 0xb4000040, // cbz x0,call
            0x910003e8, // mov x8,sp only on one incoming path
            CALL, GET, FREE, RET,
        ],
        None,
    );
    let action = |m: &Model<'_>| {
        Plan::build(&g, |_| Some(0), Some((m, &Default::default()))).action(PC + 20, 0)
    };
    assert_eq!(action(&m), Keep);
    m.address_map.insert(PC + 48, AddressMethods::Single(0));
    for (ty, expected) in [(1, Load(0)), (0, Keep), (3, Keep)] {
        m.md.methods[0].return_type = ty;
        assert_eq!(action(&m), expected, "{}", g.dump());
    }
}

#[test]
fn a_lower_pointer_copy_does_not_bound_the_storage_behind_a_receiver() {
    use crate::model::{AddressMethods, Model};
    let input = managed_input();
    let mut m = Model::load(&input).unwrap();
    m.md.types[0].bitfield = 1;
    let f = &mut m.md.methods[0];
    f.flags = 0;
    f.parameters.clear();
    m.address_map.insert(PC + 52, AddressMethods::Single(0));
    // Only eight bytes separate the receiver/result from saved FP.
    // The copy below it proves nothing about the upper bound.
    for (reg, result) in [(0, 1), (8, 0)] {
        let (g, _) = plan(
            &[
                ALLOC,
                0xa9017bfd,
                0x910023e9,
                0xf90003e9,       // add x9,sp,#8; str x9,[sp]
                0x910023e0 | reg, // address in x0 or x8
                CALL,
                0xf94007e1,
                0xa9417bfd,
                FREE,
                RET,
            ],
            None,
        );
        m.md.methods[0].return_type = result;
        let p = Plan::build(&g, |_| Some(0), Some((&m, &Default::default())));
        for offset in [4, 12, 24, 28] {
            assert_eq!(p.action(PC + offset, 0), Keep);
        }
    }
}

#[test]
fn only_a_complete_register_signature_bounds_an_indirect_call() {
    use crate::{infer::Analysis, model::Model};
    let input = managed_input();
    let mut m = Model::load(&input).unwrap();
    let (g, _) = plan(&[ALLOC, PUT, 0xd63f0120, GET, FREE, RET], None);
    let action =
        |m: &Model<'_>, a: &Analysis| Plan::build(&g, |_| None, Some((m, a))).action(PC + 12, 0);
    let mut a = Analysis::default();
    assert_eq!(action(&m, &a), Keep);
    a.calls.insert(PC + 8, 0);
    let method = &mut m.md.methods[0];
    method.return_type = 1;
    method.parameters[0].type_index = 1;
    assert_eq!(action(&m, &a), Load(0));
    m.md.methods[0].parameters[0].type_index = 0;
    assert_eq!(action(&m, &a), Keep);
    let args = &mut m.md.methods[0].parameters;
    args[0].type_index = 1;
    args.resize(7, args[0].clone()); // receiver + 7 args spills MethodInfo*
    assert_eq!(action(&m, &a), Keep);
}

fn boxed_plan(middle: &[u32], outgoing: Option<u64>) -> (Graph, Plan) {
    let input = managed_input();
    let mut m = crate::model::Model::load(&input).unwrap();
    let mut words = vec![
        0xf81e0ffe, // str lr,[sp,#-32]!
        0xa9014ff4, // stp x20,x19,[sp,#16]
    ];
    words.extend_from_slice(middle);
    words.extend([0xa9414ff4, 0xf84207fe, RET]);
    let (g, _) = plan(&words, None);
    for s in &g.steps {
        if s.ins.word == CALL
            && let crate::arm64::Flow::Call(target) = s.ins.flow
        {
            m.helpers.insert(
                target,
                crate::helpers::Helper::new("il2cpp_value_box", 2, true),
            );
        }
    }
    let p = Plan::build(&g, |_| outgoing, Some((&m, &Default::default())));
    (g, p)
}

#[test]
fn a_box_source_marks_only_the_possible_read_suffix() {
    let (g, p) = boxed_plan(
        &[
            0xb9000fe8, // str w8,[sp,#12]
            0x910033e1, // add x1,sp,#12
            CALL, 0xb9400fe2, // ldr w2,[sp,#12]
        ],
        Some(0),
    );
    assert_eq!(p.action(PC, 0), Drop, "{}", g.dump());
    assert_eq!(p.action(PC + 28, 0), Drop);
    // Neither the payload nor any potential higher fields are private.
    for i in [1, 2, 5, 6] {
        assert_eq!(p.action(PC + i * 4, 0), Keep);
    }
    assert!(!p.silent(g.steps[3].written(1).unwrap()));
    assert_eq!(p.locals(), 0);
    let (_, p) = boxed_plan(&[0x910023e1, CALL], Some(0)); // starts just after saved lr
    assert_eq!(p.action(PC, 0), Drop);
}

#[test]
fn boxed_payloads_cannot_hide_aliases_or_unknown_call_arguments() {
    for middle in [
        vec![0x91001fe1, CALL], // payload starts in the last byte of saved lr
        vec![0x910023e1, CALL, 0x910003e1, CALL], // second read starts lower
        vec![0x910023e1, CALL, 0x910023e1, 0x94000010], // unknown second callee
        vec![0x910023e0, CALL], // address in class argument
        vec![0x910023e1, 0x910023e8, CALL], // possible indirect result
        vec![0x910023e1, 0xf90007e1, CALL], // pointer copied to memory
        vec![0x910023e1, CALL, 0xb94007e2], // partial alias of saved lr
        vec![0x910023e1, CALL, 0xb90007e2], // partial overwrite of saved lr
        vec![0xb4000060, 0x910023e1, 0x14000002, 0x910003e1, CALL], // mixed incoming addresses
        vec![0x910023e1, CALL, 0xb4000060, FREE, ALLOC], // one path frees and reallocates the frame
    ] {
        let (g, p) = boxed_plan(&middle, Some(0));
        assert_eq!(p.action(PC, 0), Keep, "{}", g.dump());
    }
    for size in [None, Some(8)] {
        let (_, p) = boxed_plan(&[0x910023e1, CALL], size);
        assert_eq!(p.action(PC, 0), Keep);
    }
}

const DEF_S: u32 = 0xbd400121; // ldr s1,[x9]
const PUT_S: u32 = 0xbd0003e1; // str s1,[sp]
const GET_S: u32 = 0xbd4003e2; // ldr s2,[sp]
const USE_S: u32 = 0x1e232840; // fadd s0,s2,s3
const USE_D: u32 = 0x1e632840; // fadd d0,d2,d3
const USE_Q: u32 = 0x4e23d440; // fadd v0.4s,v2.4s,v3.4s

#[test]
fn full_width_fp_spills_keep_each_load_and_store_across_register_calls() {
    for (src, put, get, consumer) in [
        (DEF_S, PUT_S, GET_S, USE_S),
        (0xfd400121, 0xfd0003e1, 0xfd4003e2, USE_D),
        (0x3dc00121, 0x3d8003e1, 0x3dc003e2, USE_Q),
    ] {
        let (g, p) = plan(&[ALLOC, src, put, CALL, get, consumer, FREE, RET], Some(0));
        assert_eq!(p.action(PC + 8, 0), Save(0), "{}", g.dump());
        assert_eq!(p.action(PC + 16, 0), Load(0));
        assert_eq!(p.locals(), 1);
    }
    let (g, p) = plan(
        &[
            ALLOC, 0x2d400921, 0x2d000be1, CALL, 0x2d4013e3, 0x1e242865, FREE, RET,
        ],
        Some(0),
    );
    // Paired registers keep their own per-element definitions and uses.
    for n in 0..2 {
        assert_eq!(p.action(PC + 8, n), Save(1 - n), "{}", g.dump());
        assert_eq!(p.action(PC + 16, n), Load(1 - n));
    }
}

#[test]
fn fp_spills_refuse_truncation_inactive_lanes_and_implicit_consumers() {
    for seq in [
        // Q8 may lose its upper half across a call even without an SSA kill.
        vec![0x3dc00128, CALL, 0x3d8003e8, 0x3dc003e2, USE_Q],
        vec![0x3dc00121, 0x3d8003e1, 0x3dc003e8, CALL, 0x4e23d500],
        vec![0xfd400121, PUT_S, GET_S, USE_S], // D source
        vec![0x3dc00121, PUT_S, GET_S, USE_S], // Q source
        vec![DEF_S, PUT_S, GET_S, USE_D],
        vec![DEF_S, PUT_S, GET_S, USE_Q],
        vec![DEF_S, PUT_S, GET_S, USE_S, USE_D],
        vec![DEF_S, PUT_S, GET_S, 0x6e0c0443], // mov v3.s[1],v2.s[0]
        vec![PUT_S, GET_S, USE_S],             // unknown entry register
        vec![DEF_S, CALL, PUT_S, GET_S, USE_S], // clobbered source
        vec![DEF_S, PUT_S, GET_S, 0xb4000040, 0xfd400122, USE_S], // mixed source phi
        vec![DEF_S, PUT_S, GET_S, 0xb4000040, 0xbd400122, USE_S, USE_D],
        vec![DEF_S, PUT_S, GET_S, 0xb4000040, 0xbd400122, USE_Q],
    ] {
        let words = [&[ALLOC][..], &seq, &[FREE, RET]].concat();
        let (g, p) = plan(&words, Some(0));
        assert_eq!(p.locals(), 0, "{}", g.dump());
    }
}

#[test]
fn private_fp_slot_requires_non_escape_and_assignment_on_every_path() {
    for (seq, window) in [
        (vec![DEF_S, PUT_S, CALL], None),
        (vec![DEF_S, PUT_S, CALL], Some(8)),
        (vec![DEF_S, PUT_S, 0x910003e0, CALL], Some(0)), // exposed address
        (vec![DEF_S, PUT_S, 0x910003e8, CALL], Some(0)), // indirect result
        (vec![DEF_S, PUT_S, 0x39000fe1], Some(0)),       // high byte overwritten
        (vec![DEF_S, 0xb4000040, PUT_S], Some(0)),       // bypassing store
        (vec![DEF_S, PUT_S, FREE, ALLOC], Some(0)),
    ] {
        let words = [&[ALLOC][..], &seq, &[GET_S, USE_S, FREE, RET]].concat();
        let (g, p) = plan(&words, window);
        assert_eq!(p.locals(), 0, "{}", g.dump());
    }
}

#[test]
fn word_spills_truncate_known_integer_sources_and_reject_unknown_views() {
    const WORD: u32 = 0xb90003e1; // str w1,[sp]
    const READ: u32 = 0xb94003e2; // ldr w2,[sp]
    let add = 0x11000401; // add w1,w0,#1
    for store in [WORD, 0xb90003ff] {
        let (g, p) = plan(&[ALLOC, add, store, CALL, READ, FREE, RET], Some(0));
        assert_eq!(p.action(PC + 8, 0), SaveWord(0), "{}", g.dump());
        assert_eq!(p.action(PC + 16, 0), Load(0));
    }
    for mid in [
        vec![0x2a0003e1, WORD],       // mov w1,w0 could be bool
        vec![0x91000401, WORD],       // X producer
        vec![add, WORD, 0x39000fe2],  // partial overwrite
        vec![add, 0xb4000040, WORD],  // skipped initialization
        vec![add, WORD, FREE, ALLOC], // previous lifetime
    ] {
        let words = [&[ALLOC][..], &mid, &[READ, FREE, RET]].concat();
        let (g, p) = plan(&words, Some(0));
        assert_eq!(p.locals(), 0, "{}", g.dump());
    }
    let (_, p) = plan(&[ALLOC, add, WORD, CALL, READ, FREE, RET], None);
    assert_eq!(p.locals(), 0);
}

#[test]
fn bounded_payload_retains_its_own_storage_and_disjoint_simd_locals() {
    let input = managed_input();
    let mut m = crate::model::Model::load(&input).unwrap();
    for (start, expected) in [(0x910013e1, true), (0x91000fe1, false), (0x910003e1, false)] {
        let (g, _) = plan(
            &[ALLOC, DEF_S, PUT_S, start, CALL, GET_S, USE_S, FREE, RET],
            Some(0),
        );
        m.helpers.insert(
            PC + 48,
            crate::helpers::Helper::new("il2cpp_value_box", 2, true),
        );
        let p = Plan::build(&g, |_| Some(0), Some((&m, &Default::default())));
        assert_eq!(p.locals(), usize::from(expected), "{}", g.dump());
        assert_eq!(p.action(PC + 8, 0), if expected { Save(0) } else { Keep });
        assert_eq!(p.action(PC + 20, 0), if expected { Load(0) } else { Keep });
        let unknown = Plan::build(&g, |_| None, Some((&m, &Default::default())));
        assert_eq!(unknown.locals(), 0);
    }
}

#[test]
fn conditional_saves_below_a_managed_payload_are_not_private_locals() {
    let input = managed_input();
    let mut m = crate::model::Model::load(&input).unwrap();
    m.helpers.insert(
        PC + 48,
        crate::helpers::Helper::new("il2cpp_value_box", 2, true),
    );
    let words = [
        0xb40000e0, ALLOC,      // bypass this frame entirely
        0xa9007bfd, // stp fp,lr,[sp]
        0x910043e1, // add x1,sp,#16
        CALL, 0xa9407bfd, FREE, RET,
    ];
    let (g, _) = plan(&words, Some(0));
    let p = Plan::build(&g, |_| Some(0), Some((&m, &Default::default())));
    assert_eq!(p.locals(), 0, "{}", g.dump());
    assert_eq!(p.action(PC + 8, 1), Keep);
}

fn fp_signature_input() -> crate::input::Inputs {
    let mut data = managed_input();
    data.elf[0x79a] = 12; // float
    data.elf[0x7aa] = 13; // double
    data
}

#[test]
fn incoming_float_spills_require_the_matching_abi_view_and_live_definition() {
    let data = fp_signature_input();
    let mut m = crate::model::Model::load(&data).unwrap();
    for (type_index, middle, expected) in [
        (1, vec![PUT_S, CALL, GET_S, USE_S], true),
        (2, vec![PUT_S, CALL, GET_S, USE_S], false),
        (1, vec![PUT_S, CALL, GET_S, USE_D], false),
        (1, vec![CALL, PUT_S, GET_S, USE_S], false),
        (1, vec![PUT_S, 0x39000fe1, GET_S, USE_S], false),
        (1, vec![PUT_S, 0x910003e0, CALL, GET_S, USE_S], false),
        (2, vec![0xfd0003e1, CALL, 0xfd4003e2, USE_D], true),
        (1, vec![0xfd0003e1, CALL, 0xfd4003e2, USE_D], false),
    ] {
        let f = &mut m.md.methods[0];
        f.flags = 16;
        f.generic_container = -1;
        f.return_type = 1;
        f.parameters[0].type_index = 1;
        f.parameters.resize(2, f.parameters[0].clone());
        f.parameters[1].type_index = type_index;
        let words = [&[ALLOC][..], &middle, &[FREE, RET]].concat();
        let (g, _) = plan(&words, Some(0));
        let p = Plan::for_method(
            &g,
            |_| Some(0),
            Some((&m, &Default::default())),
            None,
            Some(0),
        );
        assert_eq!(p.locals(), usize::from(expected), "{}", g.dump());
    }
}

#[test]
fn fp_spills_check_real_call_inputs_results_and_returns_independently() {
    use crate::model::{AddressMethods, Model};
    let data = fp_signature_input();
    let mut m = Model::load(&data).unwrap();
    let f = &mut m.md.methods[0];
    f.flags = 16;
    f.generic_container = -1;
    f.return_type = 1;
    f.parameters[0].type_index = 1;
    const S0_STORE: u32 = 0xbd0003e0;
    const S0_LOAD: u32 = 0xbd4003e0;
    // Only the direct call has a proved return view. A clobber is never a result.
    for (op, ty, expected) in [(CALL, 1, true), (CALL, 2, false), (0xd63f0120, 1, false)] {
        let words = [ALLOC, op, S0_STORE, GET_S, USE_S, FREE, RET];
        m.address_map.insert(PC + 36, AddressMethods::Single(0));
        m.md.methods[0].return_type = ty;
        let (g, _) = plan(&words, Some(0));
        let p = Plan::for_method(
            &g,
            |_| Some(0),
            Some((&m, &Default::default())),
            None,
            Some(0),
        );
        assert_eq!(p.locals(), usize::from(expected), "{}", g.dump());
    }
    // A libm signature proves both implicit operands. RET must still
    // agree with the method signature independently.
    for (a, b, ret, want) in [
        ("sinf", "sinf", 1, 2),
        ("sin", "sinf", 1, 1),
        ("sinf", "sin", 1, 0),
        ("sinf", "sinf", 2, 1),
    ] {
        m.md.methods[0].return_type = ret;
        m.helpers
            .insert(PC + 36, crate::helpers::libm::import(a).unwrap());
        m.helpers
            .insert(PC + 48, crate::helpers::libm::import(b).unwrap());
        let words = [
            ALLOC, CALL, S0_STORE, S0_LOAD, CALL, 0xbd0007e0, 0xbd4007e0, FREE, RET,
        ];
        let bytes = words
            .into_iter()
            .flat_map(u32::to_le_bytes)
            .collect::<Vec<_>>();
        let g = Graph::build(PC, &bytes, |t| m.call_mask(t), m.return_mask(0)).unwrap();
        let p = Plan::for_method(
            &g,
            |_| Some(0),
            Some((&m, &Default::default())),
            None,
            Some(0),
        );
        assert_eq!(p.locals(), want, "{}", g.dump());
    }
}

#[test]
fn private_fp_spill_at_join_requires_all_incoming_definitions_to_match() {
    for (other, expected) in [
        (0xbd400141, true),
        (0xfd400141, false),
        (0x3dc00141, false),
        (0xd503201f, false),
    ] {
        let (g, p) = plan(
            &[
                ALLOC, 0xb4000060, DEF_S, 0x14000002, other, PUT_S, GET_S, USE_S, FREE, RET,
            ],
            Some(0),
        );
        assert_eq!(p.locals(), usize::from(expected), "{}", g.dump());
    }
}

#[test]
fn scalar_spills_require_matching_views_through_every_join_and_backedge() {
    // Both a diamond and a loop with mutually dependent joins on V2.
    for (src, put, get, alt, use_) in [
        (DEF_S, PUT_S, GET_S, 0xbd400122, USE_S),
        (0xfd400121, 0xfd0003e1, 0xfd4003e2, 0xfd400122, USE_D),
    ] {
        for back in [0xd503201f, 0xb5ffffa2] {
            let (g, p) = plan(
                &[ALLOC, src, put, get, 0xb4000040, alt, use_, back, FREE, RET],
                Some(0),
            );
            assert_eq!(p.action(PC + 8, 0), Save(0), "{}", g.dump());
            assert_eq!(p.action(PC + 12, 0), Load(0));
        }
    }
    // The whole loop is unsafe when another edge provides a wider
    // value, or one of the users observes upper bits of the reload.
    for (alt, consumer) in [
        (0xfd400122, USE_S),
        (0xbd400122, USE_D),
        (0xbd400122, USE_Q),
        (0xbd400122, 0x6e0c0443),
    ] {
        let (g, p) = plan(
            &[
                ALLOC, DEF_S, PUT_S, GET_S, 0xb4000040, alt, USE_S, 0xb5ffffa2, consumer, FREE, RET,
            ],
            Some(0),
        );
        assert_eq!(p.locals(), 0, "{}", g.dump());
    }
}

#[test]
fn low_scalar_spill_through_full_vector_copies_needs_one_width() {
    // LDR s1; MOV v4.16b,v1.16b; STR s4; LDR s5; MOV v2.16b,v5.16b.
    let words = [
        ALLOC, DEF_S, 0x4ea11c24, 0xbd0003e4, 0xbd4003e5, 0x4ea51ca2, USE_S, FREE, RET,
    ];
    let (g, p) = plan(&words, Some(0));
    assert_eq!(p.action(PC + 12, 0), Save(0), "{}", g.dump());
    assert_eq!(p.action(PC + 16, 0), Load(0));
    for (i, bad) in [
        (2, 0x0ea11c24),
        (2, 0x4ea31c24),
        (5, 0x0ea51ca2),
        (6, USE_D),
        (6, USE_Q),
    ] {
        let mut changed = words;
        changed[i] = bad;
        let (g, p) = plan(&changed, Some(0));
        assert_eq!(p.locals(), 0, "{}", g.dump());
    }
    let mut mixed = words.to_vec();
    mixed.insert(7, USE_Q);
    assert_eq!(plan(&mixed, Some(0)).1.locals(), 0);
}

#[test]
fn full_copy_aliases_and_phi_alternatives_must_agree() {
    for (alt, n) in [(0xbd400122, 1), (0xfd400122, 0), (0x3dc00122, 0)] {
        let (g, p) = plan(
            &[
                ALLOC, DEF_S, PUT_S, 0xbd4003e5, 0x4ea51ca2, 0xb4000040, alt, USE_S, FREE, RET,
            ],
            Some(0),
        );
        assert_eq!(p.locals(), n, "{}", g.dump());
    }
}
