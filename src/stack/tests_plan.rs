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
