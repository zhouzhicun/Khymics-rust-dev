use super::*;
use crate::{
    graph::exception::ExceptionEdge,
    helpers::Helper,
    input::Inputs,
    model::Model,
    native::{CatchType, ExceptionAction, ExceptionSite},
};

fn bytes(words: &[u32]) -> Vec<u8> {
    words.iter().flat_map(|w| w.to_le_bytes()).collect()
}

#[test]
fn coverage_preserves_both_aliases_and_includes_outlined_faults() {
    let calls = [0, 2, 3].map(|i| ExceptionEdge {
        call: 0x1000 + i * 4,
        landing_pad: 0x1040,
        site: 0,
    });
    let verify = |copy, fault, edges: &[ExceptionEdge]| {
        let code = bytes(&[0x94000008, copy, 0xd63f0100, 0x94000008, 0xd65f03c0]);
        let g = Graph::build(0x1000, &code, |_| 0, 0).unwrap();
        covered(&g, 0..3, fault, edges, 19, 22)
    };
    assert!(verify(0xaa0003f4, Some(3), &calls));
    assert!(!verify(0xaa0003f3, Some(3), &calls));
    assert!(!verify(0x2a0003f6, Some(3), &calls));
    assert!(!verify(0xaa0003f4, None, &calls));
    assert!(!verify(0xaa0003f4, Some(3), &calls[..2]));
    assert!(!verify(0xaa0003f4, Some(3), &[calls[0], calls[2]]));
}

#[test]
fn copied_lookup_requires_identical_managed_and_foreign_routes() {
    let mut elf = crate::native::tests::example();
    elf[0x480..0x48b].copy_from_slice(b"Example.dll");
    let data = Inputs {
        elf,
        metadata: crate::metadata::tests::fixture(31, 4),
    };
    let mut m = Model::load(&data).unwrap();
    let pc = |i: u32| 0x1000 + 4 * u64::from(i);
    let bl = |i: u32, target| 0x94000000 | (target - i);
    for (i, name) in [
        (80, "__cxa_begin_catch"),
        (84, "__cxa_end_catch"),
        (88, "_Unwind_Resume"),
        (92, pad::RETHROW),
        (96, "cxa_terminate_caught"),
    ] {
        m.helpers.insert(pc(i), Helper::new(name, 1, false));
    }
    let normal = [0xb4000093, 0xf9400268, bl(2, 72), 0xd63f0100, 0xd65f03c0];
    let g = Graph::build(pc(0), &bytes(&normal), |_| 0, 0).unwrap();
    let release = Release {
        lookup: &g.steps[1..4],
        rx: 19,
        slot: 22,
        pending: 20,
        guarded: true,
        check: pc(4),
    };
    let dispatch = Dispatch {
        landing_pad: pc(5),
        branch: pc(5),
        matched: pc(5),
        unmatched: pc(12),
        filter: 1,
        exception_regs: 1 << 21,
        writes: 1 << 21,
        requires_replay: false,
    };
    // The first path branches backwards to either the normal release
    // or the pending-object test. The second path has its own copy.
    let pad = [
        0xaa1503e0,
        bl(6, 80),
        0xf9400014,
        bl(8, 84),
        0xaa1f03f5, // 5..9
        0xb5fffef3,
        0x17fffff9, // 10..11 CBNZ X19 -> 1, B -> 4
        0xaa1f03f4,
        0x14000002,
        0xaa0003f5, // 12..14
        0xb4000093,
        0xf9400268,
        bl(17, 72),
        0xd63f0100, // 15..18
        0xb5000074,
        0xaa1503e0,
        bl(21, 88),
        0xaa1403e0,
        bl(23, 92),
        bl(24, 96),
    ];
    let site = |from, to, landing: Option<u32>| ExceptionSite {
        start: pc(from),
        end: pc(to),
        landing_pad: landing.map(pc),
        action_offset: 0,
        actions: if landing == Some(24) {
            vec![ExceptionAction::Catch {
                target: CatchType::Any,
                filter: 2,
            }]
        } else {
            vec![]
        },
    };
    let mut sites = [
        site(5, 8, None),
        site(8, 9, Some(14)),
        site(17, 19, Some(24)),
        site(19, 23, None),
        site(23, 24, Some(24)),
    ];
    let check = |ops: &[u32], d: &Dispatch, sites: &[ExceptionSite]| {
        let buf = bytes(&[normal.as_slice(), ops].concat());
        let code = Detached::new(pc(0), &buf, &g);
        release
            .exceptional(
                &Wrapper {
                    model: &m,
                    code: &code,
                    sites,
                },
                d,
            )
            .is_some()
    };
    assert!(check(&pad, &dispatch, &sites));
    for (i, word) in pad.iter().enumerate() {
        let mut bad = pad;
        bad[i] = word ^ 1;
        assert!(
            !check(&bad, &dispatch, &sites),
            "accepted mutation at {}",
            i + 5
        );
    }
    let mut branch = pad;
    branch[4] = 0x17fffff7; // unconditional jump to the original CBZ
    assert!(check(&branch, &dispatch, &sites));
    for r in [19, 20, 22] {
        assert!(!check(
            &pad,
            &Dispatch {
                writes: 1 << r,
                ..dispatch
            },
            &sites
        ));
    }
    sites[2].actions.clear();
    assert!(!check(&pad, &dispatch, &sites));
}
