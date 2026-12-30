use super::*;
use crate::graph::bit;

fn plan(change: impl FnOnce(&mut [u32]), bound: bool) -> LookupPlan {
    custom(|words| change(words), bound, true, 302)
}
fn custom(
    change: impl FnOnce(&mut Vec<u32>),
    bound: bool,
    class_fact: bool,
    count_offset: i64,
) -> LookupPlan {
    let mut words = vec![
        0xaa1e03f3, 0xaa0003f4, // save LR and object
        0xf9400288, 0x79425d09, 0xb4000129, // klass, count, cbz slow
        0xf940590a, 0x9100214a, // interface offsets
        0xf85f814b, 0xeb01017f, 0x54000100, // compare entry, b.eq fast
        0xf1000529, 0x9100414a, 0x54ffff61, // back edge
        0x52800042, 0xaa1403e0, 0x94000080, 0x14000005, // slow helper
        0xb9400149, 0x11000929, 0x8b29d108, 0x9104e100, // direct pair
        0xa9400408, 0xaa1403e0, 0xd63f0100, // invoke
        0xaa1303fe, 0xd65f03c0,
    ];
    change(&mut words);
    let bytes = words
        .into_iter()
        .flat_map(u32::to_le_bytes)
        .collect::<Vec<_>>();
    let mut g = Graph::build(0x1000, &bytes, |_| 7, bit(0)).unwrap();
    let mut a = Analysis::default();
    a.track(&g);
    a.tags = vec![Tag::Unknown; g.uses.len()];
    a.tags[1] = Tag::Class(12);
    if bound {
        let call = g
            .steps
            .iter()
            .find(|s| s.ins.flow == Flow::CallIndirect)
            .unwrap();
        let addr = a.loads[&op_id(call, 0).unwrap()];
        assert!(a.confirm_pair(call, addr, 1));
        a.calls.insert(call.ins.pc, 3);
    }
    g.refine_arguments(3, |s| {
        Some((
            if s.ins.flow == Flow::CallIndirect {
                1
            } else {
                7
            },
            1,
        ))
    });
    let mut facts = Facts::default();
    if class_fact {
        facts.classes.insert(1, 12);
    }
    let reads = a.consumed_dispatch(&g, &facts);
    a.lookup_plan(
        &g,
        &Evidence {
            reads: &reads,
            facts: &facts,
            vtable: 312,
            count_offset,
            accepts: &|t, ty, slot, pc| t == pc - 32 + 0x200 && ty == 12 && slot == 2,
        },
    )
}

#[test]
fn a_bound_private_dispatch_is_represented_by_the_invocation() {
    let p = plan(|_| {}, true);
    assert_eq!(p.skip.iter().filter(|&&x| x).count(), 5);
    assert_eq!(p.redirect.get(&0), Some(&6));
    assert!(p.silent.contains(&2) && p.silent.contains(&3) && p.silent.contains(&4));
    assert!(plan(|_| {}, false).redirect.is_empty());
}

#[test]
fn retain_foreign_effects_other_paths_and_mismatched_slots() {
    for (i, w) in [
        (3, 0x79425909),  // wrong field
        (5, 0xf9405d0a),  // wrong table
        (6, 0x9100114a),  // bad initial cursor
        (8, 0xeb02017f),  // wrong interface
        (9, 0x54000101),  // reversed comparison
        (10, 0xf1000929), // decrements twice
        (11, 0x9100614a), // wrong stride
        (13, 0x52800062), // different fallback slot
        (14, 0xaa1503e0), // different receiver
        (15, 0x94000081), // unrelated helper
        (17, 0xb9400549), // adjacent field
        (18, 0x11000d29), // different inline slot
        (19, 0x8b295108), // unsigned extension of the offset
        (19, 0x8b29cd08), // wrong extension/scale
        (20, 0x91050100), // wrong vtable
        (22, 0xaa1503e0), // other call receiver
    ] {
        assert!(
            plan(|v| v[i] = w, true).redirect.is_empty(),
            "changed instruction {i}"
        );
    }
}

#[test]
fn do_not_remove_a_pair_still_observable_after_the_lookup() {
    // Keep the pair pointer as an argument in addition to the two loads.
    let p = plan(|v| v[22] = 0xaa0003e0, true);
    assert!(p.redirect.is_empty());
}

#[test]
fn layout_and_declaration_need_independent_evidence() {
    assert!(custom(|_| {}, true, false, 302).redirect.is_empty());
    assert!(custom(|_| {}, true, true, 298).redirect.is_empty());
    assert!(
        !custom(|w| w[3] = 0x79425509, true, true, 298)
            .redirect
            .is_empty()
    );
}

#[test]
fn a_potentially_throwing_load_retains_the_original_receiver_check() {
    let p = custom(|words| words.insert(4, 0xf94002ec), true, true, 302);
    assert!(!p.redirect.is_empty());
    assert!(!p.silent.contains(&2));
}

#[test]
fn preserve_an_escaping_count_even_after_the_dispatch() {
    let p = custom(
        |words| {
            words.insert(4, 0xaa0903f5);
            let last = words.len() - 2;
            words[last] = 0xaa1503fe;
        },
        true,
        true,
        302,
    );
    assert!(p.redirect.is_empty());
}
