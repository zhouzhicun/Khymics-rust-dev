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
    with_join(change, bound, class_fact, count_offset, None)
}
fn with_join(
    change: impl FnOnce(&mut Vec<u32>),
    bound: bool,
    class_fact: bool,
    count_offset: i64,
    joined: Option<i32>,
) -> LookupPlan {
    with_facts(change, bound, class_fact, count_offset, joined, |_, _| {})
}
fn with_facts(
    change: impl FnOnce(&mut Vec<u32>),
    bound: bool,
    class_fact: bool,
    count_offset: i64,
    joined: Option<i32>,
    mark: impl FnOnce(&Graph, &mut Facts),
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
    if let Some(ty) = joined {
        facts.joined_classes.insert(1, ty);
    }
    mark(&g, &mut facts);
    let reads = a.consumed_dispatch(&g, &facts);
    a.lookup_plan(
        &g,
        &Evidence {
            reads: &reads,
            facts: &facts,
            vtable: 312,
            count_offset,
            generic: &|_, _, _, _| false,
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
fn joined_slot_preserves_interface_lookup_guards() {
    let run = |ty, bound| with_join(|_| {}, bound, false, 302, Some(ty));
    assert_eq!(run(12, true).redirect.get(&0), Some(&6));
    assert!(run(13, true).redirect.is_empty());
    assert!(run(12, false).redirect.is_empty());
    let changed = with_join(|w| w[8] = 0xeb02017f, true, false, 302, Some(12));
    assert!(changed.redirect.is_empty());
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
    assert_eq!(p.guards.len(), 1);

    // A second user of the class still needs its actual value.
    let shared = custom(|words| words.insert(4, 0xf940010c), true, true, 302);
    assert!(!shared.redirect.is_empty());
    assert!(!shared.silent.contains(&2) && shared.guards.is_empty());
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

#[test]
fn private_pair_survives_integer_argument_scheduling_only() {
    let run = |ops: &[u32]| {
        custom(
            |w| {
                // Keep the synthetic helper address relative to the BLR.
                w[15] += ops.len() as u32;
                w.splice(22..22, ops.iter().copied());
            },
            true,
            true,
            302,
        )
    };
    for ops in [
        &[0x12001e82][..],         // and w2,w20,#255
        &[0x7100029f, 0x1a9f07e2], // cmp w20,#0; cset w2,ne
    ] {
        let p = run(ops);
        assert_eq!(p.redirect.get(&0), Some(&6));
        assert!(p.silent.iter().all(|&i| i < 22));
    }
    for op in [
        0x12001c22, // and w2,w1,#255 exposes hidden MethodInfo
        0x12001d02, // and w2,w8,#255 exposes the target
        0xf9400282, // ldr x2,[x20] may throw
        0xf9000282, // str x2,[x20]
        0xd5033bbf, // dmb ish
    ] {
        assert!(run(&[op]).redirect.is_empty(), "{op:x}");
    }
}

#[test]
fn only_an_immutable_slot_address_can_cross_the_lookup() {
    let run = |fixed: bool| {
        with_facts(
            |w| {
                w[15] += 1;
                w.insert(21, 0xf94002a2); // ldr x2,[x21]
            },
            true,
            true,
            302,
            None,
            |g, facts| {
                let id = dst(&g.steps[21]).unwrap();
                facts.slots.insert(id, "marker".into());
                if fixed {
                    facts.fixed_slot_addresses.insert(id);
                }
            },
        )
    };
    assert!(run(false).redirect.is_empty());
    let p = run(true);
    assert_eq!(p.redirect.get(&0), Some(&6));
    assert!(!p.silent.contains(&21));
}

fn dynamic_plan(change: impl FnOnce(&mut [u32]), matched: bool) -> LookupPlan {
    let mut words = [
        0xaa1e03f3u32,
        0xaa0003f4, // save LR and receiver
        0xf9400288,
        0xf94002f5, // klass, closed MethodInfo
        0x79425d09,
        0xf94012a1,
        0x7940a2a2,
        0xb4000129, // count, interface, slot, cbz
        0xf940590a,
        0x9100214a, // seed
        0xf85f814b,
        0xeb01017f,
        0x540000e0, // probe
        0xf1000529,
        0x9100414a,
        0x54ffff61, // next
        0xaa1403e0,
        0x94000080,
        0x14000005, // slow path
        0xb9400149,
        0x0b020129,
        0x8b29d108,
        0x9104e100, // offset + matched slot
        0xf9400400,
        0xaa1503e1,
        0x940000a0, // pair.method, spec, resolver
        0xaa0003e1,
        0xf9400428,
        0xaa1403e0,
        0xd63f0100, // hidden arg, pointer, object, BLR
        0xaa1303fe,
        0xd65f03c0,
    ];
    change(&mut words);
    let bytes = words
        .into_iter()
        .flat_map(u32::to_le_bytes)
        .collect::<Vec<_>>();
    let mut g = Graph::build(0x1000, &bytes, |a| if a == 0x1244 { 7 } else { 3 }, bit(0)).unwrap();
    let mut a = Analysis::default();
    a.track(&g);
    let mut facts = Facts::default();
    facts.specs.insert(g.steps[3].written(21).unwrap(), 15);
    if matched {
        a.calls.insert(g.steps[29].ins.pc, 2);
    }
    g.refine_arguments(3, |s| {
        Some((
            match s.ins.flow {
                Flow::CallIndirect => 1,
                Flow::Call(0x1244) => 7,
                _ => 3,
            },
            1,
        ))
    });
    a.lookup_plan(
        &g,
        &Evidence {
            reads: &HashSet::new(),
            facts: &facts,
            vtable: 312,
            count_offset: 302,
            accepts: &|_, _, _, _| false,
            generic: &|lookup, resolver, spec, call| {
                let pc = call.ins.pc;
                crate::infer::generic::private_target(call, 1)
                    && (lookup, resolver, spec, pc) == (0x1244, 0x12e4, 15, 0x1074)
            },
        },
    )
}

#[test]
fn generic_lookup_needs_private_resolver_and_same_dynamic_slot() {
    let p = dynamic_plan(|_| {}, true);
    assert_eq!(p.redirect.get(&0), Some(&6));
    assert_eq!(p.skip.iter().filter(|&&v| v).count(), 5);
    assert!(p.silent.contains(&2) && p.silent.contains(&4));
    assert!(dynamic_plan(|_| {}, false).redirect.is_empty());
    let alias = dynamic_plan(
        |words| {
            words[27] = 0xf9400421; // ldr x1, [x1,#8]
            words[29] = 0xd63f0020; // blr x1
        },
        true,
    );
    assert!(alias.redirect.is_empty());
    for (i, w) in [
        (5, 0xf94016a1),  // adjacent class field
        (6, 0x7940a2c2),  // slot of a different MethodInfo
        (17, 0x94000081), // different fallback
        (20, 0x0b030129), // other fast path slot
        (20, 0x0b020069), // same slot, wrong offset
        (23, 0xf9400000), // method pointer, not MethodInfo
        (24, 0xaa1603e1), // another generic argument list
        (25, 0x940000a1), // different helper
        (26, 0xf9000280), // observable write
        (27, 0xf9400028), // nonvirtual method pointer
        (28, 0xaa1503e0), // wrong receiver
        (30, 0xf9000295), // outside metadata user (must keep the load)
    ] {
        let changed = dynamic_plan(|words| words[i] = w, true);
        if i == 30 {
            assert!(changed.retired.len() < p.retired.len());
        } else {
            assert!(
                changed.redirect.is_empty(),
                "unexpected fold after patch at {i}"
            );
        }
    }
}
