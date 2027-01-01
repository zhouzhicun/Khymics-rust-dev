use super::*;
#[test]
fn requires_matching_helper_slot_class_and_branch() {
    for (branch, off, load, helper, expected) in [
        (0x35000048, 224, 0xb940e008, true, true),
        (0x34000048, 224, 0xb940e008, true, false),
        (0x35000048, 228, 0xb940e008, true, false),
        (0x35000048, 224, 0xb940e028, true, false),
        (0x35000048, 224, 0xb940e008, false, false),
    ] {
        let ops = [
            0xf9400000u32,
            load,
            branch,
            0x94000030,
            0xaa1303fe,
            0xd65f03c0,
        ];
        let code: Vec<_> = ops.into_iter().flat_map(u32::to_le_bytes).collect();
        let g = Graph::build(0, &code, |_| 1, 0).unwrap();
        let mut f = Facts::default();
        let class = g.steps[0].written(0).unwrap();
        f.classes.insert(class, 1);
        let a = recognize(
            &g,
            &f,
            Addresses::collect(&g, &f, HashMap::new(), None),
            Some(off),
            |_| helper,
            (|_| Some(1), |_: &Step, _| None),
            |_, _| false,
        );
        assert_eq!(a.heads.contains(&0), expected, "{}", g.dump());
        assert_eq!(a.consumed.contains(&class), expected);
    }
}

fn graph(ops: &[u32]) -> Graph {
    let code: Vec<_> = ops.iter().copied().flat_map(u32::to_le_bytes).collect();
    Graph::build(0, &code, |_| 1, 0).unwrap()
}
fn plan(g: &Graph, loads: &[(usize, u8)], uses: HashMap<Id, u32>) -> Initializers {
    let mut facts = Facts::default();
    for &(i, r) in loads {
        facts.classes.insert(g.steps[i].written(r).unwrap(), 7);
    }
    recognize(
        g,
        &facts,
        Addresses::collect(g, &facts, uses, Some(184)),
        Some(224),
        |_| true,
        (|_| Some(7), |_: &Step, _| None),
        |_, _| false,
    )
}
#[test]
fn scheduled_flag_needs_full_width_copy_and_no_clobber() {
    for (scheduled, copy, expected) in [
        (0x90000017, 0xaa0803e0, true), // adrp; mov x0,x8
        (0xaa0103f3, 0xaa0803e0, true),
        (0xf9000261, 0xaa0803e0, false), // intervening store
        (0xf9400261, 0xaa0803e0, false), // unknown read
        (0x90000017, 0x2a0803e0, false), // mov w0,w8
        (0x90000017, 0xaa0903e0, false), // wrong source
    ] {
        let g = graph(&[
            0xf9400288, 0xb940e109, scheduled, 0x35000069, copy, 0x94000030, 0xaa1303fe, 0xd65f03c0,
        ]);
        let p = plan(&g, &[(0, 8)], HashMap::new());
        assert_eq!(p.heads.contains(&0), expected, "{}", g.dump());
        assert_eq!(p.loads.contains(&1), expected);
    }
}

#[test]
fn reload_needs_identical_slot_and_no_observable_phi_uses() {
    for (reload, storage, extra, lifted, expected) in [
        (0xf9400280, 0xf9405c08, 0xd503201f, true, true),
        (0xf94002a0, 0xf9405c08, 0xd503201f, true, false), // different slot
        (0xf9400280, 0xf9405808, 0xd503201f, true, false), // wrong storage displacement
        (0xf9400280, 0xf9405c08, 0xaa0003f4, true, false), // class escapes
        (0xf9400280, 0xf9405c08, 0xd503201f, false, false), // unknown field
    ] {
        let g = graph(&[
            0xf9400280, 0xb940e008, 0x35000068, 0x94000030, reload, storage, 0xf9400109, extra,
            0xaa1303fe, 0xd65f03c0,
        ]);
        let mut uses = HashMap::new();
        if lifted {
            uses.insert(g.steps[5].written(8).unwrap(), 1);
        }
        let p = plan(&g, &[(0, 0), (4, 0)], uses);
        assert_eq!(p.heads.contains(&0), expected, "{}", g.dump());
        assert_eq!(p.retired_phis.len(), usize::from(expected));
        for i in [0, 4] {
            assert_eq!(
                p.consumed.contains(&g.steps[i].written(0).unwrap()),
                expected
            )
        }
    }
}

#[test]
fn jointly_accounts_for_field_read_and_later_storage_phi() {
    let g = graph(&[
        0xf9400280, 0xb940e008, 0x35000068, 0x94000030, 0xf9400280, // class phi
        0xf9405c08, 0xf940010a, // read field through x8
        0xb940e009, 0x35000089, 0x94000030, 0xf9400288, 0xf9405d08, // storage phi
        0xf940010b, 0xaa1303fe, 0xd65f03c0,
    ]);
    let before = g.steps[5].written(8).unwrap();
    let joined = g.steps[12].read(8).unwrap();
    let loads = &[(0, 0), (4, 0), (10, 8)];
    let p = plan(&g, loads, HashMap::from([(before, 1), (joined, 1)]));
    assert_eq!(p.heads.len(), 2, "{}", g.dump());
    assert_eq!(p.retired_phis.len(), 2);
    assert!(p.consumed.contains(&before));
    let partial = plan(&g, loads, HashMap::from([(joined, 1)]));
    assert_eq!(partial.heads.len(), 1);
    assert!(!partial.consumed.contains(&before));
}

fn guard_wrapper(mut words: Vec<u32>, change: impl FnOnce(&mut Vec<u32>)) -> Initializers {
    // BL destination 0xC8. Entries map an exact target and unsigned load to
    // a separate guarded thunk. The input is deliberately not a typed class.
    let key = (0xc8, words[0] & 0xfffffc00);
    change(&mut words);
    let g = graph(&words);
    let mut p = Initializers::default();
    p.wrappers(&g, &HashMap::from([(key, 0x200)]));
    p
}

#[test]
fn guarded_adapters_preserve_both_class_and_context_results() {
    for (load, test, join) in [
        (0x3944d408, 0x37000048, 0xf9400009), // class bit and joined X0
        (0xf9401808, 0xb5000048, 0xf9400009), // RGCTX pointer
        (0xb940e008, 0x35000048, 0xd503201f), // cctor, void
        (0x3944d409, 0x37000049, 0xd503201f), // scratch register may vary
    ] {
        let words = vec![load, test, 0x94000030, join, 0xaa1303fe, 0xd65f03c0];
        let p = guard_wrapper(words.clone(), |_| {});
        assert_eq!(p.guarded.get(&2).map(|p| p.0), Some(0x200), "{load:x}");
        assert!(p.heads.contains(&0) && p.loads.contains(&0));
        assert!(p.retired_phis.is_empty());
        for (i, xor) in [
            (0, 32),         // wrong pointer
            (0, 0x400),      // wrong field
            (0, 1),          // another output
            (1, 1),          // another test source
            (1, 0x01000000), // wrong polarity
            (2, 1),          // another slow call
        ] {
            assert!(
                guard_wrapper(words.clone(), |w| w[i] ^= xor)
                    .guarded
                    .is_empty(),
                "{load:x} {i} {xor:x}"
            );
        }
    }
}

#[test]
fn guarded_adapter_rejects_extra_effects_and_live_clobbers() {
    let run = |change: fn(&mut Vec<u32>)| {
        guard_wrapper(
            vec![
                0x3944d408, 0x37000048, 0x94000030, 0xf9400009, 0xaa1303fe, 0xd65f03c0,
            ],
            change,
        )
    };
    for change in [
        (|w: &mut Vec<u32>| w[1] ^= 0x80000) as fn(&mut Vec<u32>), // wrong bit
        |w| w[3] = 0xaa0803f4,                                     // clobber escapes via joined X8
        |w| w[3] = 0xaa0103f4, // another live caller-saved register
        |w| {
            w[1] += 32;
            w[2] -= 1;
            w.insert(2, 0xf90002a8);
        }, // slow arm store
        |w| {
            w[2] -= 1;
            w.insert(1, 0xf90002a8);
        }, // intervening store
    ] {
        assert!(run(change).guarded.is_empty());
    }
    let void = vec![
        0xb940e008, 0x35000048, 0x94000030, 0xf9400009, 0xaa1303fe, 0xd65f03c0,
    ];
    assert!(guard_wrapper(void, |_| {}).guarded.is_empty());
}

#[test]
fn scheduled_field_access_requires_independent_storage() {
    for (op, proven, ok) in [
        (0xb9005e7f, true, true), // str wzr,[x19,#92]
        (0xb9005e7f, false, false),
        (0xbc2a7a60, true, true), // str s0,[x19,x10,lsl #2]
        (0xbc2a7a60, false, false),
        (0xb8287bff, false, false), // sp with an arbitrary index
        (0xb90007ff, false, true),  // str wzr,[sp,#4]
        (0xb8004e7f, true, false),  // base writeback
        (0x94000080, true, false),  // call
        (0xd5033bbf, true, false),  // memory barrier
        (0xb900e01f, false, false), // possibly the flag itself
    ] {
        let g = graph(&[
            0xf9400280, 0xb940e008, op, 0x35000048, 0x94000030, 0xaa1303fe, 0xd65f03c0,
        ]);
        let mut f = Facts::default();
        let class = g.steps[0].written(0).unwrap();
        f.classes.insert(class, 7);
        let a = recognize(
            &g,
            &f,
            Addresses::collect(&g, &f, HashMap::new(), None),
            Some(224),
            |_| true,
            (|_| Some(7), |_: &Step, _| None),
            |s, bytes| proven && s.read(19) == Some(19) && bytes == 4,
        );
        assert_eq!(a.heads.contains(&0), ok, "{}", g.dump());
        assert!(!a.loads.contains(&2));
    }
}

#[test]
fn shared_completion_read_is_retired_only_after_both_uses() {
    let shared = |second| {
        let g = graph(&[
            0xf9400280, 0xb940e008, 0x340000a1, // class, completion, independent CBZ
            0x35000048, 0x94000030, 0xaa1303fe, 0xd65f03c0, second, 0x94000030, 0xaa1303fe,
            0xd65f03c0,
        ]);
        let p = plan(&g, &[(0, 0)], HashMap::new());
        let klass = g.steps[0].written(0).unwrap();
        let flag = g.steps[1].written(8).unwrap();
        (
            p.heads.len(),
            p.loads.contains(&1),
            p.consumed.contains(&flag),
            p.consumed.contains(&klass),
        )
    };
    assert_eq!(shared(0x35000048), (2, true, true, true));
    // A second use testing the opposite polarity still needs its original
    // read. A wrong target or an alternate entry cannot supply a proof.
    assert_eq!(shared(0x34000048), (1, false, false, false));
}

#[test]
fn scheduled_flag_crosses_only_pure_register_calculations() {
    for (interposed, accepted) in [
        (0x1e20cc29, true),  // FCSEL
        (0x1e212800, true),  // FADD
        (0x6b0a027f, true),  // CMP
        (0xd5033bbf, false), // DMB ISH
        (0x88dffe69, false), // LDAR
        (0x910003e0, false), // overwrites helper argument
        (0xf9000261, false), // possible alias
        (0x94000030, false), // independent BL
    ] {
        let g = graph(&[
            0xf9400280, 0xb940e008, interposed, 0x35000048, 0x94000030, 0xaa1303fe, 0xd65f03c0,
        ]);
        let p = plan(&g, &[(0, 0)], HashMap::new());
        assert_eq!(p.heads.contains(&0), accepted, "{}", g.dump());
    }
}

#[test]
fn identical_class_slot_after_conditional_reload_consumes_only_the_phi() {
    for (slot, expected) in [(0xf9400280, true), (0xf94002a0, false)] {
        let g = graph(&[
            0xf9400280, 0x34000061, 0x94000044, slot, // reload after a user call
            0xb940e008, 0x35000048, 0x94000030, 0xaa1303fe, 0xd65f03c0,
        ]);
        let p = plan(&g, &[(0, 0), (3, 0)], HashMap::new());
        assert_eq!(p.heads.contains(&2), expected, "{}", g.dump());
        assert!(!p.heads.contains(&0));
        assert_eq!(p.retired_phis.len(), usize::from(expected));
        // The first pointer is also an observable argument to the
        // independent user call. The reload only supplies the merge.
        let original = g.steps[0].written(0).unwrap();
        assert_eq!(g.steps[2].read(0), Some(original));
        assert!(!p.consumed.contains(&original));
        assert_eq!(
            p.consumed.contains(&g.steps[3].written(0).unwrap()),
            expected
        );
    }
}

#[test]
fn guarded_loop_needs_the_same_reload_and_two_private_phis() {
    for (reload, extra, ok) in [
        (0xf9400280, 0xd503201f, true),
        (0xf94002a0, 0xd503201f, false), // reload uses a different pointer
        (0xf9400280, 0xaa0003f6, false), // joined value escapes
        (0xf9400280, 0xaa1503e0, false), // back edge no longer carries the merge
    ] {
        let g = graph(&[
            0xf9400280, 0xb940e008, 0x35000068, 0x94000030, reload, extra,
            0x35ffff73, // CBNZ w19, pc-20
            0xaa1303fe, 0xd65f03c0,
        ]);
        let p = plan(&g, &[(0, 0), (4, 0)], HashMap::new());
        assert_eq!(p.heads.contains(&1), ok, "{}", g.dump());
        assert_eq!(p.retired_phis.len(), if ok { 2 } else { 0 });
    }
}

#[test]
fn class_identity_can_cross_distinct_registers_only_for_the_same_fixed_slot() {
    let g = graph(&[
        0xf9400280, 0xb940e008, 0x35000068, 0x94000030, 0xf94002a0, 0xf9405c08, 0xf9400109,
        0xaa1303fe, 0xd65f03c0,
    ]);
    let (original, reload) = (
        g.steps[0].written(0).unwrap(),
        g.steps[4].written(0).unwrap(),
    );
    for (addr, ty, ok) in [(88, 7, true), (80, 7, false), (88, 8, false)] {
        let mut f = Facts::default();
        f.classes.extend([(original, 7), (reload, ty)]);
        f.class_slots.extend([(original, 88), (reload, addr)]);
        let a = Addresses::collect(
            &g,
            &f,
            HashMap::from([(g.steps[5].written(8).unwrap(), 1)]),
            Some(184),
        );
        let p = recognize(
            &g,
            &f,
            a,
            Some(224),
            |_| true,
            (|_| Some(7), |_: &Step, _| None),
            |_, _| false,
        );
        assert_eq!(p.heads.contains(&0), ok);
    }
}

#[test]
fn cycle_accepts_only_proved_static_storage_users() {
    for (storage, covered, ok) in [
        (0xf9405c08, true, true),
        (0xf9405c08, false, false),
        (0xf9405808, true, false),
    ] {
        let g = graph(&[
            0xf9400280, 0xb940e008, 0x35000068, 0x94000030, 0xf9400280, storage, 0xf9400109,
            0x35ffff53, // CBNZ W19 to header at 4
            0xaa1303fe, 0xd65f03c0,
        ]);
        let mut known = HashMap::new();
        if covered {
            known.insert(g.steps[5].written(8).unwrap(), 1);
        }
        let p = plan(&g, &[(0, 0), (4, 0)], known);
        assert_eq!(p.heads.contains(&1), ok, "{}", g.dump());
        assert_eq!(p.retired_phis.len(), if ok { 2 } else { 0 });
    }
}

#[test]
fn a_following_mutable_reload_keeps_its_own_guard_and_the_class_merge() {
    for (slot, flag, extra, ok) in [
        (88, 0xb940e008, 0xd503201f, true),
        (80, 0xb940e008, 0xd503201f, false),
        (88, 0xb940e028, 0xd503201f, false),
        (88, 0xb940e008, 0xaa0003f6, false),
    ] {
        let g = graph(&[
            0xf9400280, 0xb940e008, 0x35000068, 0x94000030, 0xf9400280, extra, flag, 0x35000068,
            0x94000030, 0xf9400288, 0xaa1303fe, 0xd65f03c0,
        ]);
        let (first, second) = (
            g.steps[0].written(0).unwrap(),
            g.steps[4].written(0).unwrap(),
        );
        let mut f = Facts::default();
        f.classes.extend([(first, 7), (second, 7)]);
        f.class_slots.extend([(first, 88), (second, slot)]);
        let a = Addresses::collect(&g, &f, HashMap::new(), Some(184));
        let p = recognize(
            &g,
            &f,
            a,
            Some(224),
            |_| true,
            (|_| Some(7), |_: &Step, _| None),
            |_, _| false,
        );
        assert_eq!(p.heads.contains(&0), ok, "{}", g.dump());
        assert_eq!(p.loads.contains(&1), ok);
        assert!(!p.loads.contains(&6));
        assert!(!p.consumed.contains(&second));
        assert!(p.retired_phis.is_empty());
    }
}

#[test]
fn default_class_covers_only_private_reads_and_confirmed_initializers() {
    use crate::helpers::Helper;
    let init = Helper::new("il2cpp_codegen_runtime_class_init_guarded", 1, false);
    for (extra, helper, cover_class, cover_base) in [
        (0xd503201f, init, true, true),
        (0xaa0003f4, init, false, false), // class escapes in x20
        (0xaa1303f4, init, true, false),  // table escapes in x20
        (0xd503201f, Helper::new(init.name, 2, false), false, false),
        (0xd503201f, Helper::new(init.name, 1, true), false, false),
        (
            0xd503201f,
            Helper::new("il2cpp_codegen_initialize_runtime_metadata", 1, false),
            false,
            false,
        ),
    ] {
        let g = graph(&[
            0xf9400293, 0xf9401660, extra, 0xb940e008, 0x35000048, 0x94000030, 0xaa1503fe,
            0xd65f03c0,
        ]);
        let base = g.steps[0].written(19).unwrap();
        let class = g.steps[1].written(0).unwrap();
        let mut facts = Facts::default();
        facts.default_classes.push((class, Some(base), "Boolean"));
        let mut plan = Initializers::default();
        plan.wrappers(&g, &HashMap::from([((0xd4, 0xb940e000), 0x200)]));
        assert_eq!(plan.guarded.get(&5), Some(&(0x200, class)));
        plan.defaults(&g, &facts, &HashMap::from([(0x200, helper)]));
        assert_eq!(
            plan.defaults.get(&5).copied(),
            cover_class.then_some("Boolean")
        );
        assert_eq!(plan.consumed.contains(&class), cover_class);
        assert_eq!(plan.consumed.contains(&base), cover_base);
    }
}

#[test]
fn default_classes_sharing_one_table_require_complete_coverage() {
    use crate::helpers::Helper;
    let g = graph(&[
        0xf9400293, 0xf9401660, 0x94000030, 0xf9404660, 0x94000030, 0xaa1503fe, 0xd65f03c0,
    ]);
    let base = g.steps[0].written(19).unwrap();
    let init = Helper::new("il2cpp_runtime_class_init", 1, false);
    let mut facts = Facts::default();
    for (i, ty) in [(1, "Boolean"), (3, "Char")] {
        facts
            .default_classes
            .push((g.steps[i].written(0).unwrap(), Some(base), ty));
        let mut plan = Initializers::default();
        plan.defaults(&g, &facts, &HashMap::from([(0xc8, init), (0xd0, init)]));
        assert_eq!(plan.defaults.len(), facts.default_classes.len());
        assert_eq!(plan.consumed.contains(&base), i == 3);
    }
}

#[test]
fn guarded_static_reload_needs_same_memory_and_matching_nonnull_path() {
    let check = |guard: u32, between: u32, read: u32, post: u32, slot: u64, field: usize| {
        let g = graph(&[
            0xf9400280, 0xf9405c08, 0xf9401908, guard, // load from static storage
            between, 0xb940e009, 0x350000c9, 0x94000030, 0xf9400288, 0xf9405d08, read, post,
            0xaa0803f5, 0xaa1303fe, 0xd65f03c0,
        ]);
        let class = g.steps[0].written(0).unwrap();
        let after = g.steps[8].written(8).unwrap();
        let mut f = Facts::default();
        f.classes.extend([(class, 7), (after, 7)]);
        f.class_slots.extend([(class, 88), (after, slot)]);
        let used = HashMap::from([
            (g.steps[1].written(8).unwrap(), 1),
            (g.steps[9].written(8).unwrap(), 1),
        ]);
        let a = Addresses::collect(&g, &f, used, Some(184));
        let typed = |s: &Step, _| {
            Some(reload::Source::Static(
                7,
                if s.ins.pc == 40 { field } else { 1 },
            ))
        };
        let p = recognize(
            &g,
            &f,
            a,
            Some(224),
            |_| true,
            (|_| Some(7), typed),
            |_, _| false,
        );
        assert_eq!(p.heads.contains(&1), p.loads.contains(&5));
        assert!(!p.consumed.contains(&g.steps[10].written(8).unwrap()));
        p.heads.contains(&1)
    };
    let cbz = 0xb4000148; // CBZ X8, exit
    let test = 0xb4000048;
    let nop = 0xd503201f;
    let read = 0xf9401908;
    assert!(check(cbz, nop, read, test, 88, 1));
    assert!(!check(0xb5000148, nop, read, test, 88, 1));
    assert!(!check(cbz, nop, read, 0xb5000048, 88, 1));
    assert!(!check(cbz, 0xf9000128, read, test, 88, 1)); // intervening write
    assert!(!check(cbz, 0xd5033bbf, read, test, 88, 1)); // DMB ISH
    assert!(!check(cbz, nop, read + 1024, test, 88, 1));
    assert!(!check(cbz, nop, read, test, 96, 1));
    assert!(!check(cbz, nop, read, test, 88, 2));
}

#[test]
fn guarded_length_reload_requires_the_same_array_and_width() {
    let check = |read| {
        let g = graph(&[
            0xb9401a88, 0xf94002a0, 0xb940e009, 0x35000069, 0x94000030, read, 0xaa0803f5,
            0xaa1303fe, 0xd65f03c0,
        ]);
        let mut f = Facts::default();
        f.classes.insert(g.steps[1].written(0).unwrap(), 7);
        let a = Addresses::collect(&g, &f, HashMap::new(), Some(184));
        let typed = |_: &Step, _| Some(reload::Source::Length(20));
        let p = recognize(
            &g,
            &f,
            a,
            Some(224),
            |_| true,
            (|_| Some(7), typed),
            |_, _| false,
        );
        p.heads.contains(&0)
    };
    assert!(check(0xb9401a88));
    assert!(!check(0xb9401aa8));
    assert!(!check(0xf9400e88));
}

#[test]
fn constant_reload_requires_a_published_literal_and_the_original_slot() {
    let g = graph(&[0x35000048, 0x94000030, 0xf9400288, 0xd65f03c0]);
    let s = &g.steps[2];
    let id = s.written(8).unwrap();
    let mut f = Facts::default();
    f.literal_slots.insert(0, 0x5000);
    f.literal_slots.insert(20, 0x5000);
    f.slots.insert(20, "\"word\"".into());
    f.derefs.insert(id, "\"word\"".into());
    assert_eq!(reload::literal(&g, &f, s), None);
    f.fixed_slot_addresses.insert(20);
    assert_eq!(
        reload::literal(&g, &f, s),
        Some(reload::Source::Literal(0x5000))
    );
    f.literal_slots.insert(0, 0x5008);
    assert_eq!(reload::literal(&g, &f, s), None);
    f.literal_slots.insert(0, 0x5000);
    f.derefs.insert(id, "\"other\"".into());
    assert_eq!(reload::literal(&g, &f, s), None);
}

#[test]
fn guarded_default_tracks_the_pointer_copied_into_the_call_register() {
    use crate::helpers::Helper;
    let init = Helper::new("il2cpp_codegen_runtime_class_init_guarded", 1, false);
    for (copy, extra, fold, typed) in [
        (0xaa0803e0, 0xd503201f, true, true),
        (0xaa0803e0, 0xaa0803f4, true, false), // the class is also saved
        (0xaa0703e0, 0xd503201f, false, false), // another argument
        (0x2a0803e0, 0xd503201f, false, false), // truncated
        (0xaa0807e0, 0xd503201f, false, false), // shifted
        (0xaa0803e1, 0xd503201f, false, false), // wrong destination
    ] {
        let g = graph(&[
            0xf9400293, 0xf9401668, extra, 0xb940e109, 0x35000069, copy, 0x94000030, 0xaa1503fe,
            0xd65f03c0,
        ]);
        let base = g.steps[0].written(19).unwrap();
        let class = g.steps[1].written(8).unwrap();
        let mut facts = Facts::default();
        facts.default_classes.push((class, Some(base), "Boolean"));
        let mut plan = Initializers::default();
        plan.wrappers(&g, &HashMap::from([((0xd8, 0xb940e000), 0x200)]));
        assert_eq!(plan.heads.contains(&0), fold, "{copy:x} {}", g.dump());
        assert_eq!(plan.guarded.contains_key(&6), fold);
        assert_eq!(plan.expanded_arms.contains(&0), fold);
        plan.defaults(&g, &facts, &HashMap::from([(0x200, init)]));
        assert_eq!(plan.defaults.get(&6).copied(), typed.then_some("Boolean"));
        assert_eq!(plan.consumed.contains(&base), typed);
        assert_eq!(plan.consumed.contains(&class), typed);
        if typed {
            assert!(plan.consumed.contains(&g.steps[5].written(0).unwrap()));
        }
    }
}

#[test]
fn class_and_area_reloaded_together_need_two_closed_uses() {
    for (slow, extra, k, v, expected) in [
        (0xf9400280, 0xd503201f, 1, 1, true),
        (0xf94002a0, 0xd503201f, 1, 1, false), // mixed class slots
        (0xf9400280, 0xaa0803f6, 1, 1, false), // area escapes
        (0xf9400280, 0xaa0003f6, 1, 1, false), // class escapes
        (0xf9400280, 0xd503201f, 0, 1, false),
        (0xf9400280, 0xd503201f, 1, 0, false),
    ] {
        let g = graph(&[
            0xf9400280, 0xf9405c08, 0xb940e009, 0x35000089, // class, area, flag, cbnz
            0x94000030, slow, 0xf9405c08, // helper, reload class and area
            0xf940010a, 0xf9405c0b, 0xf940016c, extra, 0xaa1303fe, 0xd65f03c0,
        ]);
        let joined = g.steps[7].read(8).unwrap();
        let direct = g.steps[8].written(11).unwrap();
        let p = plan(
            &g,
            &[(0, 0), (5, 0)],
            HashMap::from([(joined, k), (direct, v)]),
        );
        assert_eq!(p.heads.contains(&0), expected, "{}", g.dump());
        if expected {
            assert_eq!(p.retired_phis.len(), 2);
            for (index, r) in [(0, 0), (1, 8), (5, 0), (6, 8), (8, 11)] {
                assert!(p.consumed.contains(&g.steps[index].written(r).unwrap()));
            }
        }
    }
}

#[test]
fn static_address_chain_after_user_calls_preserves_actual_loads() {
    let g = graph(&[
        0xf9400280, 0xf9405c08, 0x34000081, // class, area, cbz
        0x94000030, 0xf9400280, 0xf9405c08, 0xf9400109, 0x34000093, 0x94000030, 0xf9400280,
        0xf9405c08, 0xf940010a, 0xaa1303fe, 0xd65f03c0,
    ]);
    let a = g.steps[6].read(8).unwrap();
    let b = g.steps[11].read(8).unwrap();
    for (n, ok) in [(0, false), (1, true)] {
        let p = plan(
            &g,
            &[(0, 0), (4, 0), (9, 0)],
            HashMap::from([(a, 1), (b, n)]),
        );
        assert!(p.heads.is_empty() && p.loads.is_empty());
        assert_eq!(p.retired_phis.contains(&a), ok, "{}", g.dump());
        // Both address joins retire, independently of the call target.
        assert_eq!(p.area_copies.len(), 2 * usize::from(ok));
        assert_eq!(p.retired_phis.contains(&b), ok);
        for i in [1, 5, 10] {
            assert_eq!(p.consumed.contains(&g.steps[i].written(8).unwrap()), ok);
        }
    }
}

#[test]
fn mutable_value_keeps_both_incoming_paths_when_address_joins_retire() {
    for (off, source, escape, same_slot) in [
        (0xbd400900, 88, 0xd503201f, true),
        (0xbd400d00, 88, 0xd503201f, true),
        (0xbd400900, 96, 0xd503201f, false),
        (0xbd400900, 88, 0xaa0803f5, false),
    ] {
        let g = graph(&[
            0xf9400280, 0xf9405c08, 0xbd400900, 0xb940e009, 0x350000a9, 0x94000030, 0xf9400280,
            0xf9405c08, off, 0xf9405c0a, 0xf940014b, 0xf940010c, escape, 0x1e202801, 0xaa1303fe,
            0xd65f03c0,
        ]);
        let mut f = Facts::default();
        for (step, slot) in [(0, 88), (6, source)] {
            let id = g.steps[step].written(0).unwrap();
            f.classes.insert(id, 7);
            f.class_slots.insert(id, slot);
        }
        let uses = HashMap::from([
            (g.steps[2].read(8).unwrap(), 1),
            (g.steps[8].read(8).unwrap(), 1),
            (g.steps[10].read(10).unwrap(), 1),
            (g.steps[11].read(8).unwrap(), 1),
        ]);
        let a = Addresses::collect(&g, &f, uses, Some(184));
        let p = recognize(
            &g,
            &f,
            a,
            Some(224),
            |_| true,
            (
                |_| Some(7),
                |_: &Step, _| Some(reload::Source::Static(7, 4)),
            ),
            |_, _| false,
        );
        // The fast edge uses the original scalar. A second read could
        // observe a different value, even with an identical address.
        assert!(!p.heads.contains(&0), "{}", g.dump());
        assert!(!p.loads.contains(&2) && !p.loads.contains(&8));
        if same_slot {
            assert_eq!(p.retired_phis.len(), 2);
            assert!(!p.expanded_arms.contains(&0));
        }
    }
}

#[test]
fn class_loop_needs_one_fixed_source_and_every_use_accounted_for() {
    // The header, the cctor join and an optional reload form a cycle.
    // A normal field read is a use of the join, not a fourth phi edge.
    for (last, extra, known, ty, expected) in [
        (Some(88), 0xd503201f, true, 7, true),
        (Some(80), 0xd503201f, true, 7, false),
        (None, 0xd503201f, true, 7, false),
        (Some(88), 0xaa0003f6, true, 7, false), // escapes after the third phi
        (Some(88), 0xd503201f, false, 7, false), // unknown storage use
        (Some(88), 0xd503201f, true, 6, false),
    ] {
        let g = graph(&[
            0xf9400280, 0xb940e008, 0x35000068, 0x94000030, 0xf9400280, 0xf9405c08, 0xf9400109,
            0x34000055, 0xf94002a0, extra, 0x35fffef3, 0xaa1303fe, 0xd65f03c0,
        ]);
        let mut f = Facts::default();
        for (pos, address, kind) in [(0, Some(88), 7), (4, Some(88), 7), (8, last, ty)] {
            let id = g.steps[pos].written(0).unwrap();
            if let Some(address) = address {
                f.classes.insert(id, kind);
                f.class_slots.insert(id, address);
            }
        }
        let mut uses = HashMap::new();
        if known {
            uses.insert(g.steps[5].written(8).unwrap(), 1);
        }
        let a = Addresses::collect(&g, &f, uses, Some(184));
        let p = recognize(
            &g,
            &f,
            a,
            Some(224),
            |_| true,
            (|_| Some(7), |_: &Step, _| None),
            |_, _| false,
        );
        assert_eq!(p.heads.contains(&1), expected, "{}", g.dump());
        assert_eq!(p.retired_phis.len(), if expected { 3 } else { 0 });
        for pos in [0, 4, 8] {
            assert_eq!(
                p.consumed.contains(&g.steps[pos].written(0).unwrap()),
                expected
            );
        }
    }
}

#[test]
fn paired_frame_access_preserves_completion_test_order() {
    for (op, ok) in [
        (0xa90153f3, true),  // stp x19,x20,[sp,#16]
        (0xa94153f3, true),  // ldp x19,x20,[sp,#16]
        (0xa90152d3, false), // unknown pointer
        (0xa98153f3, false), // pre-index
        (0xa88153f3, false), // post-index
        (0xa93f53f3, false), // below SP
    ] {
        let g = graph(&[
            0xf9400280, 0xb940e008, op, 0x35000048, 0x94000030, 0xaa1303fe, 0xd65f03c0,
        ]);
        let p = plan(&g, &[(0, 0)], HashMap::new());
        assert_eq!(p.heads.contains(&0), ok, "{}", g.dump());
    }
}

#[test]
fn scheduled_flag_can_cross_several_closed_predecessors() {
    for (between, ok) in [
        (0xaa1503f6, true),  // copy in the middle of the unique predecessor chain
        (0xd5033bbf, false), // fence
        (0x94000040, false), // BL
        (0xf90002a1, false), // unknown store
    ] {
        let g = graph(&[
            0xf9400280, 0xb940e008, 0x340000d3, between, 0x34000094, 0x35000048, 0x94000030,
            0xaa1303fe, 0xd65f03c0,
        ]);
        let p = plan(&g, &[(0, 0)], HashMap::new());
        assert_eq!(p.heads.contains(&2), ok, "{}", g.dump());
        assert_eq!(p.consumed.contains(&g.steps[1].written(8).unwrap()), ok);
    }
}
#[test]
fn readonly_field_reload_can_carry_a_second_private_class_phi() {
    // X0 and X8 both merge. X0 is used solely by a proved static read.
    for (address, known, extra, readonly, ok) in [
        (88, true, 0xd503201f, true, true),
        (88, true, 0xd503201f, false, false),
        (96, true, 0xd503201f, true, false),
        (88, false, 0xd503201f, true, false),
        (88, true, 0xaa0003f6, true, false),
    ] {
        let g = graph(&[
            0xf9400280, 0xf9405c08, 0xf9401908, 0xb4000188, 0xb940e009, 0x350000c9, 0x94000030,
            0xf9400280, 0xf9405c08, 0xf9401908, 0xb40000a8, 0xaa0803f5, 0xf9405c09, 0xf9400129,
            extra, 0xaa1303fe, 0xd65f03c0,
        ]);
        let mut f = Facts::default();
        for (pos, slot) in [(0, 88), (7, address)] {
            let id = g.steps[pos].written(0).unwrap();
            f.classes.insert(id, 7);
            f.class_slots.insert(id, slot);
        }
        let mut used = HashMap::from([
            (g.steps[1].written(8).unwrap(), 1),
            (g.steps[8].written(8).unwrap(), 1),
        ]);
        if known {
            used.insert(g.steps[12].written(9).unwrap(), 1);
        }
        let a = Addresses::collect(&g, &f, used, Some(184));
        let p = recognize(
            &g,
            &f,
            a,
            Some(224),
            |_| true,
            (
                |_| Some(7),
                |_: &Step, _| {
                    Some(if readonly {
                        reload::Source::ReadOnly(7, 1)
                    } else {
                        reload::Source::Static(7, 1)
                    })
                },
            ),
            |_, _| false,
        );
        assert_eq!(p.heads.contains(&1), ok, "{}", g.dump());
        assert!(!p.consumed.contains(&g.steps[9].written(8).unwrap()));
    }
}

#[test]
fn selected_published_strings_can_separate_a_completion_load_and_test() {
    let check = |load, marked: bool| {
        let g = graph(&[
            0xf9400280, 0xb940e009, load, 0x35000049, 0x94000030, 0xaa1703e0, 0xaa1303fe,
            0xd65f03c0,
        ]);
        let mut f = Facts::default();
        let cls = g.steps[0].written(0).unwrap();
        f.classes.insert(cls, 7);
        let literal = g.steps[2].written(23).unwrap();
        if marked {
            f.selected_strings.insert(literal);
        }
        let p = recognize(
            &g,
            &f,
            Addresses::collect(&g, &f, HashMap::new(), Some(184)),
            Some(224),
            |_| true,
            (|_| Some(7), |_: &Step, _| None),
            |_, _| false,
        );
        assert!(!p.consumed.contains(&literal));
        p.heads.contains(&0)
    };
    assert!(check(0xf9400117, true));
    assert!(!check(0xf9400117, false));
    assert!(!check(0xf9400517, true));
    assert!(!check(0xb9400117, true));
}

#[test]
fn guarded_field_after_a_storage_merge_requires_a_proven_private_area() {
    for (area, extra, slot, count, ok) in [
        (0xf9405c08, 0xd503201f, 88, 1, true),
        (0xf9405808, 0xd503201f, 88, 1, false), // displacement differs
        (0xf9405c08, 0xaa0803f8, 88, 1, false), // area escapes
        (0xf9405c08, 0xd503201f, 96, 1, false), // class differs
        (0xf9405c08, 0xd503201f, 88, 0, false), // area has no proof
    ] {
        let g = graph(&[
            0xf9400280, 0xf9405c08, 0xb940e009, 0x35000089, // class and area
            0x94000030, 0xf9400280, area, // reload both after init
            extra, 0xf9401908, 0xb4000128, // field or null exit
            0xb940e009, 0x350000c9, 0x94000030, 0xf9400288, 0xf9405d08, 0xf9401908, 0xb4000048,
            0xaa0803f5, 0xaa1303fe, 0xd65f03c0,
        ]);
        let mut f = Facts::default();
        for (i, r, s) in [(0, 0, 88), (5, 0, slot), (13, 8, 88)] {
            let id = g.steps[i].written(r).unwrap();
            f.classes.insert(id, 7);
            f.class_slots.insert(id, s);
        }
        let join = g.steps[8].read(8).unwrap();
        let used = HashMap::from([(join, count), (g.steps[15].read(8).unwrap(), 1)]);
        let a = Addresses::collect(&g, &f, used, Some(184));
        let p = recognize(
            &g,
            &f,
            a,
            Some(224),
            |_| true,
            (
                |_| Some(7),
                |_: &Step, _| Some(reload::Source::Static(7, 4)),
            ),
            |_, _| false,
        );
        assert_eq!(p.heads.contains(&3), ok, "{}", g.dump());
        if ok {
            assert!(p.heads.contains(&0));
            assert!(p.retired_phis.contains(&join));
        }
        for i in [8, 15] {
            assert!(!p.consumed.contains(&g.steps[i].written(8).unwrap()));
        }
    }
}

#[test]
fn unlifted_static_area_keeps_the_reload_and_actual_memory_reads() {
    for (location, storage, extra, ok) in [
        (64, 0xf9405c08, 0xd503201f, true),
        (72, 0xf9405c08, 0xd503201f, false), // different metadata slots
        (64, 0xf9405808, 0xd503201f, false), // not the static area
        (64, 0xf9405c08, 0xaa0003f6, false), // another phi use
    ] {
        let g = graph(&[
            0xf9400280, 0xb940e008, 0x35000068, 0x94000030, 0xf9400280, storage, extra, 0x2d410500,
            0xaa1303fe, 0xd65f03c0,
        ]);
        let first = g.steps[0].written(0).unwrap();
        let second = g.steps[4].written(0).unwrap();
        let mut facts = Facts::default();
        facts.classes.extend([(first, 7), (second, 7)]);
        facts.class_slots.extend([(first, 64), (second, location)]);
        let p = recognize(
            &g,
            &facts,
            Addresses::collect(&g, &facts, HashMap::new(), Some(184)),
            Some(224),
            |_| true,
            (|_| Some(7), |_: &Step, _| None),
            |_, _| false,
        );
        assert_eq!(p.heads.contains(&0), ok, "{}", g.dump());
        assert_eq!(p.consumed.contains(&first), ok);
        assert!(!p.consumed.contains(&second));
        assert!(!p.consumed.contains(&g.steps[5].written(8).unwrap()));
        assert!(p.retired_phis.is_empty());
    }
}

#[test]
fn scheduled_static_pair_requires_a_proven_area_and_preserves_the_pair() {
    for (op, fixed, ok) in [
        (0x2d410500, true, true),   // ldp s0,s1,[x8,#8]
        (0x2d410500, false, false), // no fixed metadata slot
        (0x2d410520, true, false),  // unrelated x9
        (0x2d010500, true, false),  // stp
        (0x2cc10500, true, false),  // post-indexed ldp
    ] {
        let g = graph(&[
            0xf9400288, 0xf9405d08, 0xf94002a0, 0xb940e009, op, 0x35000049, 0x94000030, 0xaa1303fe,
            0xd65f03c0,
        ]);
        let source = g.steps[0].written(8).unwrap();
        let klass = g.steps[2].written(0).unwrap();
        let mut facts = Facts::default();
        facts.classes.extend([(source, 8), (klass, 7)]);
        if fixed {
            facts.class_slots.insert(source, 64);
        }
        let p = recognize(
            &g,
            &facts,
            Addresses::collect(&g, &facts, HashMap::new(), Some(184)),
            Some(224),
            |_| true,
            (
                |id| if id == klass { Some(7) } else { Some(8) },
                |_: &Step, _| None,
            ),
            |_, _| false,
        );
        assert_eq!(p.heads.contains(&0), ok, "{}", g.dump());
        assert_eq!(p.loads.contains(&3), ok);
        assert!(!p.loads.contains(&4));
        assert!(!p.consumed.contains(&source));
        assert!(!p.consumed.contains(&g.steps[1].written(8).unwrap()));
    }
}

#[test]
fn typed_call_uses_one_fixed_descriptor_without_hiding_other_reads() {
    for (slot, ty, other, extra, expected) in [
        (Some(100), 7, 100, 0xd503201f, true),
        (Some(100), 8, 100, 0xd503201f, false), // same slot, conflicting type
        (Some(100), 7, 200, 0xd503201f, false), // different slot at the join
        (None, 7, 100, 0xd503201f, false),      // relative pointer
        (Some(100), 7, 100, 0xaa0003f4, false), // observable MOV
    ] {
        let g = graph(&[
            0xf9400280, 0xb940e008, 0x35000068, 0x94000030, 0xf9400280, 0xf9405c08, 0xf9400109,
            extra, 0x94000030, 0xaa1303fe, 0xd65f03c0,
        ]);
        let mut f = Facts::default();
        for (i, at) in [(0, slot), (4, slot.map(|_| other))] {
            let id = g.steps[i].written(0).unwrap();
            f.classes.insert(id, 7);
            if let Some(va) = at {
                f.class_slots.insert(id, va);
            }
        }
        let uses = HashMap::from([(g.steps[5].written(8).unwrap(), 1)]);
        let mut origins = Addresses::collect(&g, &f, uses, Some(184));
        let class = g.steps[8].read(0).unwrap();
        origins.account_types([(class, ty)]);
        let p = recognize(
            &g,
            &f,
            origins,
            Some(224),
            |_| true,
            (|_| Some(7), |_: &Step, _| None),
            |_, _| false,
        );
        assert_eq!(
            p.heads.contains(&0),
            expected,
            "{slot:?} {ty} {other} {}",
            g.dump()
        );
        assert_eq!(p.retired_phis.contains(&class), expected);
    }
}

#[test]
fn class_completion_requires_the_normal_helper_return_and_identical_reload() {
    for (branch, init, after, reload_slot, expected) in [
        (0x35000068u32, true, 0xf9400280, Some(0x70), true),
        (0x34000068, true, 0xf9400280, Some(0x70), false), // reversed test
        (0x35000068, false, 0xf9400280, Some(0x70), false), // unrelated call
        (0x35000068, true, 0xf94002a0, Some(0x78), false), // class alias
        (0x35000068, true, 0xf9400280, None, false),       // object class
    ] {
        let g = graph(&[
            0xf9400280, 0xb940e008, branch, 0x94000030, after, 0xf9405c08, 0xf9400109, 0xaa1303fe,
            0xd65f03c0,
        ]);
        let (fast, slow) = (
            g.steps[0].written(0).unwrap(),
            g.steps[4].written(0).unwrap(),
        );
        let p = g.blocks[2].phis.iter().find(|p| p.reg == 0).unwrap();
        let mut f = Facts::default();
        f.class_slots.insert(fast, 0x70);
        if let Some(va) = reload_slot {
            f.class_slots.insert(slow, va);
        }
        f.classes.extend([(fast, 7), (slow, 7)]);
        let check = |f: &Facts, offset, ty| completed_at_join(&g, 2, p, f, ty, offset, |_| init);
        assert_eq!(check(&f, Some(224), 7), expected, "{}", g.dump());
        assert!(!check(&f, Some(228), 7));
        assert!(!check(&f, Some(224), 8));
        f.classes.remove(&slow);
        assert!(!check(&f, Some(224), 7));
    }
}

#[test]
fn distant_class_continuation_must_be_reached_by_the_private_arm() {
    let run = |post, end| {
        let g = graph(&[
            0xb40000c1, 0xf9400280, 0xb940e008, 0x35000088, 0x94000030, post, 0xd65f03c0, end,
            0xd65f03c0,
        ]);
        plan(&g, &[(1, 0)], HashMap::new()).heads.contains(&1)
    };
    assert!(run(0x14000002, 0xaa1303fe));
    assert!(!run(0x14000001, 0xaa1303fe));
    assert!(!run(0x14000002, 0xf9000260));
}

#[test]
fn distant_join_accepts_only_identical_register_inputs_on_the_guard_edges() {
    let g = graph(&[
        0xb40000e1, 0xf9400280, 0xaa0103f3, 0xb940e008, 0x350000a8, 0x94000030, 0x14000003,
        0xaa0203f3, 0x14000001, 0xf9000293, 0xaa1503fe, 0xd65f03c0,
    ]);
    assert!(
        plan(&g, &[(1, 0)], HashMap::new()).heads.contains(&1),
        "{}",
        g.dump()
    );
    let mut g = g;
    let phi = g
        .blocks
        .last_mut()
        .unwrap()
        .phis
        .iter_mut()
        .find(|p| p.reg == 19)
        .unwrap();
    let (_, v) = phi.args.iter_mut().find(|a| a.0 == Some(2)).unwrap();
    *v = 2;
    assert!(!plan(&g, &[(1, 0)], HashMap::new()).heads.contains(&1));
}

#[test]
fn constructor_keeps_its_call_while_projecting_a_private_scalar_round_trip() {
    for (saved, load, consumer, expected) in [
        (0x4ea21c48, 0x4ea81d02, 0x1e214040, true),
        (0x4ea21c48, 0x4ea91d22, 0x1e214040, false),
        (0x4ea21c48, 0x4ea81d02, 0x4ea21c40, false),
        (0x4ea21c48, 0xb9000002, 0x1e214040, false),
    ] {
        let ops = [
            0xf9400000u32,
            0xb940e008,
            0x35000088,
            saved,
            0x94000030,
            load,
            consumer,
            0xaa1303fe,
            0xd65f03c0,
        ];
        let code: Vec<_> = ops.into_iter().flat_map(u32::to_le_bytes).collect();
        let g = Graph::build(0, &code, |_| 1, 1 << 32).unwrap();
        let mut f = Facts::default();
        let class = g.steps[0].written(0).unwrap();
        f.classes.insert(class, 1);
        let mut addresses = Addresses::collect(&g, &f, HashMap::new(), None);
        let stack = crate::stack::Plan::new(&g, |_| Some(0));
        addresses.account_preserved(&g, &stack, |_| true);
        let a = recognize(
            &g,
            &f,
            addresses,
            Some(224),
            |_| true,
            (|_| Some(1), |_: &Step, _| None),
            |_, _| false,
        );
        assert_eq!(a.heads.contains(&0), expected, "{}", g.dump());
        assert_eq!(a.loads.contains(&1), expected);
        assert!(!a.loads.contains(&4));
    }
}

#[test]
fn constructor_rematerialization_requires_identical_bits_and_a_dead_spill() {
    for (immediate, next, expected) in [
        (0x1e249001, 0xbd0003e0, true),
        (0x1e249001, 0xbd4003e0, false),
        (0x1e2c1001, 0xbd0003e0, false),
    ] {
        let ops = [
            0xd10043ff,
            0x1e2c1002,
            0x1e249001,
            0xf9400000u32,
            0xb940e008,
            0x350000a8,
            0xbd0003e2,
            0x94000030,
            0xbd4003e2,
            immediate,
            0x1e222820,
            next,
            0xbd4003e0,
            0x1e214000,
            0x910043ff,
            0xaa1303fe,
            0xd65f03c0,
        ];
        let code: Vec<_> = ops.into_iter().flat_map(u32::to_le_bytes).collect();
        let g = Graph::build(0, &code, |_| 1, 1 << 32).unwrap();
        let stack = crate::stack::Plan::new(&g, |_| Some(0));
        let demand = crate::semantic::preservation::Demand::new(&g, &stack);
        assert_eq!(
            demand
                .transfers(&g, &stack, 0, &g.steps[g.blocks[1].ops.clone()])
                .is_some(),
            expected,
            "{}",
            g.dump()
        );
    }
}
