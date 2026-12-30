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
            Addresses::collect(&g, &f, HashMap::new(), None, |_, _| false),
            Some(off),
            |_| helper,
            |_| Some(1),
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
        Addresses::collect(g, &facts, uses, Some(184), |_, _| false),
        Some(224),
        |_| true,
        |_| Some(7),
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
