use super::*;

// A range guard to B3 (physically between B2 and B4), two private paths
// and one direct edge to B6. Two selector values share the same B2 label.
// The B4 arm has a null guard. B8 returns instead of entering the join.
fn table() -> (Graph, Vec<Code>, Vec<String>) {
    let (mut table, _, _) = separated_table();
    let mut sw = table.blocks[1].switch.take().unwrap();
    sw.cases = vec![(2, vec![0, 3]), (4, vec![1]), (6, vec![2]), (8, vec![4])];
    let (mut g, mut c, v) = graph(&[
        &[3, 1],
        &[2, 4, 6, 8],
        &[6],
        &[],
        &[9, 5],
        &[6],
        &[7],
        &[],
        &[10],
        &[],
        &[],
    ]);
    g.blocks[1].switch = Some(sw);
    c[1].switch = Some("select()".into());
    for i in [3, 7, 9, 10] {
        g.blocks[i].phis.clear();
        c[i].body.clear();
    }
    c[4].condition = Some("Read() is null".into());
    c[9].exit = Some(NULL_THROW.into());
    c[9].direct_throw = true;
    (g, c, v)
}

fn inspect<T>(
    g: &Graph,
    c: &[Code],
    v: &Labels,
    action: impl FnOnce(&mut Writer<'_>, Region) -> T,
) -> T {
    let map = EdgeValues::from([((5, 6), "first".into()), ((1, 6), "direct".into())]);
    let view = View {
        blocks: &g.blocks,
        index: &g.index,
        edge_values: &map,
    };
    let mut w = detached_writer(&view, c, v);
    w.style = Style::Brief;
    w.cases = CaseLayout::Search;
    for i in [3, 7, 9, 10] {
        w.inline[i] = true;
    }
    action(
        &mut w,
        Region {
            depth: 1,
            end: g.blocks.len(),
            then: None,
            enclosing: None,
        },
    )
}

#[test]
fn cases_share_a_join_without_sharing_assignments() {
    let (g, c, v) = table();
    inspect(&g, &c, &v, |w, r| {
        w.region(0, r);
        let text = w.out.split_whitespace().collect::<Vec<_>>().join(" ");
        assert!(
            text.contains("case 0: case 3: p2 = v1; B2; p6 = v2; break;"),
            "{text}"
        );
        assert!(text.contains("case 1: p4 = v1; B4; if (Read() is null) throw new System.NullReferenceException(); p5 = v4; B5; p6 = first; break;"),"{text}");
        assert!(text.contains("case 2: p6 = direct; break;"), "{text}");
        assert!(text.contains("case 4: p8 = v1; B8; return;"), "{text}");
        assert!(!text.contains("return; break;"), "{text}");
        for needle in ["select()", "Read()", "B2;", "B4;", "B5;", "B6;", "B8;"] {
            assert_eq!(text.matches(needle).count(), 1, "{needle} in {text}");
        }
        assert!(!text.contains("goto "), "{text}");
    });
}

#[test]
fn an_unproven_path_cannot_move_into_a_case() {
    for failure in 0..11 {
        let (mut g, mut c, v) = table();
        match failure {
            0 => g.blocks[4].preds.push(0),
            1 => g.blocks[5].preds.push(2),
            2 => g.blocks[5].edges = vec![4],
            3 => c[9].exit = Some("abort(); // does not return".into()),
            4 => c[4].metadata_guard = true,
            5 => c[4].external.push((123, "leave();".into())),
            6 => g.blocks[1].switch.as_mut().unwrap().residual = true,
            7 => g.blocks[4].edges.swap(0, 1),
            8 => g.blocks[5].edges = vec![8],
            9 => g.blocks[2].preds.push(5),
            _ => {}
        }
        inspect(&g, &c, &v, |w, r| {
            if failure == 10 {
                w.labels[5] = 1;
            }
            assert!(w.converging_cases(1, r).is_none(), "mutation {failure}");
        });
    }
}

#[test]
fn unrelated_dispatch_entry_stays_at_its_original_location() {
    let (mut g, c, v) = table();
    g.blocks[8].preds.push(0);
    inspect(&g, &c, &v, |w, r| {
        let (join, arms) = w.converging_cases(1, r).unwrap();
        assert_eq!(join, 6);
        assert_eq!(arms, HashMap::from([(2, 3), (4, 6)]));
    });
}
