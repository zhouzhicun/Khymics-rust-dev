use super::*;
use crate::graph::{Block, Phi};
use std::collections::HashMap;

#[test]
fn deep_edge_copies_keep_cycles_and_per_edge_values() {
    let (mut g, c, _) = graph(&[&[1], &[]]);
    let values = ["a", "b", "c", "d", "mem"].map(str::to_owned).to_vec();
    g.blocks[1].phis = [1, 2, 3, 3, 0]
        .into_iter()
        .enumerate()
        .map(|(i, arg)| Phi {
            reg: if i == 4 { crate::graph::MEM } else { i as u8 },
            id: i as u32,
            args: vec![(Some(0), arg)],
        })
        .collect();
    let overrides = EdgeValues::from([((0, 2), "a".to_owned())]);
    let view = View {
        edge_values: &overrides,
        blocks: &g.blocks,
        index: &g.index,
    };
    let mut w = detached_writer(&view, &c, &values);
    w.copies(10, 0, 1);
    let mut dst = w.out;
    line(&mut dst, 9, "break;");
    assert_eq!(
        dst,
        format!(
            "{}(a, b, c) = (b, c, a);\n{}break;\n",
            " ".repeat(40),
            " ".repeat(36)
        )
    );
}

fn graph(edges: &[&[usize]]) -> (Graph, Vec<Code>, Vec<String>) {
    let n = edges.len();
    let mut blocks: Vec<Block> = edges
        .iter()
        .enumerate()
        .map(|(i, targets)| Block {
            switch: None,
            start: i as u64,
            ops: 0..0,
            edges: targets.iter().map(|&t| t as u64).collect(),
            preds: vec![],
            phis: vec![],
        })
        .collect();
    let mut codes = Vec::new();
    for (i, targets) in edges.iter().enumerate() {
        let mut code = Code {
            body: vec![format!("B{i};")],
            condition: (targets.len() == 2).then(|| format!("C{i}")),
            exit: targets.is_empty().then(|| "return;".to_owned()),
            ..Code::default()
        };
        for &t in *targets {
            if let Some(block) = blocks.get_mut(t) {
                if !block.preds.contains(&i) {
                    block.preds.push(i);
                }
            } else {
                code.external.push((t as u64, format!("return E{t};")));
            }
        }
        codes.push(code);
    }
    // Expose every traversed edge through a copy, even single-predecessor ones.
    let mut values: Vec<_> = (0..n).map(|i| format!("p{i}")).collect();
    values.extend((0..n).map(|i| format!("v{i}")));
    for (i, b) in blocks.iter_mut().enumerate() {
        b.phis.push(Phi {
            reg: 0,
            id: i as u32,
            args: b.preds.iter().map(|&p| (Some(p), (n + p) as u32)).collect(),
        });
    }
    let g = Graph {
        blocks,
        steps: vec![],
        index: (0..n).map(|i| (i as u64, i)).collect(),
        uses: vec![],
        words: 0,
    };
    (g, codes, values)
}

// Independently interpret the emitted syntax from each observable block marker.
// Compare the next marker, conditions and copies for BOTH possible test results.
// This checks every transition, so back edges need no arbitrary trip limit.
fn check(edges: &[&[usize]]) -> String {
    check_copies(edges, false);
    check_copies(edges, true)
}
fn check_copies(edges: &[&[usize]], copies: bool) -> String {
    let (mut g, codes, values) = graph(edges);
    if !copies {
        for block in &mut g.blocks {
            block.phis.clear();
        }
    }
    let source = structure(&g, &codes, &values);
    // Compare eager and planned layouts on every generated graph,
    // with and without edge copies, regardless of the size threshold.
    let view = View {
        blocks: &g.blocks,
        index: &g.index,
        edge_values: &EdgeValues::new(),
    };
    assert_eq!(
        source,
        render_layout(&view, &codes, &values, false, g.blocks.len() < DEFER_BLOCKS).finish()
    );
    let mut rows = Vec::new();
    for row in source.lines().map(str::trim) {
        // Split only the explicit brace arrangements used by compact
        // arms. Keep the scope and edge checks below unchanged.
        if row == "} else {" {
            rows.extend(["}", "else", "{"]);
            continue;
        }
        if let Some(head) = row.strip_suffix(" {")
            && (matches!(head, "else" | "while (true)")
                || head.starts_with("if (") && head.ends_with(')'))
        {
            rows.extend([head, "{"]);
            continue;
        }
        // Split the fixture's single SSA assignment exactly as we split
        // bare transfers. All edge identifiers are still checked below.
        if row.starts_with("if (")
            && let Some((cond, transfer)) = row.rsplit_once(") ")
        {
            let copy = transfer
                .strip_prefix('p')
                .and_then(|s| s.strip_suffix(';'))
                .and_then(|s| s.split_once(" = v"))
                .is_some_and(|(p, v)| p.parse::<usize>().is_ok() && v.parse::<usize>().is_ok());
            assert!(
                copy || transfer.starts_with("goto ") || matches!(transfer, "continue;" | "break;")
            );
            rows.push(&row[..cond.len() + 1]);
            rows.push(transfer);
        } else {
            rows.push(row);
        }
    }
    let mut labels = HashMap::new();
    let mut starts = vec![None; edges.len()];
    let mut stack = vec![];
    let mut scope = vec![];
    let mut close = vec![0; rows.len()];
    let mut back = vec![None; rows.len()];
    let mut enclosing = vec![None; rows.len()];
    for (i, &row) in rows.iter().enumerate() {
        scope.push(stack.clone());
        enclosing[i] = stack
            .iter()
            .copied()
            .rev()
            .find(|&j: &usize| rows[j - 1] == "while (true)");
        match row {
            "{" => stack.push(i),
            "}" => {
                let start = stack.pop().unwrap();
                close[start] = i;
                if rows[start - 1] == "while (true)" {
                    back[i] = Some(start);
                }
            }
            _ if row.starts_with('B') => {
                let block: usize = row[1..row.len() - 1].parse().unwrap();
                assert!(starts[block].replace(i).is_none(), "cloned block\n{source}");
            }
            _ if row.ends_with(':') => assert!(labels.insert(&row[..row.len() - 1], i).is_none()),
            _ => {}
        }
    }
    assert!(stack.is_empty());
    assert!(
        rows[..starts[0].unwrap()]
            .iter()
            .all(|s| matches!(*s, "while (true)" | "{") || s.ends_with(':'))
    );
    for (i, targets) in edges.iter().enumerate() {
        for test in [true, false] {
            let mut pc = starts[i].unwrap() + 1;
            let mut trace = vec![];
            for _ in 0..=rows.len() {
                let row = rows[pc];
                match row {
                    "{" | "while (true)" => pc += 1,
                    "}" => pc = back[pc].unwrap_or(pc + 1),
                    "else" => pc = close[pc + 1] + 1,
                    "break;" => pc = close[enclosing[pc].unwrap()] + 1,
                    "continue;" => pc = enclosing[pc].unwrap(),
                    _ if row.starts_with("goto ") => {
                        let jump = labels[&row[5..row.len() - 1]];
                        assert!(
                            scope[pc].starts_with(&scope[jump]),
                            "jump into scope\n{source}"
                        );
                        pc = jump;
                    }
                    _ if row.ends_with(':') => pc += 1,
                    _ if row.starts_with("if (") => {
                        let cond = &row[4..row.len() - 1];
                        let inv = cond.strip_prefix("!(").and_then(|s| s.strip_suffix(')'));
                        trace.push(inv.unwrap_or(cond).to_string());
                        pc = if test != inv.is_some() {
                            pc + 1
                        } else {
                            let after = if rows[pc + 1] == "{" {
                                close[pc + 1] + 1
                            } else {
                                pc + 2
                            };
                            if rows.get(after) == Some(&"else") {
                                after + 1
                            } else {
                                after
                            }
                        };
                    }
                    _ => {
                        trace.push(row.to_string());
                        if row.starts_with('B') || row.starts_with("return") {
                            break;
                        }
                        pc += 1;
                    }
                }
            }
            let mut expected = vec![];
            if targets.len() == 2 {
                expected.push(format!("C{i}"));
            }
            if targets.is_empty() {
                expected.push("return;".to_owned());
            } else {
                let dst = targets[usize::from(targets.len() == 2 && !test)];
                if dst < edges.len() {
                    if copies {
                        expected.push(format!("p{dst} = v{i};"));
                    }
                    expected.push(format!("B{dst};"));
                } else {
                    expected.push(format!("return E{dst};"));
                }
            }
            assert_eq!(trace, expected, "B{i} test={test} {edges:?}\n{source}");
        }
    }
    source
}

#[test]
fn private_diamond_and_guard_paths() {
    let src = check(&[&[3, 1], &[2], &[5], &[4], &[5], &[]]);
    assert!(src.contains("else") && !src.contains("goto"));
    let guard = check(&[&[2, 1], &[], &[5, 3], &[]]);
    assert!(!guard.contains("goto"));
}

#[test]
fn nested_loops_have_local_break_continue_and_outer_exits() {
    let src = check(&[&[6, 1], &[4, 2], &[1, 3], &[1], &[0, 5], &[0], &[]]);
    assert_eq!(src.matches("while (true)").count(), 2);
    assert!(src.contains("break;") && src.contains("continue;") && !src.contains("goto"));
    check(&[&[5, 1], &[4, 2], &[0, 3], &[1], &[0], &[]]);
    let irreducible = check(&[&[2, 1], &[2], &[1, 3], &[]]);
    assert!(irreducible.contains("goto"));
}

#[test]
fn loop_edges_keep_parallel_swaps_and_distinct_exit_copies() {
    let (mut g, codes, mut values) = graph(&[&[0, 1], &[]]);
    values.extend(["x".to_owned(), "y".to_owned()]);
    g.blocks[0].phis = vec![
        Phi {
            reg: 1,
            id: 4,
            args: vec![(Some(0), 5)],
        },
        Phi {
            reg: 2,
            id: 5,
            args: vec![(Some(0), 4)],
        },
    ];
    let src = structure(&g, &codes, &values);
    assert_eq!(src.matches("(x, y) = (y, x);").count(), 1);
    assert!(src.find("p1 = v0;").unwrap() < src.find("break;").unwrap());
    assert!(src.find("break;").unwrap() < src.find("(x, y)").unwrap());
}

#[test]
fn generated_graphs_preserve_all_successor_transitions() {
    let mut seed = 17u64;
    let mut next = |n| {
        seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
        (seed >> 32) as usize % n
    };
    for n in 1..=18 {
        for _ in 0..64 {
            let edges: Vec<Vec<usize>> = (0..n)
                .map(|i| match next(7) {
                    0 => vec![],
                    1 => vec![next(n + 1)],
                    2 => vec![next(n + 1), next(n + 1)],
                    _ => vec![next(n + 1), i + 1],
                })
                .collect();
            check(&edges.iter().map(Vec::as_slice).collect::<Vec<_>>());
        }
    }
}

#[test]
fn shared_returns_repeat_only_plain_values_after_edge_copies() {
    let (g, mut codes, values) = graph(&[&[3, 1], &[3, 2], &[], &[]]);
    codes[3].body.clear();
    codes[3].exit = Some("return p3;".into());
    let src = structure(&g, &codes, &values);
    assert_eq!(src.matches("return p3;").count(), 2);
    assert!(src.contains("p3 = v0;\n        return p3;"));
    assert!(src.contains("p3 = v1;\n        return p3;"));
    codes[3].exit = Some("return Native.After(p3);".into());
    let src = structure(&g, &codes, &values);
    assert_eq!(src.matches("Native.After(p3)").count(), 1);
}

#[test]
fn projection_preserves_an_interleaved_business_branch_and_its_phi() {
    // Entry chooses the lookup head or block 4. In physical order block 4
    // happens to sit between the slow and fast sides of the lookup.
    let (g, mut codes, values) = graph(&[&[1, 4], &[2, 3], &[5], &[5], &[6], &[6], &[]]);
    codes[1].condition = None;
    let plan = crate::infer::lookup::LookupPlan {
        skip: vec![false, false, true, true, false, false, false],
        redirect: HashMap::from([(1, 5)]),
        ..Default::default()
    };
    let src = projected(&g, codes, &values, &plan, &EdgeValues::new());
    for text in ["B0;", "B1;", "B4;", "B5;", "B6;", "p6 = v4;", "p6 = v5;"] {
        assert_eq!(src.matches(text).count(), 1, "{src}");
    }
    for text in ["B2;", "B3;", "p5 =", "C1"] {
        assert!(!src.contains(text), "{src}");
    }
    assert_eq!(g.blocks[1].edges, [2, 3]);
    assert_eq!(g.blocks[6].preds, [4, 5]);
    assert_eq!(g.blocks[6].phis[0].args, [(Some(4), 11), (Some(5), 12)]);
}

#[test]
fn metadata_guard_keeps_its_shared_plain_return_including_inside_an_arm() {
    // The old register-only guard edges converge on a return. Plain
    // returns are normally emitted on each incoming edge, not at a label.
    for (edges, head) in [
        (vec![&[2, 1][..], &[2], &[]], 0),
        (vec![&[4, 1][..], &[3, 2], &[3], &[], &[]], 1),
    ] {
        let (mut g, mut codes, values) = graph(&edges);
        for b in &mut g.blocks {
            b.phis.clear();
        }
        codes[head].metadata_guard = true;
        codes[head + 1] = Code::default();
        codes[head + 2].body.clear();
        codes[head + 2].exit = Some("return result;".into());
        let text = structure(&g, &codes, &values);
        assert_eq!(text.matches("return result;").count(), 1, "{text}");
        assert!(!text.contains(&format!("B{};", head + 1)), "{text}");
        if head == 1 {
            assert_eq!(text.matches("B4;").count(), 1, "{text}");
        }
    }
}

#[test]
fn edge_overrides_survive_renumbering_and_parallel_copies() {
    let (mut g, mut codes, mut values) = graph(&[&[1, 4], &[2, 3], &[5], &[5], &[6], &[6], &[]]);
    codes[1].condition = None;
    g.blocks[6].phis.push(Phi {
        reg: 1,
        id: 14,
        args: vec![(Some(4), 11), (Some(5), 12)],
    });
    values.push("other".into());
    let plan = crate::infer::lookup::LookupPlan {
        skip: vec![false, false, true, true, false, false, false],
        redirect: HashMap::from([(1, 5)]),
        ..Default::default()
    };
    let edges = EdgeValues::from([((4, 6), "false".into())]);
    let src = projected(&g, codes, &values, &plan, &edges);
    assert!(src.contains("(p6, other) = (false, v4);"), "{src}");
    assert!(src.contains("(p6, other) = (v5, v5);"), "{src}");
}

// A switch reached on the fallthrough of a branch. Its second and third
// arms are physically separated from the first by the taken branch's body.
fn separated_table() -> (Graph, Vec<Code>, Vec<String>) {
    let (mut g, mut code, values) =
        graph(&[&[3, 1], &[2, 4, 5], &[6], &[7], &[6], &[6], &[7], &[]]);
    let bytes = [
        0x2a0003e1u32,
        0x71000c3f,
        0x54000108, // cmp w1,#3; b.hi default
        0x10000808,
        0x10000089,
        0x3861690a,
        0x8b0a0929,
        0xd61f0120,
        0x52800020,
        0x14000004,
        0x52800040,
        0x14000002,
        0xd65f03c0,
    ]
    .into_iter()
    .flat_map(u32::to_le_bytes)
    .collect::<Vec<_>>();
    let mut machine = Graph::build_with_tables(
        0x4000,
        &bytes,
        |_| 0,
        1,
        |_| false,
        |_| None,
        |base, len| ((base, len) == (0x410c, 4)).then_some(&[0, 2, 4, 0]),
    )
    .unwrap();
    // Give each decoded destination a marker and edge-visible parallel copies.
    let mut sw = machine.blocks[1].switch.take().unwrap();
    for (pc, _) in &mut sw.cases {
        *pc = match *pc {
            0x4020 => 2,
            0x4028 => 4,
            0x4030 => 5,
            _ => unreachable!(),
        };
    }
    g.blocks[1].switch = Some(sw);
    code[1].switch = Some("selector".into());
    (g, code, values)
}

#[test]
fn separated_cases_keep_switch_and_join_copies_on_their_edges() {
    let (g, code, values) = separated_table();
    let out = structure(&g, &code, &values);
    let arms = out
        .split_once("case 0:")
        .unwrap()
        .1
        .split_once("default:")
        .unwrap()
        .0;
    let rows = arms.lines().map(str::trim).collect::<Vec<_>>().join(" ");
    assert_eq!(
        rows.trim(),
        "case 3: p2 = v1; B2; p6 = v2; break; case 1: p4 = v1; B4; p6 = v4; break; case 2: p5 = v1; B5; p6 = v5; break;"
    );
    for n in 0..8 {
        assert_eq!(out.matches(&format!("B{n};")).count(), 1, "{out}");
    }
    assert!(
        out.contains("goto L_6;") && out.contains("L_6:") && out.contains("p7 = v3;"),
        "{out}"
    );
}

#[test]
fn separated_cases_reject_secondary_entries_and_distinct_exits() {
    for cause in 0..6 {
        let (mut g, mut code, values) = separated_table();
        match cause {
            0 => g.blocks[4].preds.push(3),
            1 => g.blocks[5].edges = vec![7],
            2 => g.blocks[1].switch.as_mut().unwrap().residual = true,
            3 => code[4].condition = Some("C4".into()),
            4 => g.blocks[4].edges = vec![1],
            _ => code[4].exit = Some("return;".into()),
        }
        code[1].switch_default = Some("throw new Exception();".into());
        let out = structure(&g, &code, &values);
        let arms = out
            .split_once("case 0:")
            .unwrap()
            .1
            .split_once("default:")
            .unwrap()
            .0;
        assert!(
            !arms.contains("B4;") && arms.contains("goto L_4;"),
            "{cause}: {out}"
        );
    }
}

// A successful check falls through to the next marker. Every failed check
// transfers to the same terminal, with only memory versions joining there.
fn shared_null_exit(checks: usize) -> (Graph, Vec<Code>, Vec<String>) {
    let exit = checks + 1;
    let mut edges: Vec<_> = (0..checks).map(|i| vec![i + 1, exit]).collect();
    edges.extend([vec![], vec![]]);
    let (mut g, mut code, values) = graph(&edges.iter().map(Vec::as_slice).collect::<Vec<_>>());
    for b in &mut g.blocks[..exit] {
        b.phis.clear();
    }
    g.blocks[exit].phis[0].reg = crate::graph::MEM;
    code[exit].body.clear();
    code[exit].exit = Some(NULL_THROW.into());
    (g, code, values)
}

#[test]
fn shared_null_exit_preserves_polarity_and_only_shortens_the_source() {
    let (g, mut code, values) = shared_null_exit(2);
    let source = structure(&g, &code, &values);
    assert_eq!(
        source,
        format!(
            "    B0;\n    if (!(C0)) {NULL_THROW}\n    B1;\n    if (!(C1)) {NULL_THROW}\n    B2;\n    return;\n"
        )
    );
    // Obtain the label-based rendering using an exit that cannot be folded,
    // then restore the original exit text for a like-for-like length check.
    let other = "throw new System.InvalidOperationException();";
    code[3].exit = Some(other.into());
    let labeled = structure(&g, &code, &values);
    assert_eq!(labeled.matches(other).count(), 1, "{labeled}");
    assert_eq!(labeled.matches("goto L_3;").count(), 2, "{labeled}");
    assert!(source.len() <= labeled.replace(other, NULL_THROW).len());
    assert!(!source.contains("goto L_"));

    // Three compact transfers cost less than three copies of the throw.
    let (g, code, values) = shared_null_exit(3);
    let source = structure(&g, &code, &values);
    assert_eq!(source.matches(NULL_THROW).count(), 1, "{source}");
    assert_eq!(source.matches("goto L_4;").count(), 3, "{source}");
}

#[test]
fn shared_null_exit_keeps_edge_copies_and_side_effects() {
    let (mut g, mut code, values) = shared_null_exit(2);
    g.blocks[3].phis[0].reg = 0;
    let source = structure(&g, &code, &values);
    for i in 0..2 {
        let copy = format!("p3 = v{i};\n        goto L_3;");
        assert_eq!(source.matches(&copy).count(), 1, "{source}");
    }
    assert_eq!(source.matches(NULL_THROW).count(), 1, "{source}");

    g.blocks[3].phis[0].reg = crate::graph::MEM;
    code[3].body.push("RecordFailure();".into());
    let source = structure(&g, &code, &values);
    assert_eq!(source.matches("goto L_3;").count(), 2, "{source}");
    assert_eq!(source.matches("RecordFailure();").count(), 1, "{source}");
    assert!(
        source.ends_with(&format!("L_3:\n    RecordFailure();\n    {NULL_THROW}\n")),
        "{source}"
    );
}

// A table with different continuations and a private case at B4.
// Moving B4 must keep the copy from B4 to B6, not a direct B1 -> B6.
fn table_with_forward_stub() -> (Graph, Vec<Code>, Vec<String>) {
    let (mut g, mut code, values) = graph(&[&[1], &[2, 4, 5], &[3], &[7], &[6], &[7], &[7], &[]]);
    g.blocks[1].switch = separated_table().0.blocks[1].switch.take();
    code[1].switch = Some("selector".into());
    g.blocks[4].phis.clear();
    (g, code, values)
}

#[test]
fn private_table_stub_keeps_its_own_outgoing_copy_and_explicit_jump() {
    let (g, code, values) = table_with_forward_stub();
    let out = structure(&g, &code, &values);
    let words = out.split_whitespace().collect::<Vec<_>>().join(" ");
    assert!(
        words.contains("case 1: B4; p6 = v4; goto L_6; case 2:"),
        "{out}"
    );
    assert!(
        words.contains("L_6: B6;") && !words.contains("L_4"),
        "{out}"
    );
    for i in 0..8 {
        assert_eq!(out.matches(&format!("B{i};")).count(), 1, "{out}");
    }
}

#[test]
fn private_table_stub_stops_before_unsafe_or_costly_paths() {
    for cause in 0..8 {
        let (mut g, mut code, values) = table_with_forward_stub();
        match cause {
            0 => g.blocks[4].preds.push(3),
            1 => g.blocks[4].edges = vec![5],
            2 => g.blocks[4].edges = vec![1],
            3 => code[4].body.extend(["A;".into(), "B;".into()]),
            4 => code[4].condition = Some("flag".into()),
            5 => g.blocks[1].switch.as_mut().unwrap().residual = true,
            6 => g.blocks[4].phis = g.blocks[5].phis.clone(),
            _ => {
                g.blocks[6].edges.clear();
                code[6].exit = Some("Native.Stop();".into());
            }
        }
        code[1].switch_default = Some("throw new Exception();".into());
        let out = structure(&g, &code, &values);
        let arm = out
            .split_once("case 1:")
            .unwrap()
            .1
            .split_once("case 2:")
            .unwrap()
            .0;
        assert!(
            arm.contains("goto L_4;") && !arm.contains("B4;"),
            "{cause}: {out}"
        );
    }
}

#[test]
fn straight_sequences_join_by_destination_and_keep_the_cycle_back_edge() {
    // The two cold blocks are physically in the opposite order.
    for copies in [true, false] {
        let text = check_copies(&[&[2], &[3], &[1], &[]], copies);
        assert!(!text.contains("goto "), "{text}");
        assert!(text.find("B2;").unwrap() < text.find("B1;").unwrap());
        let cycle = check_copies(&[&[2], &[3], &[1], &[2]], copies);
        assert_eq!(cycle.matches("goto ").count(), 1, "{cycle}");
        assert!(cycle.contains("L_2:") && cycle.contains("goto L_2;"));
    }
}

#[test]
fn delayed_guard_keeps_false_and_true_copies_separate() {
    let edges: &[&[usize]] = &[&[3, 1], &[2], &[], &[1]];
    let text = check_copies(edges, false);
    assert!(text.contains("if (C0)") && !text.contains("goto"), "{text}");
    // Even if the cost model retains labels, trace both predecessors
    // independently. The false copy must not overwrite the true value.
    check_copies(edges, true);
    check(&[&[3, 1], &[4, 2], &[3], &[1], &[]]);
    check(&[&[2, 2], &[], &[1]]);
}

#[test]
fn reordered_sequences_do_not_assume_a_native_call_is_a_csharp_terminator() {
    let (mut g, mut code, values) = graph(&[&[3, 1], &[2], &[], &[1]]);
    for b in &mut g.blocks {
        b.phis.clear();
    }
    code[2].exit = Some("Native.Stop(); // does not return".into());
    let text = structure(&g, &code, &values);
    assert!(
        text.contains("Native.Stop(); // does not return\nL_3:\n    B3;"),
        "{text}"
    );
}

#[test]
fn removed_jump_keeps_its_label_and_the_open_tail_stays_last() {
    let (mut g, mut codes, values) = graph(&[&[2], &[3], &[1], &[2], &[]]);
    for block in &mut g.blocks {
        block.phis.clear();
    }
    // Block 2 consists solely of a removable jump. Block 3 still needs
    // its label. Text containing label-like content is never a mark.
    codes[0].body = vec!["Log(\"Δ goto L_2;\");".into()];
    codes[2].body.clear();
    codes[4].exit = None;
    assert_eq!(
        structure(&g, &codes, &values),
        "    Log(\"Δ goto L_2;\");\nL_2:\n    B1;\n    B3;\n    goto L_2;\n    B4;\n"
    );
}

#[test]
fn single_terminal_and_self_loop_render_differently() {
    let (g, codes, values) = graph(&[&[]]);
    assert_eq!(structure(&g, &codes, &values), "    B0;\n    return;\n");
    let (g, codes, values) = graph(&[&[0]]);
    assert!(structure(&g, &codes, &values).contains("while (true)"));
}

#[test]
fn cleanup_retains_preheader_latch_and_exit_copies() {
    use crate::infer::lookup::LookupPlan;
    let (g, mut codes, values) = graph(&[&[1], &[3, 2], &[1], &[]]);
    codes[3].body.insert(0, "it.Dispose();".into());
    let region = cleanup::Cleanup::find(&g, 0, 3).unwrap();
    let overrides = EdgeValues::from([((1, 3), "leaving".to_owned())]);
    let fold = |c: &[Code]| {
        region.fold(
            &g,
            c,
            &values,
            &overrides,
            &LookupPlan::default(),
            "it.Dispose();",
        )
    };
    let text = fold(&codes).unwrap();
    let (left, right) = text.split_once("finally").unwrap();
    for s in [
        "p1 = v0;",
        "p1 = v2;",
        "p3 = leaving;",
        "break;",
        "while (true)",
    ] {
        assert!(left.contains(s), "{s} in {text}");
    }
    assert_eq!(text.matches("it.Dispose();").count(), 1);
    assert!(left.find("B0;") < left.find("try"));
    assert!(right.find("it.Dispose();") < right.find("B3;"));
    assert!(!right.contains("leaving"));
    codes[3].body.insert(0, "Observable();".into());
    assert!(fold(&codes).is_none());
}

#[test]
fn cleanup_rejects_secondary_entries_bypasses_and_returning_arms() {
    for edges in [
        [&[1][..], &[3, 2], &[1], &[][..], &[2]],
        [&[1][..], &[3, 2], &[1], &[][..], &[3]],
        [&[1][..], &[3, 2], &[0], &[][..], &[]],
        [&[1][..], &[3, 2], &[7], &[][..], &[]],
    ] {
        let (g, _, _) = graph(&edges);
        assert!(cleanup::Cleanup::find(&g, 0, 3).is_none());
    }
    let (g, mut codes, values) = graph(&[&[1], &[3, 2], &[], &[]]);
    codes[3].body.insert(0, "it.Dispose();".into());
    let region = cleanup::Cleanup::find(&g, 0, 3).unwrap();
    assert!(
        region
            .fold(
                &g,
                &codes,
                &values,
                &EdgeValues::new(),
                &Default::default(),
                "it.Dispose();"
            )
            .is_none()
    );
}

#[test]
fn cleanup_extends_a_loop_over_an_outlined_predecessor() {
    let (g, mut codes, values) = graph(&[&[1], &[5, 2], &[4, 3], &[1], &[3], &[]]);
    codes[5].body.insert(0, "it.Dispose();".into());
    let region = cleanup::Cleanup::find(&g, 0, 5).unwrap();
    let text = region
        .fold(
            &g,
            &codes,
            &values,
            &EdgeValues::new(),
            &Default::default(),
            "it.Dispose();",
        )
        .unwrap();
    assert!(text.contains("while (true)"), "{text}");
    assert!(
        text.contains("break;") && !text.contains("goto L_1;"),
        "{text}"
    );
    assert!(text.contains("p3 = v4;"), "{text}");
}

#[test]
fn a_loop_break_can_skip_a_cold_throw_but_not_an_executable_exit() {
    let (g, mut codes, values) = graph(&[&[4, 1], &[3, 2], &[0], &[], &[5], &[]]);
    codes[3].exit = Some("throw new E();".into());
    let s = structure(&g, &codes, &values);
    assert!(s.contains("break;") && !s.contains("goto L_4;"), "{s}");
    assert!(s.contains("p4 = v0;") && s.contains("p3 = v1;"), "{s}");
    let (g, codes, values) = graph(&[&[4, 1], &[3, 2], &[0], &[4], &[]]);
    let s = structure(&g, &codes, &values);
    assert!(s.contains("goto L_4;"), "{s}");
}

#[test]
fn short_transfers_allow_only_the_cheaper_shared_exit_to_expand() {
    // Ten guards and two guards end in different throws. Inlining both
    // would cost more than the original layout. The cold tail of the
    // first group remains a label, the smaller group runs at its uses.
    let mut edges = (0..12)
        .map(|i| vec![i + 1, if i < 10 { 13 } else { 14 }])
        .collect::<Vec<_>>();
    edges.extend([vec![], vec![], vec![]]);
    let (mut g, mut codes, values) = graph(&edges.iter().map(Vec::as_slice).collect::<Vec<_>>());
    for b in &mut g.blocks {
        b.phis.clear();
    }
    for (j, exception) in [(13, NULL_THROW), (14, RANGE_THROW)] {
        codes[j].exit = Some(exception.into());
        codes[j].body.clear();
    }
    let text = structure(&g, &codes, &values);
    assert_eq!(text.matches("goto L_D;").count(), 10, "{text}");
    assert_eq!(text.matches(NULL_THROW).count(), 1);
    assert_eq!(text.matches(RANGE_THROW).count(), 2);
    for i in 0..12 {
        let target = if i < 10 { "goto L_D;" } else { RANGE_THROW };
        assert!(
            text.contains(&format!("B{i};\n    if (!(C{i})) {target}")),
            "{text}"
        );
    }
    assert!(!text.contains("L_E"));
}

#[test]
fn deferred_statement_sizes_match_multiline_text_and_reordered_labels() {
    let (mut g, mut c, v) = graph(&[&[2], &[3], &[1], &[2], &[]]);
    for b in &mut g.blocks {
        b.phis.clear();
    }
    c[0].body = vec![
        "  Call(\"Δ goto L_2;\");\n               Next();\r\n".into(),
        String::new(),
    ];
    c[2].body.clear();
    c[4].exit = None;
    let size = measure_body(&c[0]);
    assert_eq!(size.leading, 2);
    assert_eq!(size.continued, 15);
    assert_eq!(size.lines, 4);
    assert_eq!(size.bytes, c[0].body[0].len() + 2);
    let view = View {
        blocks: &g.blocks,
        index: &g.index,
        edge_values: &EdgeValues::new(),
    };
    let eager = render_layout(&view, &c, &v, false, false).finish();
    let delayed = render_layout(&view, &c, &v, false, true).finish();
    assert_eq!(delayed, eager);
    assert!(delayed.contains("L_2:\n    B1;"));
    assert!(delayed.ends_with("goto L_2;\n    B4;\n"));
}

#[test]
fn deferred_large_closed_cycle_keeps_entry_and_terminal_positions() {
    let mut edges = (0..97).map(|i| vec![(i + 7) % 97]).collect::<Vec<_>>();
    edges[42].clear();
    let (g, c, v) = graph(&edges.iter().map(Vec::as_slice).collect::<Vec<_>>());
    let view = View {
        blocks: &g.blocks,
        index: &g.index,
        edge_values: &EdgeValues::new(),
    };
    assert_eq!(
        structure(&g, &c, &v),
        render_layout(&view, &c, &v, false, false).finish()
    );
}

#[test]
fn shared_return_conversion_reads_one_local_after_each_copy() {
    let (g, mut codes, values) = graph(&[&[3, 1], &[3, 2], &[], &[]]);
    codes[3].body.clear();
    codes[3].exit = Some("return unchecked((char)(p3));".into());
    let src = structure(&g, &codes, &values);
    for v in ["v0", "v1"] {
        assert!(src.contains(&format!("p3 = {v};\n        return unchecked((char)(p3));")));
    }
    for value in [
        "p3++",
        "Read()",
        "p3.Value",
        "p3 + 1",
        "Native.After(p3)",
        "",
    ] {
        assert!(!plain_return(&format!(
            "return unchecked((char)({value}));"
        )));
    }
    assert!(!plain_return("return unchecked((UserDefined)(p3));"));
}

#[test]
fn retrying_shared_guards_keeps_moved_side_effects_once() {
    // A cold block flows back to the guard's continuation. Its assignment
    // must survive in every layout, even if another candidate moved it.
    for range in 4..=14 {
        let n = 3 + range;
        let mut edges = vec![vec![n + 2, 1]];
        edges.extend((1..=n).map(|i| vec![i + 1, if i <= 3 { n + 3 } else { n + 4 }]));
        edges.extend([vec![], vec![1], vec![], vec![]]);
        let (mut g, mut codes, values) =
            graph(&edges.iter().map(Vec::as_slice).collect::<Vec<_>>());
        for b in &mut g.blocks {
            b.phis.clear();
        }
        for (j, exception) in [(n + 3, NULL_THROW), (n + 4, RANGE_THROW)] {
            codes[j].exit = Some(exception.into());
            codes[j].body.clear();
        }
        let text = structure(&g, &codes, &values);
        for i in 0..=n + 2 {
            assert_eq!(text.matches(&format!("B{i};")).count(), 1, "{text}");
        }
        for i in 0..=n {
            assert_eq!(text.matches(&format!("C{i})")).count(), 1, "{text}");
        }
    }
}

#[test]
fn split_guards_with_zero_net_writer_growth_still_emit_the_live_label() {
    // 13 * 8 bytes of indentation pay for three 33-byte expansions.
    // The five remaining bytes exactly match "L_E:\n". A raw length
    // equality therefore does not mean the output buffer is final.
    let (g, code, values) = shared_null_exit(13);
    let body = structure(&g, &code, &values);
    assert!(body.contains("L_E:\n"), "{body}");
    assert_eq!(body.matches("goto L_E;").count(), 10);
    assert_eq!(body.matches(NULL_THROW).count(), 4);
    assert!(body.contains(&format!("if (!(C0)) {NULL_THROW}")));
}

fn shared_array_exit(checks: usize, pc: u64) -> (Graph, Vec<Code>, Vec<String>) {
    let (mut g, mut c, v) = shared_null_exit(checks);
    let target = checks + 1;
    g.index.remove(&(target as u64));
    g.blocks[target].start = pc;
    g.index.insert(pc, target);
    for b in &mut g.blocks[..checks] {
        b.edges[1] = pc;
    }
    c[target].exit = Some(ARRAY_THROW.to_owned());
    (g, c, v)
}

#[test]
fn shared_guard_credits_use_the_actual_hex_width_without_growth() {
    for checks in [2, 13, 75] {
        for pc in [0xab, 0x1234567, u64::MAX] {
            let (g, c, v) = shared_array_exit(checks, pc);
            let text = structure(&g, &c, &v);
            let mut previous = String::new();
            for i in 0..checks {
                writeln!(
                    previous,
                    "    B{i};\n    if (!(C{i}))\n        goto L_{pc:X};"
                )
                .unwrap();
            }
            writeln!(
                previous,
                "    B{checks};\n    return;\nL_{pc:X}:\n    {ARRAY_THROW}"
            )
            .unwrap();
            let jumps = text.matches(&format!("goto L_{pc:X};")).count();
            assert!(
                text.len() <= previous.len() && text.lines().count() <= previous.lines().count()
            );
            assert_eq!(text.contains(&format!("L_{pc:X}:")), jumps != 0);
            assert_eq!(
                text.matches(ARRAY_THROW).count(),
                checks - jumps + usize::from(jumps > 0)
            );
            if checks == 2 && pc == u64::MAX {
                assert_eq!(jumps, 0);
            }
            if checks == 75 {
                assert!(jumps > 0 && jumps < checks);
            }
        }
    }
}

#[test]
fn terminal_with_fallthrough_or_work_retains_its_real_entry() {
    let (mut g, mut c, v) = shared_array_exit(13, u64::MAX);
    g.blocks[13].edges = vec![u64::MAX];
    g.blocks[14].preds.push(13);
    c[13].exit = None;
    let text = structure(&g, &c, &v);
    assert!(text.ends_with(&format!(
        "    B13;\nL_FFFFFFFFFFFFFFFF:\n    {ARRAY_THROW}\n"
    )));
    c[14].body.push("Observe();".into());
    let text = structure(&g, &c, &v);
    assert_eq!(text.matches("Observe();").count(), 1);
    assert_eq!(text.matches(ARRAY_THROW).count(), 1);
    assert_eq!(text.matches("goto L_").count(), 13);
}

#[test]
fn layout_records_keep_full_positions_and_compact_only_bounded_data() {
    let old_stop = size_of::<(usize, Option<(usize, usize)>)>();
    let mark = size_of::<(usize, Mark)>();
    let stop = size_of::<schedule::Stop>();
    assert!(stop < old_stop);
    assert!(mark <= 3 * size_of::<usize>());
    eprintln!("layout record bytes: position+mark={mark} stop={stop} previous stop={old_stop}");
    // The jump removed from each sequence may have any hexadecimal width.
    for pc in [0x10, 0x1ab_cdef, u64::MAX] {
        let (mut g, mut code, v) = graph(&[&[2], &[3], &[1], &[2], &[]]);
        for block in &mut g.blocks {
            block.phis.clear();
            for target in &mut block.edges {
                if *target == 2 {
                    *target = pc;
                }
            }
        }
        g.blocks[2].start = pc;
        g.index.remove(&2);
        g.index.insert(pc, 2);
        code[0].body = vec!["Text(\"λ\");".into()];
        code[2].body.clear();
        code[4].exit = None;
        assert_eq!(
            structure(&g, &code, &v),
            format!("    Text(\"λ\");\nL_{pc:X}:\n    B1;\n    B3;\n    goto L_{pc:X};\n    B4;\n")
        );
    }
}

#[test]
fn ordinary_split_guard_still_contributes_to_shared_throw_budget() {
    // Four split tests save 32 bytes, insufficient for even one array
    // throw. Two additional guards to a block with work bring it to 48.
    let mut edges = (0..6)
        .map(|i| vec![i + 1, if i < 4 { 7 } else { 8 }])
        .collect::<Vec<_>>();
    edges.extend([vec![], vec![], vec![]]);
    let (mut g, mut c, v) = graph(&edges.iter().map(Vec::as_slice).collect::<Vec<_>>());
    for b in &mut g.blocks {
        b.phis.clear();
    }
    c[7].body.clear();
    c[7].exit = Some(ARRAY_THROW.into());
    let actual = structure(&g, &c, &v);
    assert_eq!(actual.matches(ARRAY_THROW).count(), 2, "{actual}");
    assert_eq!(actual.matches("goto L_7;").count(), 3);
    assert_eq!(actual.matches("goto L_8;").count(), 2);
    assert_eq!(actual.matches("B8;").count(), 1);
    assert!(actual.contains(&format!("if (!(C0)) {ARRAY_THROW}")));
}

#[test]
fn compact_branches_cannot_spend_a_missing_line_or_hide_a_real_jump() {
    let original = "    if (a)\n    {\n        goto L_A;\n    }\n";
    let choose = |candidate: &str, remaining| {
        choose_compact((original.to_owned(), 1), (candidate.to_owned(), remaining)).0
    };
    let shorter = "    if (a) { Hit(); }\n";
    assert_eq!(choose(shorter, 0), shorter);
    assert_eq!(choose(shorter, 1), original);
    assert_eq!(choose("        Hit();\n", 0), original);
    assert_eq!(choose("    a;\n    b;\n    c;\n    d;\n", 0), original);
    assert_eq!(choose(&"a".repeat(original.len() + 1), 0), original);
    // Labels and jumps in a string literal are not control-flow events.
    let literal = "    Hit(\"goto L_A;\");\n";
    assert_eq!(choose(literal, 0), literal);
}

#[test]
fn compact_retry_retains_diamond_calls_once() {
    // A diamond and a shared exception block. Extra tail statements
    // put the flattened layout just over the ordinary byte limit.
    let guards = 16;
    let tail_lines = 6;
    let n = guards + 8;
    let mut edges: Vec<Vec<usize>> = (0..guards).map(|i| vec![n, i + 1]).collect();
    edges.extend([
        vec![n - 5, n - 7],
        vec![n - 5, n - 6],
        vec![n - 4],
        vec![n - 4],
        vec![n, n - 3],
        vec![n, n - 2],
        vec![n, n - 1],
        vec![],
        vec![],
    ]);
    let (mut g, mut c, v) = graph(&edges.iter().map(Vec::as_slice).collect::<Vec<_>>());
    for b in &mut g.blocks {
        b.phis.clear();
    }
    c[n].body.clear();
    c[n].exit = Some(NULL_THROW.to_owned());
    for i in 0..tail_lines {
        c[n - 1].body.push(format!("T{i}();"));
    }
    let body = structure(&g, &c, &v);
    assert!(body.contains(") {\n"));
    for (i, code) in c.iter().take(n).enumerate() {
        assert_eq!(body.matches(&format!("B{i};")).count(), 1);
        if code.condition.is_some() {
            assert_eq!(body.matches(&format!("C{i})")).count(), 1);
        }
    }
    for i in 0..tail_lines {
        assert_eq!(body.matches(&format!("T{i}();")).count(), 1);
    }
}

#[test]
fn private_case_can_break_to_the_switch_continuation_after_its_own_copy() {
    let (mut g, code, values) = table_with_forward_stub();
    g.blocks[4].edges = vec![2];
    g.blocks[2].preds.push(4);
    g.blocks[2].phis[0].args.push((Some(4), 12));
    g.blocks[6].preds.clear();
    g.blocks[6].phis.clear();
    let text = structure(&g, &code, &values);
    let flat = text.split_whitespace().collect::<Vec<_>>().join(" ");
    assert!(
        flat.contains("case 1: B4; p2 = v4; break; case 2:"),
        "{text}"
    );
    assert!(flat.contains("p2 = v1; break;"), "{text}");
    assert_eq!(text.matches("B4;").count(), 1);
    assert!(!text.contains("L_4"));
}

#[test]
fn extra_throw_budget_cannot_hide_a_longer_or_deeper_result() {
    let old = ("    if (f) goto L_A;\n".to_owned(), 2);
    let equal_depth = ("    if (f) break;\n".to_owned(), 1);
    assert!(better(&old, &equal_depth, false));
    assert!(!better(&old, &equal_depth, true));
    for other in [
        ("     more();\n".to_owned(), 0),
        ("x;\ny;\n".to_owned(), 1),
        ("z".repeat(old.0.len() + 1), 0),
        ("x;\n".to_owned(), 2),
    ] {
        assert!(!better(&old, &other, false));
    }
}

fn detached_writer<'a>(g: &'a View<'a>, codes: &'a [Code], values: &'a Labels) -> Writer<'a> {
    let n = g.blocks.len();
    Writer {
        graph: g,
        codes,
        values,
        loop_ends: &[0; 16],
        edges: None,
        inline: vec![false; n],
        cleanup: false,
        style: Style::Diamonds,
        track_guards: false,
        initial_credit: 0,
        final_credit: 0,
        out: String::new(),
        marks: vec![],
        sizes: &[],
        extra_bytes: 0,
        extra_lines: 0,
        embedded_labels: 0,
        deepest: 0,
        publication_depth: 0,
        labels: vec![0; n],
        stops: vec![],
        layout: None,
        breaks: vec![],
        pinned: 0,
        extended: false,
        compact: false,
        cases: CaseLayout::Standard,
        more_cascades: false,
    }
}

#[test]
fn separated_diamond_moves_only_exclusive_edges() {
    let edges: &[&[usize]] = &[&[3, 1], &[4, 2], &[5], &[6], &[5], &[6], &[]];
    check(edges);
    for shape in 0..6 {
        let (mut g, mut c, v) = graph(edges);
        let mut r = Region {
            end: 3,
            then: Some(3),
            enclosing: None,
            depth: 2,
        };
        match shape {
            1 => g.blocks[4].preds.push(3),
            2 => g.blocks[2].edges = vec![6],
            3 => c[4].metadata_guard = true,
            4 => {
                r.enclosing = Some(Loop {
                    header: 0,
                    after: Some(6),
                    through_inline: None,
                })
            }
            5 => g.blocks[5].preds.push(3),
            _ => {}
        }
        let view = View {
            blocks: &g.blocks,
            index: &g.index,
            edge_values: &EdgeValues::new(),
        };
        let mut writer = detached_writer(&view, &c, &v);
        let result = writer.separated_diamond(1, 4, 2, "C1", r);
        if (1..=4).contains(&shape) {
            assert_eq!(result, None);
            assert!(writer.out.is_empty() && writer.inline.iter().all(|v| !*v));
            continue;
        }
        assert_eq!(result, Some(3));
        let text = writer.out.split_whitespace().collect::<Vec<_>>().join(" ");
        assert!(
            text.starts_with("if (C1) { p4 = v1; B4; p5 = v4; } else { p2 = v1; B2; p5 = v2; }"),
            "{text}"
        );
        assert!(writer.inline[4]);
        assert_eq!(writer.inline[5], shape == 0);
        if shape == 0 {
            assert!(text.ends_with("B5; p6 = v5; goto L_6;"));
        } else {
            assert!(text.ends_with("} goto L_5;"));
        }
    }
}

#[test]
fn short_tail_needs_both_terminators_and_private_entries() {
    for shape in 0..5 {
        let (mut g, mut c, v) = graph(&[&[2, 1], &[5], &[6]]);
        c[2].body.clear();
        match shape {
            1 => c[2].external[0].1 = "MayReturn();".into(),
            2 => c[1].external[0].1 = "Invoke(); // return;".into(),
            3 => g.blocks[2].preds.push(1),
            4 => c[2].external[0].0 = 7,
            _ => {}
        }
        let view = View {
            blocks: &g.blocks,
            index: &g.index,
            edge_values: &EdgeValues::new(),
        };
        let mut writer = detached_writer(&view, &c, &v);
        let r = Region {
            end: 3,
            then: None,
            enclosing: None,
            depth: 1,
        };
        let result = writer.short_tail(0, 2, 1, "C0", r);
        if shape == 0 {
            assert_eq!(result, Some(3));
            assert_eq!(
                writer.out.split_whitespace().collect::<Vec<_>>().join(" "),
                "if (C0) { p2 = v0; return E6; } p1 = v0; B1; return E5;"
            );
        } else {
            assert!(result.is_none() && writer.out.is_empty());
        }
    }
}

#[test]
fn only_bare_single_statements_omit_the_branch_braces() {
    let (mut g, mut c, v) = graph(&[&[2, 1], &[2], &[]]);
    for b in &mut g.blocks {
        b.phis.clear();
    }
    let view = View {
        blocks: &g.blocks,
        index: &g.index,
        edge_values: &EdgeValues::new(),
    };
    let region = Region {
        end: 2,
        then: Some(2),
        enclosing: None,
        depth: 1,
    };
    for (s, ok) in [
        ("__x.Call();", true),
        ("__x = Restore();", true),
        ("__x.Run(); Other();", false),
        ("__x = 1; // comment", false),
        ("__x /* trace */ = value;", false),
        ("dynamic __x = value;", false),
        ("if (flag) __x.Call();", false),
        ("__x.Call(\narg);", false),
    ] {
        c[1].body = vec![s.to_owned()];
        let writer = detached_writer(&view, &c, &v);
        assert_eq!(writer.embedded_arm(0, 1, 2, region), ok, "{s}");
    }
}

#[test]
fn switch_edge_to_outer_continuation_stays_explicit() {
    let (g, c, v) = table_with_forward_stub();
    let view = View {
        blocks: &g.blocks,
        index: &g.index,
        edge_values: &EdgeValues::new(),
    };
    let region = Region {
        end: 3,
        then: Some(3),
        enclosing: None,
        depth: 1,
    };
    let mut writer = detached_writer(&view, &c, &v);
    assert_eq!(writer.private_case(1, 4, region), Some(()));
    assert!(writer.inline[4]);
    assert_eq!(
        writer.out.split_whitespace().collect::<Vec<_>>().join(" "),
        "B4; p6 = v4; goto L_6;"
    );
    let mut writer = detached_writer(&view, &c, &v);
    let loop_region = Region {
        enclosing: Some(Loop {
            header: 0,
            after: Some(6),
            through_inline: None,
        }),
        ..region
    };
    assert_eq!(writer.private_case(1, 4, loop_region), None);
    assert!(writer.out.is_empty());
}

#[test]
fn adjacent_null_tests_preserve_order_and_only_the_false_edge_copy() {
    let (mut g, mut c, v) = graph(&[&[3, 1], &[3, 2], &[], &[]]);
    c[1].condition = Some("__y is not null".to_owned());
    c[1].body.clear();
    g.blocks[1].phis.clear();
    g.blocks[3].phis.clear();
    let view = View {
        blocks: &g.blocks,
        index: &g.index,
        edge_values: &EdgeValues::new(),
    };
    let mut w = detached_writer(&view, &c, &v);
    w.style = Style::Cascade;
    let r = Region {
        end: 4,
        then: None,
        enclosing: None,
        depth: 1,
    };
    assert_eq!(w.cascade(0, "__x is null", 3, 1, r), Some(2));
    assert_eq!(w.labels[3], 1);
    assert_eq!(
        w.out,
        "    if ((__x is null) || (__y is not null)) goto L_3;\n    p2 = v1;\n"
    );
}

#[test]
fn cascades_refuse_secondary_entries_dynamic_operators_and_skipped_work() {
    for shape in 0..9 {
        let (mut g, mut c, v) = graph(&[&[3, 1], &[3, 2], &[], &[]]);
        c[1].condition = Some("(uint)(__x) < 3".to_owned());
        c[1].body.clear();
        if shape != 0 {
            g.blocks[1].phis.clear();
        }
        if shape != 1 {
            g.blocks[3].phis.clear();
        }
        match shape {
            2 => g.blocks[1].preds.push(2),
            3 => c[1].body.push("effect();".into()),
            4 => c[1].condition = Some("__a != __b".into()),
            5 => c[1].condition = Some("Next() is null".into()),
            6 => c[1].class_guard = true,
            7 => g.blocks[1].edges.swap(0, 1),
            _ => {}
        }
        let view = View {
            blocks: &g.blocks,
            index: &g.index,
            edge_values: &EdgeValues::new(),
        };
        let mut w = detached_writer(&view, &c, &v);
        w.style = Style::Cascade;
        let r = Region {
            end: 4,
            then: None,
            enclosing: None,
            depth: 1,
        };
        let end = w.cascade(0, "__x is null", 3, 1, r);
        assert_eq!(end.is_some(), shape == 8);
        if shape != 8 {
            assert!(w.out.is_empty());
        }
    }
}

#[test]
fn a_cold_arm_may_leave_a_nested_region_only_with_its_original_edges() {
    for shape in 0..4 {
        let (mut g, c, v) = graph(&[&[3, 1], &[2], &[], &[2]]);
        let mut r = Region {
            end: 2,
            then: Some(2),
            enclosing: None,
            depth: 2,
        };
        match shape {
            1 => g.blocks[3].preds.push(2),
            2 => {
                r.enclosing = Some(Loop {
                    header: 0,
                    after: Some(2),
                    through_inline: None,
                })
            }
            3 => g.blocks[3].edges = vec![0],
            _ => {}
        }
        let view = View {
            blocks: &g.blocks,
            index: &g.index,
            edge_values: &EdgeValues::new(),
        };
        let mut w = detached_writer(&view, &c, &v);
        w.style = Style::Cascade;
        let result = w.move_guard(
            0,
            Guard {
                cond: "flag",
                reverse: false,
            },
            3,
            1,
            r,
        );
        if shape == 0 {
            assert_eq!(result, Some(()));
            assert!(w.inline[3]);
            assert_eq!(
                w.out.lines().map(str::trim).collect::<Vec<_>>(),
                [
                    "if (flag) {",
                    "p3 = v0;",
                    "B3;",
                    "p2 = v3;",
                    "goto L_2;",
                    "}",
                    "p1 = v0;"
                ]
            );
        } else {
            assert_eq!(result, None);
            assert!(w.out.is_empty());
        }
    }
}

#[test]
fn moved_arm_keeps_newline_without_else_and_copies_with_else() {
    for keep in [true, false] {
        let (mut g, c, v) = graph(&[&[3, 1], &[2], &[], &[1]]);
        if !keep {
            g.blocks[1].phis.clear();
        }
        let view = View {
            blocks: &g.blocks,
            index: &g.index,
            edge_values: &EdgeValues::new(),
        };
        let mut w = detached_writer(&view, &c, &v);
        w.style = Style::Cascade;
        let r = Region {
            end: 2,
            then: Some(2),
            enclosing: None,
            depth: 1,
        };
        assert_eq!(
            w.move_guard(
                0,
                Guard {
                    cond: "flag",
                    reverse: false
                },
                3,
                1,
                r
            ),
            Some(())
        );
        assert!(w.out.ends_with("}\n"));
        assert_eq!(w.out.contains("else\n"), keep);
        assert_eq!(w.out.contains("p1 = v0;"), keep);
        assert_eq!(w.out.contains("p1 = v3;"), keep);
    }
}

#[test]
fn compact_copy_requires_one_assignment_and_an_exclusive_arm() {
    for shape in 0..8 {
        let (mut g, mut c, v) = graph(&[&[2, 1], &[2], &[]]);
        c[1].body.clear();
        if shape != 1 {
            g.blocks[1].phis.clear();
        }
        let mut overrides = EdgeValues::from([((1, 2), "FromEdge()".to_owned())]);
        match shape {
            2 => g.blocks[1].preds.push(2),
            3 => c[1].body.push("work();".into()),
            4 => {
                overrides.insert((1, 2), "long".repeat(40));
            }
            5 => {
                overrides.insert((1, 2), "value /* annotated */".into());
            }
            6 => {
                overrides.insert((1, 2), "x; y = z".into());
            }
            7 => {
                overrides.insert((1, 2), "x\n+y".into());
            }
            _ => {}
        }
        let view = View {
            blocks: &g.blocks,
            index: &g.index,
            edge_values: &overrides,
        };
        let mut w = detached_writer(&view, &c, &v);
        w.style = Style::Brief;
        w.out.push_str("    if (test)\n");
        let r = Region {
            end: 2,
            then: Some(2),
            enclosing: None,
            depth: 1,
        };
        let done = w.copy_arm(0, 1, 2, r);
        assert_eq!(done, shape == 0);
        assert_eq!(
            w.out,
            if done {
                "    if (test) p2 = FromEdge();\n"
            } else {
                "    if (test)\n"
            }
        );
    }
}

#[test]
fn a_tuple_copy_is_still_a_single_parallel_assignment() {
    let (mut g, mut c, v) = graph(&[&[2, 1], &[2], &[]]);
    c[1].body.clear();
    g.blocks[1].phis.clear();
    g.blocks[2].phis.push(Phi {
        reg: 1,
        id: 1,
        args: vec![(Some(1), 2)],
    });
    let view = View {
        blocks: &g.blocks,
        index: &g.index,
        edge_values: &EdgeValues::new(),
    };
    let mut w = detached_writer(&view, &c, &v);
    w.style = Style::Brief;
    w.out.push_str("    else\n");
    let r = Region {
        end: 2,
        then: Some(2),
        enclosing: None,
        depth: 1,
    };
    assert!(w.copy_arm(0, 1, 2, r));
    assert_eq!(w.out, "    else (p2, p1) = (v1, p2);\n");
}

#[test]
fn transfer_tie_requires_a_strict_saving_without_extra_labels() {
    let old: (String, usize) = (
        "    if (flag)\n        goto L_DEAD;\nL_DEAD:\n    return;\n".into(),
        1,
    );
    let compact = (
        "    if (flag) goto L_DEAD;\nL_DEAD:\n    return;\n".into(),
        1,
    );
    assert!(shorter(&old, &compact));
    assert!(!shorter(&compact, &compact));
    assert!(!shorter(&old, &("L_A:\nL_B:\nreturn;\n".into(), 1)));
    assert!(!shorter(&old, &("         return;\n".into(), 1)));
    assert!(!shorter(&old, &(compact.0.clone(), 2)));
}

#[test]
fn a_switch_transfer_stays_separate_when_the_case_owns_an_assignment() {
    for copies in [false, true] {
        let (mut g, c, v) = table_with_forward_stub();
        g.blocks[4].preds.push(3);
        if copies {
            g.blocks[4].phis.push(Phi {
                reg: 0,
                id: 4,
                args: vec![(Some(1), 9), (Some(3), 11)],
            });
        }
        let view = View {
            blocks: &g.blocks,
            index: &g.index,
            edge_values: &EdgeValues::new(),
        };
        let mut w = detached_writer(&view, &c, &v);
        w.style = Style::Brief;
        w.region(
            1,
            Region {
                end: 8,
                then: None,
                enclosing: None,
                depth: 1,
            },
        );
        let arm = w
            .out
            .split_once("case 1:")
            .unwrap()
            .1
            .split_once("case 2:")
            .unwrap()
            .0;
        assert_eq!(arm.starts_with(" goto L_4;\n"), !copies);
        assert_eq!(arm.contains("p4 = v1;"), copies);
    }
}

#[test]
fn lazy_measurement_counts_multiline_bodies_and_internal_labels() {
    let (mut g, mut codes, values) = graph(&[&[1], &[]]);
    g.blocks[1].phis.clear();
    codes[0].body = vec!["work();\nL_7:\n             x();".into()];
    let view = View {
        blocks: &g.blocks,
        index: &g.index,
        edge_values: &EdgeValues::new(),
    };
    let sizes = codes.iter().map(measure_body).collect::<Vec<_>>();
    let mut writer = detached_writer(&view, &codes, &values);
    writer.sizes = &sizes;
    writer.region(
        0,
        Region {
            end: 2,
            depth: 1,
            then: None,
            enclosing: None,
        },
    );
    let bytes = writer.cost().1;
    let (plan, _) = writer.measured(bytes, true);
    let shape = plan.shape();
    assert_eq!(shape.labels, 1);
    assert_eq!(shape.depth, 13);
    assert_eq!(shape, plan.shape());
    assert_eq!(shape, Shape::text(&plan.render().text));
}

#[test]
fn private_open_guard_preserves_fallthrough_copies_on_layout_retry() {
    let edges: &[&[usize]] = &[&[6, 1], &[4, 2], &[5, 3], &[], &[3], &[3], &[]];
    for keep in [false, true] {
        let (mut g, mut code, values) = graph(edges);
        code[6].exit = Some("Native.Stop(); // does not return".into());
        for (i, b) in g.blocks.iter_mut().enumerate() {
            if !keep || !matches!(i, 1 | 6) {
                b.phis.clear();
            }
        }
        let text = structure(&g, &code, &values);
        assert_eq!(text.matches("goto ").count(), 1, "{text}");
        let actual = text.split_whitespace().collect::<Vec<_>>().join(" ");
        let marker = "B6; Native.Stop(); // does not return }";
        assert_eq!(actual.matches(marker).count(), 1, "{text}");
        let pair = if keep {
            format!("if (C0) {{ p6 = v0; {marker} p1 = v0; B1;")
        } else {
            format!("if (C0) {{ {marker} B1;")
        };
        assert!(actual.contains(&pair), "{actual}");
    }
}

#[test]
fn open_exit_rejects_successor_motion_or_nested_fallthrough() {
    let (mut g, mut code, values) = graph(&[&[3, 1], &[2], &[], &[1]]);
    for b in &mut g.blocks {
        b.phis.clear();
    }
    code[2].exit = Some("Native.Stop(); // does not return".into());
    let view = View {
        blocks: &g.blocks,
        index: &g.index,
        edge_values: &EdgeValues::new(),
    };
    let mut w = detached_writer(&view, &code, &values);
    let region = Region {
        end: 4,
        then: None,
        enclosing: None,
        depth: 1,
    };
    w.style = Style::Original;
    w.region(0, region);
    assert_eq!(w.pinned, 1);
    let mut w = detached_writer(&view, &code, &values);
    w.style = Style::Brief;
    w.region(0, region);
    assert!(w.inline[3]);
    assert_eq!(w.pinned, 0);
    let mut w = detached_writer(&view, &code, &values);
    w.region(2, Region { depth: 2, ..region });
    assert_eq!(w.pinned, 0);
}

#[test]
fn adjacent_primitive_cast_guards_can_short_circuit_in_a_separate_retry() {
    for (first, second, safe) in [
        ("@input is null", "(uint)(__v) <= (uint)5", true),
        ("(int)count >= (int)2", "target is not null", true),
        ("__v == 0", "target is null", false),
        ("(uint)Next() <= (uint)5", "target is null", false),
        ("value is null", "(int)__v > other", false),
    ] {
        let (mut g, mut c, v) = graph(&[&[3, 1], &[3, 2], &[], &[]]);
        c[1].condition = Some(second.to_owned());
        c[1].body.clear();
        g.blocks[1].phis.clear();
        g.blocks[3].phis.clear();
        let view = View {
            blocks: &g.blocks,
            index: &g.index,
            edge_values: &EdgeValues::new(),
        };
        let mut w = detached_writer(&view, &c, &v);
        w.style = Style::Brief;
        let r = Region {
            end: 4,
            then: None,
            enclosing: None,
            depth: 1,
        };
        assert_eq!(w.cascade(0, first, 3, 1, r), None);
        assert_eq!(w.more_cascades, safe);
        assert!(w.out.is_empty());
        w.extended = true;
        assert_eq!(w.cascade(0, first, 3, 1, r), safe.then_some(2));
        if safe {
            assert_eq!(
                w.out,
                format!("    if (({first}) || ({second})) goto L_3;\n    p2 = v1;\n")
            );
        } else {
            assert!(w.out.is_empty());
        }
    }
}

#[test]
fn edge_plan_handles_entry_backedges_wide_reordered_phis_and_missing_local_targets() {
    let mut incoming: Vec<&[usize]> = vec![&[0]; 20];
    incoming[0] = &[300];
    let (mut g, c, values) = graph(&incoming);
    let entry = &mut g.blocks[0];
    entry.phis[0].args.insert(0, (None, 0));
    let mut second = entry.phis[0].clone();
    second.id = 1;
    second.reg = 1;
    second.args[1..].reverse();
    entry.phis.push(second);
    // Neither argument list matches this projected predecessor order.
    entry.preds.rotate_left(4);
    let overrides = EdgeValues::from([
        ((7, 0), "custom".to_owned()),
        ((8, 0), "p0".to_owned()),
        ((8, 1), "p1".to_owned()),
    ]);
    let view = View {
        blocks: &g.blocks,
        index: &g.index,
        edge_values: &overrides,
    };
    let plan = edges::Plan::new(&view, &values);
    let mut planned = detached_writer(&view, &c, &values);
    planned.edges = Some(&plan);
    assert_eq!(planned.first_target(0), None);
    for from in (1..incoming.len()).rev() {
        assert_eq!(planned.first_target(from), Some(0));
        for depth in [0, 1, 5] {
            planned.out.clear();
            planned.copies(depth, from, 0);
            let expected = if from == 8 {
                String::new()
            } else {
                let a = if from == 7 {
                    "custom".to_owned()
                } else {
                    format!("v{from}")
                };
                format!("{}(p0, p1) = ({a}, v{from});\n", " ".repeat(4 * depth))
            };
            assert_eq!(planned.out, expected);
        }
    }
}

#[test]
fn planned_wide_join_preserves_each_conditional_edge() {
    let mut branches: Vec<Vec<usize>> = (0..31).map(|i| vec![32, i + 1]).collect();
    branches.push(vec![32]);
    branches.push(vec![]);
    let edges = branches.iter().map(Vec::as_slice).collect::<Vec<_>>();
    check(&edges);
}

#[test]
fn outlined_arm_rejoins_a_private_chain_at_its_real_phi() {
    // The taken arm lives after a shared continuation in address order.
    let (mut g, mut code, values) = graph(&[&[4, 1], &[2], &[3], &[], &[3]]);
    g.blocks[1].phis.clear();
    code[1].body.clear();
    g.blocks[2].phis.clear();
    let body = structure(&g, &code, &values);
    assert!(!body.contains("goto L_"), "{body}");
    assert!(
        body.contains("p3 = v4;") && body.contains("p3 = v2;"),
        "{body}"
    );
    check(&[&[4, 1], &[2], &[3], &[], &[3]]);
}

#[test]
fn outlined_diamond_rejects_secondary_entries_and_conditional_arms() {
    for edges in [
        [&[4, 1][..], &[2], &[3], &[2], &[3]],
        [&[4, 1][..], &[2], &[3], &[4], &[3]],
        [&[4, 1][..], &[2], &[3], &[], &[3, 1]],
    ] {
        let (g, c, v) = graph(&edges);
        let view = View {
            blocks: &g.blocks,
            index: &g.index,
            edge_values: &EdgeValues::new(),
        };
        let mut w = detached_writer(&view, &c, &v);
        w.style = Style::Brief;
        w.compact = true;
        let r = Region {
            depth: 1,
            end: 5,
            then: None,
            enclosing: None,
        };
        assert!(w.outlined_diamond(0, 4, 1, "flag", r).is_none());
        assert!(w.out.is_empty());
        assert!(w.inline.iter().all(|b| !*b));
    }
}

#[test]
fn retired_address_copies_can_shorten_a_guard_without_moving_its_block() {
    let (g, mut c, v) = shared_array_exit(8, 0x123456);
    let original = structure(&g, &c, &v);
    c[0].area_copies = 64;
    let result = structure(&g, &c, &v);
    assert!(
        result.matches("goto ").count() < original.matches("goto ").count(),
        "{result}"
    );
    assert!(result.len() <= original.len() + 64);
    assert!(result.lines().count() <= original.lines().count());
    assert_eq!(
        result.replace(ARRAY_THROW, "goto L_123456;"),
        original.replace(ARRAY_THROW, "goto L_123456;")
    );
}

#[test]
fn conditional_fallthrough_skips_an_inlined_return() {
    let (mut g, mut c, v) = graph(&[&[2, 1], &[], &[1]]);
    for b in &mut g.blocks {
        b.phis.clear();
    }
    c[1].body.clear();
    let src = structure(&g, &c, &v);
    assert!(!src.contains("goto"), "{src}");
    assert_eq!(src.matches("return;").count(), 2, "{src}");
    assert!(src.contains("if (!(C0)) return;"), "{src}");
}

#[test]
fn scheduled_guards_require_an_exact_private_path_and_space_for_the_arm() {
    let fold = |case| {
        // A schedule has combined blocks 1 and 3 before the join at 4.
        let (mut g, mut c, v) = graph(&[&[4, 1], &[3], &[], &[4], &[]]);
        for b in &mut g.blocks {
            b.phis.clear();
        }
        g.blocks[4].start = 0x1234567;
        g.blocks[0].edges[0] = 0x1234567;
        g.blocks[3].edges[0] = 0x1234567;
        g.index.remove(&4);
        g.index.insert(0x1234567, 4);
        c[0].condition = Some("value < 0".into());
        c[1].body = vec!["__a = read();".into(), "__b = __a.count;".into()];
        c[3].body = vec!["__a.Apply(__b);".into()];
        let mut text = String::from(
            "    if (value < 0) goto L_1234567;\n    __a = read();\n    __b = __a.count;\n    __a.Apply(__b);\n",
        );
        match case {
            1 => g.blocks[3].preds.push(2),
            2 => g.blocks[3].edges[0] = 2,
            3 => g.blocks[1].phis.push(Phi {
                reg: 0,
                id: 1,
                args: vec![(Some(0), 3)],
            }),
            4 => text.push_str("    Extra();\n"),
            5 => text = text.replace("read();", "read();\nL_A:"),
            6 => c[3].metadata_guard = true,
            7 => c[1].body[0] = "__a = read(); // keep".into(),
            8 => g.blocks[3].edges[0] = 1,
            _ => (),
        }
        let end = text.len();
        text.push_str("L_1234567:\n");
        let view = View {
            blocks: &g.blocks,
            index: &g.index,
            edge_values: &EdgeValues::new(),
        };
        let w = detached_writer(&view, &c, &v);
        let mut plan = skip::Plan::default();
        plan.begin(0, 0, 1, false);
        plan.label(&w, 4, &text, end);
        if case != 9 {
            text.push_str("    if (extra) {\n        Work();\n    }\n");
        }
        let out = plan.apply(text.clone());
        if case == 0 {
            assert!(out.starts_with("    if (!(value < 0)) {\n        __a = read();\n        __b = __a.count;\n        __a.Apply(__b);\n    }\n"),"{out}");
            assert!(!out.contains("L_1234567"));
            assert!(out.len() < text.len());
        } else {
            assert_eq!(out, text, "case {case}");
        }
    };
    for case in 0..=9 {
        fold(case);
    }
}

#[test]
fn array_layout_is_compared_before_the_last_return_fold() {
    let (mut g, mut c, v) = graph(&[&[2, 1], &[], &[1]]);
    for b in &mut g.blocks {
        b.phis.clear();
    }
    c[1].body.clear();
    let layout = original(&g, &c, &v, &EdgeValues::new());
    assert!(layout.text.contains("goto L_2;"));
    let plain = layout.text.clone();
    let folded = layout.finish();
    assert!(!folded.contains("goto"));
    assert!(compact_body(&plain, &folded, 0));
    assert!(!compact_body(&folded, &plain, 0));
}

#[test]
fn recovered_vector_savings_cannot_pay_for_a_deeper_or_longer_path() {
    let late = "    if (b) goto L_A;\nL_A:\n    return;\n";
    let early = "    if (b) throw new System.NullReferenceException();\n    return;\n";
    let saved = early.len() - late.len();
    assert!(prefer_vector_layout(late, early, saved));
    assert!(!prefer_vector_layout(late, early, saved - 1));
    assert!(!prefer_vector_layout(late, "        return;\n", saved));
    assert!(!prefer_vector_layout(
        late,
        "    f();\n    f();\n    f();\n    return;\n",
        saved
    ));
    assert!(!prefer_vector_layout(late, late, saved));
}

#[test]
fn vector_credit_moves_only_when_a_throw_can_be_shared() {
    let mut c = Code {
        vector_savings: 43,
        area_copies: 12,
        folded_bytes: 23,
        shared_publication: true,
        reload_guard: true,
        indexed_marks: 1,
        ..Code::default()
    };
    let mut budget = GuardBudget::default();
    budget.include(&c);
    assert_eq!(
        budget.early,
        2 * NULL_THROW.len() + 23 + "Native.il2cpp_codegen_write_barrier_dirty();".len()
    );
    assert_eq!(budget.late, 12);
    assert_eq!(budget.vectors, 43);
    c = Code {
        vector_savings: 43,
        ..Code::default()
    };
    budget.include(&c);
    assert_eq!(budget.credits(false), (budget.early, 98));
    assert_eq!(budget.credits(true), (budget.early + 86, 12));
    assert!(!budget.may_retry(false, 34));
    assert!(budget.may_retry(true, MAX_RETRY_BLOCKS));
    assert!(!budget.may_retry(true, MAX_RETRY_BLOCKS + 1));
    assert!(!GuardBudget::default().may_retry(true, 5));
}

#[test]
fn scheduled_copy_guard_keeps_both_edges_and_shared_labels() {
    for case in 0..10 {
        let (mut g, mut codes, values) = graph(&[&[3, 1], &[3], &[3], &[]]);
        g.blocks[1].phis.clear();
        codes[0].condition = Some("IsReady()".into());
        codes[1].body = vec!["__a.Read();".into()];
        let mut edge_values = EdgeValues::new();
        edge_values.insert((1, 3), "__a.result".to_owned());
        let mut text = String::from(
            "    if (IsReady()) {\n        p3 = v0;\n        goto L_3;\n    }\n    __a.Read();\n    p3 = __a.result;\n",
        );
        match case {
            1 => g.blocks[1].preds.push(2),
            2 => g.blocks[1].edges[0] = 2,
            3 => text = text.replace("v0;", "v1;"),
            4 => text = text.replace("__a.result;", "__b.result;"),
            5 => text.push_str("    More();\n"),
            6 => codes[1].body[0] = "__b.Read();".into(),
            7 => codes[1].metadata_guard = true,
            8 => text = text.replace("    __a.Read();", "L_1:\n    __a.Read();"),
            9 => text = text.replace(") {", ")\n    {"),
            _ => (),
        }
        let end = text.len();
        text.push_str("L_3:\n");
        let view = View {
            blocks: &g.blocks,
            index: &g.index,
            edge_values: &edge_values,
        };
        let mut w = detached_writer(&view, &codes, &values);
        w.labels[3] = 2;
        let mut plan = skip::Plan::default();
        plan.begin(0, 0, 1, false);
        plan.label(&w, 3, &text, end);
        text.push_str("    Consume(p3);\n");
        let result = plan.apply(text.clone());
        if case == 0 || case == 9 {
            assert_eq!(
                result,
                "    if (IsReady()) p3 = v0;\n    else {\n        __a.Read();\n        p3 = __a.result;\n    }\nL_3:\n    Consume(p3);\n"
            );
        } else {
            assert_eq!(result, text, "case {case}");
        }
    }
}

#[test]
fn skip_keeps_other_callers_of_shared_targets_and_avoids_dynamic_negation() {
    for (cond, fold) in [
        ("__r is null", true),
        ("Predicate()", false),
        ("__r == 0", false),
    ] {
        let (mut g, mut code, v) = graph(&[&[3, 1], &[3], &[3], &[]]);
        for b in &mut g.blocks {
            b.phis.clear();
        }
        code[0].condition = Some(cond.into());
        code[1].body = vec!["__a.Read();".into()];
        let view = View {
            blocks: &g.blocks,
            index: &g.index,
            edge_values: &EdgeValues::new(),
        };
        let mut w = detached_writer(&view, &code, &v);
        w.labels[3] = 2;
        let mut plan = skip::Plan::default();
        let mut src = format!("    if ({cond}) goto L_3;\n    __a.Read();\n");
        let end = src.len();
        src.push_str("L_3:\n");
        plan.begin(0, 0, 1, false);
        plan.label(&w, 3, &src, end);
        src.push_str("    More();\n");
        let out = plan.apply(src.clone());
        if fold {
            assert_eq!(
                out,
                "    if (__r is not null) __a.Read();\nL_3:\n    More();\n"
            );
        } else {
            assert_eq!(out, src);
        }
    }
}

#[test]
fn reversed_skip_preserves_crossed_parallel_copies_and_last_use_label() {
    let (mut g, mut code, mut values) = graph(&[&[1, 2], &[2], &[]]);
    g.blocks[1].phis.clear();
    g.blocks[2].phis.push(Phi {
        reg: 1,
        id: 1,
        args: vec![(Some(0), 2), (Some(1), 5)],
    });
    g.blocks[2].phis[0].args = vec![(Some(0), 1), (Some(1), 4)];
    code[0].condition = Some("Observe()".into());
    code[1].body.clear();
    values[4] = "fresh()".to_owned();
    let view = View {
        blocks: &g.blocks,
        index: &g.index,
        edge_values: &EdgeValues::new(),
    };
    let mut w = detached_writer(&view, &code, &values);
    w.labels[2] = 1;
    let mut plan = skip::Plan::default();
    let mut src = String::from(
        "    if (!(Observe())) {\n        (p2, p1) = (p1, p2);\n        goto L_2;\n    }\n    (p2, p1) = (fresh(), v2);\n",
    );
    let end = src.len();
    src.push_str("L_2:\n");
    plan.begin(0, 0, 1, true);
    plan.label(&w, 2, &src, end);
    src.push_str("    Consume(p2, p1);\n");
    assert_eq!(
        plan.apply(src),
        "    if (!(Observe())) (p2, p1) = (p1, p2);\n    else {\n        (p2, p1) = (fresh(), v2);\n    }\n    Consume(p2, p1);\n"
    );
}

#[test]
fn scheduled_null_tests_keep_the_assignment_on_the_short_circuit_edge() {
    for case in 0..18 {
        let (mut g, mut c, values) = graph(&[&[3, 1], &[3, 2], &[], &[]]);
        for i in [1, 3] {
            g.blocks[i].phis.clear();
        }
        c[0].condition = Some("__x1_10 is null".into());
        c[1].condition = Some("__x2_11 is null".into());
        c[1].body = vec!["__x2_11 = Read(__x1_10);".into()];
        let mut text = String::from(
            "    if (__x1_10 is null) goto L_3;\n    __x2_11 = Read(__x1_10);\n    if (__x2_11 is null) goto L_3;\n    Work();\n",
        );
        match case {
            1 => g.blocks[1].preds.push(2),
            2 => g.blocks[1].edges[0] = 0,
            3 | 4 => g.blocks[if case == 3 { 1 } else { 3 }].phis.push(Phi {
                reg: 1,
                id: 0,
                args: vec![],
            }),
            5 => text = text.replace("Read(", "Other("),
            6 => text = text.replace("    __x2", "    Extra();\n    __x2"),
            7 => c[1].class_guard = true,
            8 => c[1].body.push("Extra();".into()),
            9 => text = text.replacen("goto L_3;", "throw error;", 1),
            10 => {
                text = text.replace(
                    "if (__x2_11 is null) goto L_3;",
                    "if (__x2_11 is null) throw error;",
                )
            }
            11 => {
                c[0].condition = Some("__x1_10 == null".into());
                text = text.replace("__x1_10 is null", "__x1_10 == null");
            }
            12 => {
                c[1].body = vec!["__x3_12 = Read(__x1_10);".into()];
                text = text.replace("__x2_11 =", "__x3_12 =");
            }
            13 => {
                c[1].body = vec!["__x2_11 = ref Read(__x1_10);".into()];
                text = text.replace("= Read", "= ref Read");
            }
            14 => {
                c[1].body = vec!["__x2_11 = Read(__x1_10); // effect".into()];
                text = text.replace("10);", "10); // effect");
            }
            15 => {
                c[1].body = vec!["__x2_property = Read(__x1_10);".into()];
                c[1].condition = Some("__x2_property is null".into());
                text = text.replace("__x2_11", "__x2_property");
            }
            16 => {
                c[1].condition = Some("__x2_11 == null".into());
                text = text.replace("__x2_11 is null", "__x2_11 == null");
            }
            17 => {
                c[1].condition = Some("__x2_11 is not null".into());
                text = text.replace("__x2_11 is null", "__x2_11 is not null");
            }
            _ => (),
        }
        let view = View {
            blocks: &g.blocks,
            index: &g.index,
            edge_values: &EdgeValues::new(),
        };
        let mut w = detached_writer(&view, &c, &values);
        w.labels[3] = 2;
        let mut plan = skip::Plan::default();
        plan.begin(0, 0, 1, false);
        plan.begin(text.find("    if (__x2").unwrap(), 1, 1, false);
        let end = text.len();
        text.push_str("L_2:\n    More();\nL_3:\n    return;\n");
        plan.label(&w, 2, &text, end);
        let result = plan.apply(text.clone());
        if case == 0 {
            assert_eq!(
                result,
                "    if (__x1_10 is null || (__x2_11 = Read(__x1_10)) is null) goto L_3;\n    Work();\nL_2:\n    More();\nL_3:\n    return;\n"
            );
        } else if case == 17 {
            assert_eq!(
                result,
                "    if (__x1_10 is null || (__x2_11 = Read(__x1_10)) is not null) goto L_3;\n    Work();\nL_2:\n    More();\nL_3:\n    return;\n"
            );
        } else {
            assert_eq!(result, text, "case {case}");
        }
    }
}

#[test]
fn shared_null_checks_can_keep_their_assignment_inside_the_pattern_test() {
    let (g, mut codes, values) = shared_null_exit(3);
    codes[4].direct_throw = true;
    for (i, code) in codes[..3].iter_mut().enumerate() {
        let name = format!("__x{i}_12345");
        code.condition = Some(format!("{name} is not null"));
        code.body = vec![format!("{name} = Read({i});")];
    }
    let out = structure(&g, &codes, &values);
    assert_eq!(out.matches(NULL_THROW).count(), 3, "{out}");
    assert!(!out.contains("goto L_") && !out.contains("L_4:"), "{out}");
    for i in 0..3 {
        assert_eq!(
            out.matches(&format!(
                "if ((__x{i}_12345 = Read({i})) is null) {NULL_THROW}"
            ))
            .count(),
            1,
            "{out}"
        );
    }
}

#[test]
fn a_shared_literal_edge_can_return_without_materializing_its_result_phi() {
    let (mut g, mut c, mut names) = graph(&[&[3, 1], &[3, 2], &[4, 5], &[4], &[], &[1]]);
    for b in &mut g.blocks[..4] {
        b.phis.clear();
    }
    // A dynamically declared local is shared by two returns. Incoming
    // constants are typed by the managed return, never by the variable name.
    let p = &mut g.blocks[4].phis[0];
    p.reg = 0;
    let id = p.id;
    let name = format!("__x0_{id}");
    names[id as usize] = name.clone();
    let mut values = EdgeValues::new();
    values.insert((3, id), "false".into());
    values.insert((2, id), "true".into());
    c[2].body = vec!["Work();".into()];
    c[3].body.clear();
    c[4].body.clear();
    c[4].exit = Some(format!("return {name};"));
    let old = original(&g, &c, &names, &values).finish();
    assert!(old.contains("goto L_3;"), "{old}");
    c[4].return_kind = Some(2);
    let out = original(&g, &c, &names, &values).finish();
    assert_eq!(out.matches("return false;").count(), 2, "{out}");
    assert_eq!(out.matches("Work();").count(), 1, "{out}");
    assert!(!out.contains("goto L_3;") && !out.contains("L_3:"), "{out}");
    c[4].return_kind = Some(8);
    assert_eq!(original(&g, &c, &names, &values).finish(), old);
    c[4].return_kind = Some(2);
    c[3].body.push("Touch();".into());
    let out = original(&g, &c, &names, &values).finish();
    assert_eq!(out.matches("Touch();").count(), 1, "{out}");
    assert!(!out.contains("return false;"), "{out}");
}

#[test]
fn simple_loop_header_can_be_a_pretest_but_keeps_edge_copies_and_effects() {
    let (mut g, mut c, v) = graph(&[&[2, 1], &[0], &[3], &[]]);
    c[0].body.clear();
    c[0].condition = Some("!(ready)".into());
    for b in &mut g.blocks {
        b.phis.clear();
    }
    let src = structure(&g, &c, &v);
    assert!(
        src.contains("while (ready)") && src.matches("B1;").count() == 1,
        "{src}"
    );
    c[0].body.push("Refresh();".into());
    let src = structure(&g, &c, &v);
    assert!(
        src.contains("while (true)") && src.contains("Refresh();"),
        "{src}"
    );
    c[0].body.clear();
    g.blocks[2].phis.push(Phi {
        reg: 0,
        id: 2,
        args: vec![(Some(0), 4)],
    });
    let src = structure(&g, &c, &v);
    assert!(
        src.contains("while (true)") && src.contains("p2 = v0;"),
        "{src}"
    );
}
#[test]
fn inverse_of_a_null_pattern_or_boolean_uses_one_test() {
    for (cond, expected) in [
        ("v is not null", "if (v is null)"),
        ("v is null", "if (v is not null)"),
        ("!(__x0_23)", "if (__x0_23)"),
        (
            "!object.ReferenceEquals(x, y)",
            "if (object.ReferenceEquals(x, y))",
        ),
        (
            "!object.ReferenceEquals(x, y) || (a)",
            "if (!(!object.ReferenceEquals(x, y) || (a)))",
        ),
        ("a > b", "if (!(a > b))"),
        ("!(v) && (a)", "if (!(!(v) && (a)))"),
    ] {
        let mut out = String::new();
        Guard {
            cond,
            reverse: true,
        }
        .emit(&mut out, 0, None);
        assert_eq!(out.trim(), expected);
    }
}

#[test]
fn only_embed_closed_property_assignments_on_temporaries() {
    assert!(Writer::embedded(
        "((global::Game.Panel)(object)(__x0_78)).Active = this;"
    ));
    for text in [
        "((global::Panel)(object)(factory())).Active = this;",
        "((global::Panel)(object)(__x0_78)).Active = this; Other();",
        "((global::Panel)(object)(__x0_78)).Active = Get(out var q);",
    ] {
        assert!(!Writer::embedded(text));
    }
}
mod converge;

#[test]
fn short_shared_case_tail_runs_once_after_incoming_copies() {
    let mut table = separated_table().0.blocks[1].switch.take().unwrap();
    table.cases = vec![(2, vec![0]), (6, vec![1, 2]), (3, vec![3]), (4, vec![4])];
    let (mut g, mut code, values) = graph(&[&[6, 1], &[2, 6, 3, 4], &[6], &[5], &[5], &[6], &[]]);
    g.blocks[1].switch = Some(table);
    code[1].switch = Some("selector".into());
    code[5].body = vec!["__result = update(p5);".into()];
    let out = structure(&g, &code, &values);
    let flat = out.split_whitespace().collect::<Vec<_>>().join(" ");
    assert_eq!(out.matches("update(p5)").count(), 2, "{out}");
    for i in [3, 4] {
        assert!(
            flat.contains(&format!(
                "B{i}; p5 = v{i}; __result = update(p5); p6 = v5; break;"
            )),
            "{out}"
        );
    }
    assert!(flat.contains("B2; p6 = v2; break;"), "{out}");
    assert!(!flat.contains("goto "), "{out}");
    code[5].body = vec!["var local = update(p5);".into()];
    assert_eq!(
        structure(&g, &code, &values).matches("update(p5)").count(),
        1
    );
    code[5].body = vec!["__result = update(p5);".into()];
    g.blocks[5].preds.push(0);
    assert_eq!(
        structure(&g, &code, &values).matches("update(p5)").count(),
        1
    );
}
