//! Compact, iterative control-flow structuring. Fall back to labelled edges when
//! ownership of a block or a loop exit cannot be proven locally.
use crate::graph::Graph;
use std::fmt::Write;

#[derive(Default)]
pub(crate) struct Code {
    pub body: Vec<String>,
    pub condition: Option<String>,
    pub exit: Option<String>,
    pub external: Vec<(u64, String)>,
}
fn line(dst: &mut String, depth: usize, text: &str) {
    let _ = writeln!(dst, "{}{text}", "    ".repeat(depth));
}
fn statements(dst: &mut String, depth: usize, code: &Code) {
    for s in &code.body {
        line(dst, depth, s)
    }
    if let Some(s) = &code.exit {
        line(dst, depth, s)
    }
}
fn edge(
    dst: &mut String,
    depth: usize,
    from: usize,
    to: u64,
    context: (&Graph, &[String], &[Code]),
    jump: bool,
) {
    let (g, values, codes) = context;
    let Some(&index) = g.index.get(&to) else {
        let exit = codes[from]
            .external
            .iter()
            .find(|(pc, _)| *pc == to)
            .expect("missing external transfer");
        line(dst, depth, &exit.1);
        return;
    };
    let mut lhs = vec![];
    let mut rhs = vec![];
    for phi in &g.blocks[index].phis {
        if phi.reg == crate::graph::MEM {
            continue;
        }
        let Some((_, arg)) = phi.args.iter().find(|(p, _)| *p == Some(from)) else {
            continue;
        };
        let (left, right) = (&values[phi.id as usize], &values[*arg as usize]);
        if left != right && !left.is_empty() {
            lhs.push(left.as_str());
            rhs.push(right.as_str())
        }
    }
    match lhs.len() {
        0 => {}
        1 => line(dst, depth, &format!("{} = {};", lhs[0], rhs[0])),
        _ => line(
            dst,
            depth,
            &format!("({}) = ({});", lhs.join(", "), rhs.join(", ")),
        ),
    }
    if jump {
        line(dst, depth, &format!("goto L_{to:X};"))
    }
}
pub(crate) fn structure(graph: &Graph, codes: &[Code], values: &[String]) -> String {
    let blocks = &graph.blocks;
    let context = (graph, values, codes);
    let mut parts = vec![];
    let mut i = 0usize;
    while i < blocks.len() {
        let b = &blocks[i];
        let c = &codes[i];
        let mut out = String::new();
        let pc = b.start;
        let next = blocks.get(i + 1).map(|b| b.start);
        let mut advance = 1;
        if let (Some(cond), [taken, fall]) = (&c.condition, b.edges.as_slice()) {
            // Back edge into this very block. Preserve phi assignments on each
            // path, including the final iteration.
            if *taken == pc && Some(*fall) == next {
                line(&mut out, 1, "while (true)");
                line(&mut out, 1, "{");
                statements(&mut out, 2, c);
                line(&mut out, 2, &format!("if (!({cond})) break;"));
                edge(&mut out, 2, i, *taken, context, false);
                line(&mut out, 1, "}");
                edge(&mut out, 1, i, *fall, context, false);
            } else if Some(*fall) == next
                && blocks
                    .get(i + 2)
                    .is_some_and(|arm| arm.start == *taken && arm.preds == [i])
                && blocks[i + 1].preds == [i]
                && blocks[i + 1].edges == blocks[i + 2].edges
                && (blocks[i + 1].edges.is_empty()
                    || blocks
                        .get(i + 3)
                        .is_some_and(|join| blocks[i + 1].edges == [join.start]))
            {
                // Both arms have a single owner. Perform the parallel phi
                // copies on the original incoming edges, before the join.
                statements(&mut out, 1, c);
                line(&mut out, 1, &format!("if ({cond})"));
                for arm in [i + 2, i + 1] {
                    if arm == i + 1 {
                        line(&mut out, 1, "else")
                    }
                    line(&mut out, 1, "{");
                    edge(&mut out, 2, i, blocks[arm].start, context, false);
                    statements(&mut out, 2, &codes[arm]);
                    if let [join] = blocks[arm].edges.as_slice() {
                        edge(&mut out, 2, arm, *join, context, false)
                    }
                    line(&mut out, 1, "}");
                }
                advance = 3;
            } else if Some(*fall) == next
                && blocks[i + 1].preds == [i]
                && blocks.get(i + 2).is_some_and(|s| s.start == *taken)
                && codes[i + 1].condition.is_none()
                && blocks[i + 1].edges.len() <= 1
            {
                // The intervening block has exactly one entry. An outgoing
                // branch other than the join remains a labelled transfer.
                statements(&mut out, 1, c);
                line(&mut out, 1, &format!("if (!({cond}))"));
                line(&mut out, 1, "{");
                edge(&mut out, 2, i, *fall, context, false);
                statements(&mut out, 2, &codes[i + 1]);
                if let [t] = blocks[i + 1].edges.as_slice() {
                    edge(&mut out, 2, i + 1, *t, context, *t != *taken)
                }
                line(&mut out, 1, "}");
                let mut alternate = String::new();
                edge(&mut alternate, 2, i, *taken, context, false);
                if !alternate.is_empty() {
                    line(&mut out, 1, "else");
                    line(&mut out, 1, "{");
                    out.push_str(&alternate);
                    line(&mut out, 1, "}")
                }
                advance = 2;
            } else {
                statements(&mut out, 1, c);
                line(&mut out, 1, &format!("if ({cond})"));
                line(&mut out, 1, "{");
                edge(&mut out, 2, i, *taken, context, true);
                line(&mut out, 1, "}");
                edge(&mut out, 1, i, *fall, context, Some(*fall) != next);
            }
        } else {
            statements(&mut out, 1, c);
            if let [t] = b.edges.as_slice() {
                edge(&mut out, 1, i, *t, context, Some(*t) != next)
            }
        }
        parts.push((pc, out));
        i += advance;
    }
    let labels: std::collections::HashSet<_> = parts
        .iter()
        .flat_map(|(_, s)| s.lines())
        .filter_map(|l| l.trim().strip_prefix("goto L_")?.strip_suffix(';'))
        .filter_map(|hex| u64::from_str_radix(hex, 16).ok())
        .collect();
    let mut result = String::new();
    for (pc, s) in parts {
        if labels.contains(&pc) {
            let _ = writeln!(result, "L_{pc:X}:");
        }
        result.push_str(&s);
    }
    result
}
