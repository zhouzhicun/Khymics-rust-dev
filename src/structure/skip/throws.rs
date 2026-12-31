//! Resolve remaining runtime traps after short-circuit edits. Work on
//! one scheduled region at a time, before any exception wrapper. A
//! shared handler is never inferred from matching exception names.
use super::*;

#[derive(Default)]
pub(in crate::structure) struct Throws(HashMap<u64, Target>);

#[derive(Default)]
struct Target {
    statement: String,
    jumps: Vec<usize>,
    label: Option<(usize, usize)>,
    ambiguous: bool,
}

// A scheduled fallthrough can be the last path to a throw. Drop its
// statement only behind a complete, outer, unconditional exit.
fn closed(line: &str) -> bool {
    line.strip_prefix("    ").is_some_and(|s| {
        s.ends_with(';')
            && (s == "return;"
                || s.starts_with("return ")
                || s.starts_with("throw ")
                || s.starts_with("goto L_"))
    })
}

impl Throws {
    pub(in crate::structure) fn label(&mut self, w: &Writer<'_>, index: usize) {
        let c = &w.codes[index];
        if c.direct_throw
            && c.body.is_empty()
            && let Some(stmt) = &c.exit
            && matches!(
                stmt.as_str(),
                NULL_THROW
                    | RANGE_THROW
                    | ARRAY_THROW
                    | "throw new System.ArrayTypeMismatchException();"
            )
        {
            self.0.insert(
                w.graph.blocks[index].start,
                Target {
                    statement: stmt.clone(),
                    ..Default::default()
                },
            );
        }
    }

    pub(super) fn expand(mut self, src: String) -> String {
        if self.0.is_empty() {
            return src;
        }
        let mut previous = "";
        let mut start = 0;
        for line in src.split('\n') {
            if let Some(hex) = line.strip_prefix("L_").and_then(|s| s.strip_suffix(':'))
                && let Ok(pc) = u64::from_str_radix(hex, 16)
                && let Some(t) = self.0.get_mut(&pc)
            {
                let following = start + line.len() + 1;
                let expected = format!("    {}\n", t.statement);
                if t.label.is_some()
                    || !src
                        .get(following..)
                        .is_some_and(|s| s.starts_with(&expected))
                {
                    t.ambiguous = true;
                } else {
                    let end = if closed(previous) {
                        following + expected.len()
                    } else {
                        following
                    };
                    t.label = Some((start, end));
                }
            }
            // A preceding fold may have combined two checks. Only replace
            // complete generated transfers to the verified block address.
            for (pos, _) in line.match_indices("goto L_") {
                let tail = &line[pos + 7..];
                let Some((hex, rest)) = tail.split_once(';') else {
                    continue;
                };
                let Ok(pc) = u64::from_str_radix(hex, 16) else {
                    continue;
                };
                let Some(t) = self.0.get_mut(&pc) else {
                    continue;
                };
                let before = line[..pos].trim_start();
                if !rest.is_empty()
                    || !(before.is_empty()
                        || before.starts_with("if (")
                            && before.ends_with(") ")
                            && !before.contains("//"))
                {
                    t.ambiguous = true;
                } else {
                    t.jumps.push(start + pos);
                }
            }
            start += line.len() + 1;
            previous = line;
        }
        let mut edits = Vec::new();
        for (pc, t) in &self.0 {
            let Some((start, end)) = t.label else {
                continue;
            };
            if t.ambiguous {
                continue;
            }
            let jump = format!("goto L_{pc:X};");
            if t.jumps.iter().any(|&j| !src[j..].starts_with(&jump)) {
                continue;
            }
            edits.push((start, end, ""));
            edits.extend(
                t.jumps
                    .iter()
                    .map(|&j| (j, j + jump.len(), t.statement.as_str())),
            );
        }
        if edits.is_empty() {
            return src;
        }
        edits.sort_unstable_by_key(|e| e.0);
        let mut out = String::with_capacity(src.len() + 32 * edits.len());
        let mut at = 0;
        for (start, end, replace) in edits {
            out.push_str(&src[at..start]);
            out.push_str(replace);
            at = end;
        }
        out.push_str(&src[at..]);
        out
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    fn run(s: &str) -> String {
        let t = Target {
            statement: NULL_THROW.into(),
            ..Default::default()
        };
        Throws(HashMap::from([(0x1008, t)])).expand(s.into())
    }
    #[test]
    fn retain_fallthrough_and_edge_copies() {
        let s = format!(
            "    if (Read()) goto L_1008;\n    x = Copy();\n    goto L_1008;\nL_1008:\n    {NULL_THROW}\n"
        );
        assert_eq!(
            run(&s),
            format!("    if (Read()) {NULL_THROW}\n    x = Copy();\n    {NULL_THROW}\n")
        );
        let s = format!("    if (Read()) goto L_1008;\n    Other();\nL_1008:\n    {NULL_THROW}\n");
        assert_eq!(
            run(&s),
            format!("    if (Read()) {NULL_THROW}\n    Other();\n    {NULL_THROW}\n")
        );
    }
    #[test]
    fn reject_unexpected_label_contents_or_reference_forms() {
        let s = format!("    if (a) goto L_1008;\n    return;\nL_1008:\n    {NULL_THROW}\n");
        for bad in [
            s.replace("    throw", "    Work();\n    throw"),
            s.replace("1008", "1004"),
            s.replace("if (a)", "// if (a)"),
            s.replace("    return;", "    Log(\"goto L_1008;\");"),
        ] {
            assert_eq!(run(&bad), bad);
        }
    }
}
