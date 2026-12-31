//! Resolve shared returns and runtime traps after short-circuit edits. Work on
//! one scheduled region at a time, before any exception wrapper. A
//! shared handler is never inferred from matching exception names.
use super::*;

#[derive(Default)]
pub(in crate::structure) struct Exits(HashMap<u64, Target>);

#[derive(Default)]
struct Target {
    statement: String,
    original: Option<String>,
    jumps: Vec<usize>,
    label: Option<(usize, usize, String)>,
    ambiguous: bool,
}

// A jump can target a private constant edge of an already inlined
// return. The destination phi has a single use at RET, and all operands
// are known at this exact edge. Never move a load, call or conversion.
fn literal_return(w: &Writer<'_>, index: usize) -> Option<Target> {
    let b = &w.graph.blocks[index];
    let c = &w.codes[index];
    let [next] = b.edges.as_slice() else {
        return None;
    };
    let &join = w.graph.index.get(next)?;
    let block = &w.graph.blocks[join];
    let tail = &w.codes[join];
    let kind = tail.return_kind?;
    if !w.inline[join]
        || !c.body.is_empty()
        || c.exit.is_some()
        || c.condition.is_some()
        || c.switch.is_some()
        || c.metadata_guard
        || c.class_guard
        || !tail.body.is_empty()
        || !block.edges.is_empty()
        || tail.metadata_guard
        || tail.class_guard
        || tail.condition.is_some()
        || tail.switch.is_some()
    {
        return None;
    }
    let mut phis = block.phis.iter().filter(|p| p.reg != crate::graph::MEM);
    let phi = phis.next()?;
    let name = &w.values[phi.id as usize];
    let ret = tail.exit.as_deref()?;
    if phi.reg != 0
        || phis.next().is_some()
        || name != &format!("__x0_{}", phi.id)
        || ret != format!("return {name};")
    {
        return None;
    }
    let copy = w.assignment(index, join);
    let value = copy
        .strip_prefix(name)?
        .strip_prefix(" = ")?
        .strip_suffix(";\n")?;
    let exact = match kind {
        2 => matches!(value, "false" | "true"),
        8 => {
            crate::named::is_named(kind, value)
                || value.parse::<i32>().is_ok_and(|n| n.to_string() == value)
        }
        0x0e | 0x12 | 0x1c | 0x1d => value == "null",
        _ => false,
    };
    exact.then(|| Target {
        statement: format!("return {value};"),
        original: Some(format!("    {copy}    {ret}\n")),
        ..Default::default()
    })
}

// A scheduled fallthrough can be the last path to an exit. Drop its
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

impl Exits {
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
        } else if let Some(t) = literal_return(w, index) {
            self.0.insert(w.graph.blocks[index].start, t);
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
                let expected = t
                    .original
                    .take()
                    .unwrap_or_else(|| format!("    {}\n", t.statement));
                if t.label.is_some()
                    || !src
                        .get(following..)
                        .is_some_and(|s| s.starts_with(&expected))
                {
                    t.ambiguous = true;
                } else {
                    let keep = if closed(previous) {
                        String::new()
                    } else {
                        format!("    {}\n", t.statement)
                    };
                    t.label = Some((start, following + expected.len(), keep));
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
            let Some((start, end, ref keep)) = t.label else {
                continue;
            };
            if t.ambiguous {
                continue;
            }
            let jump = format!("goto L_{pc:X};");
            if t.jumps.iter().any(|&j| !src[j..].starts_with(&jump)) {
                continue;
            }
            edits.push((start, end, keep.as_str()));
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
        Exits(HashMap::from([(0x1008, t)])).expand(s.into())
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
