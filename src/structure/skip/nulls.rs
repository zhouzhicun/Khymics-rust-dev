//! Fold an SSA assignment into its immediately following check. Only
//! include verified sites that still have a shared exit after layout.
//! Work on the winning schedule, after short-circuit edits are known.
use super::*;

#[derive(Default)]
pub(in crate::structure) struct NullChecks {
    guards: Vec<(usize, GuardSite)>,
}
impl NullChecks {
    pub(in crate::structure) fn branch(
        &mut self,
        w: &Writer<'_>,
        start: usize,
        owner: usize,
        depth: u8,
        reverse: bool,
    ) {
        if !w.track_guards {
            return;
        }
        let [yes, no] = w.graph.blocks[owner].edges.as_slice() else {
            return;
        };
        let Some(&target) = w.graph.index.get(if reverse { no } else { yes }) else {
            return;
        };
        let b = &w.graph.blocks[target];
        if w.labels[target] != 0
            && w.codes[target].direct_throw
            && !w.codes[target].class_guard
            && !w.codes[target].metadata_guard
            && w.codes[target].switch.is_none()
            && w.codes[target].condition.is_none()
            && yes != no
            && b.edges.is_empty()
            && bare_null_throw(&w.codes[target], b)
        {
            self.guards.push((
                target,
                GuardSite {
                    start,
                    owner,
                    depth,
                    reverse,
                },
            ));
        }
    }

    pub(in crate::structure) fn fold(self, w: &Writer<'_>, src: &str, plan: &mut Plan) {
        // Coordinates refer to the selected schedule, before the existing
        // short-circuit edits. Never reuse a statement claimed by those edits.
        let edits: Vec<_> = self
            .guards
            .into_iter()
            .filter_map(|(t, site)| {
                let pc = w.graph.blocks[t].start;
                let jump = format!("goto L_{pc:X};");
                check(&w.codes[site.owner], site, &jump, src, plan)
            })
            .collect();
        if !edits.is_empty() {
            plan.edits.extend(edits);
            plan.edits.sort_unstable_by_key(|e| e.0);
            debug_assert!(plan.edits.windows(2).all(|v| v[0].1 <= v[1].0));
        }
    }
}
fn free(plan: &Plan, start: usize, end: usize) -> bool {
    let i = plan.edits.partition_point(|&(_, stop, _, _)| stop <= start);
    plan.edits.get(i).is_none_or(|e| e.0 >= end)
}

fn check(code: &Code, site: GuardSite, jump: &str, src: &str, plan: &Plan) -> Option<Edit> {
    let GuardSite {
        start,
        depth,
        reverse,
        ..
    } = site;
    let depth = depth as usize;
    let cond = code.condition.as_deref()?;
    let (first, assignment, test) = assignment(code, site, src)?;
    let guard = Guard { cond, reverse };
    let mut old = String::new();
    guard.emit(&mut old, depth, Some(jump));
    let rest = src.get(start..)?;
    if !rest.starts_with(&old) {
        old.clear();
        guard.emit(&mut old, depth, None);
        line(&mut old, depth + 1, jump);
        if !rest.starts_with(&old) {
            old.clear();
            guard.emit(&mut old, depth, Some(NULL_THROW));
            if !rest.starts_with(&old) {
                return None;
            }
        }
    }
    let end = start + old.len();
    let mut new = String::new();
    // Only normalize a built-in pattern. Keep dynamic comparisons intact.
    Guard {
        cond: &format!("({assignment}){test}"),
        reverse: reverse && test != " is null",
    }
    .emit(&mut new, depth, Some(NULL_THROW));
    (new.len() <= 121 && free(plan, first, end)).then_some((first, end, new, depth * 4))
}

fn assignment<'a>(code: &'a Code, site: GuardSite, src: &str) -> Option<(usize, &'a str, &'a str)> {
    let stmt = code.body.last()?;
    if !Writer::embedded(stmt) || stmt.len() > 120 {
        return None;
    }
    let assign = stmt.strip_suffix(';')?;
    let (name, rhs) = assign.split_once(" = ")?;
    let (reg, id) = name.strip_prefix("__x")?.split_once('_')?;
    let number = |s: &str| !s.is_empty() && s.bytes().all(|c| c.is_ascii_digit());
    if !number(reg)
        || !number(id)
        || rhs.trim_start().starts_with("ref ")
        || rhs.contains("out var ")
    {
        return None;
    }
    let test = match (site.reverse, code.condition.as_deref()?.strip_prefix(name)?) {
        (false, " is null") | (true, " is not null") => " is null",
        (false, " == 0") => " == 0",
        (true, " != 0") => " != 0",
        _ => return None,
    };
    let mut previous = String::new();
    line(&mut previous, site.depth.into(), stmt);
    let first = site.start.checked_sub(previous.len())?;
    (src.get(first..site.start)? == previous && (first == 0 || src.as_bytes()[first - 1] == b'\n'))
        .then_some((first, assign, test))
}

#[cfg(test)]
mod tests {
    use super::*;

    const SLOT: &str = "__x8_701";
    const JUMP: &str = "goto L_4;";

    #[test]
    fn zero_tests_keep_the_selected_operator_and_negation() {
        for (op, reverse) in [(" == 0", false), (" != 0", true)] {
            let stmt = format!("{SLOT} = Pull();");
            let cond = format!("{SLOT}{op}");
            let mut body = String::new();
            line(&mut body, 1, &stmt);
            let start = body.len();
            Guard {
                cond: &cond,
                reverse,
            }
            .emit(&mut body, 1, Some(JUMP));
            let code = Code {
                body: vec![stmt],
                condition: Some(cond),
                ..Default::default()
            };
            let got = check(
                &code,
                GuardSite {
                    start,
                    owner: 1,
                    depth: 1,
                    reverse,
                },
                JUMP,
                &body,
                &Plan::default(),
            )
            .unwrap();
            let mut expected = String::new();
            Guard {
                cond: &format!("({SLOT} = Pull()){op}"),
                reverse,
            }
            .emit(&mut expected, 1, Some(NULL_THROW));
            assert_eq!(got, (0, body.len(), expected, 4));
        }
    }

    #[test]
    fn keep_the_assignment_before_unrelated_or_reordered_checks() {
        let stmt = format!("{SLOT} = Pull();");
        for (s, c, prefix) in [
            (stmt.as_str(), "__x8_702 is null", ""),
            (stmt.as_str(), "__x8_701 is null", "L_17:\n"),
            (stmt.as_str(), "__x8_701 is null", "    Work();\n"),
            ("__x8_701 = ref value;", "__x8_701 is null", ""),
            ("__x8_701 = Other(out var f);", "__x8_701 is null", ""),
            ("__x8_701 = Run(); Work();", "__x8_701 is null", ""),
            ("__x8_701 = Read(); // comment", "__x8_701 is null", ""),
            ("field = Read();", "field is null", ""),
            ("__x8_701 = Read();", "__x8_701 == null", ""),
        ] {
            let code = Code {
                body: vec![s.into()],
                condition: Some(c.into()),
                ..Default::default()
            };
            let src = format!("    {s}\n{prefix}");
            assert!(
                assignment(
                    &code,
                    GuardSite {
                        start: src.len(),
                        owner: 1,
                        depth: 1,
                        reverse: false
                    },
                    &src
                )
                .is_none(),
                "{src}"
            );
        }
    }

    #[test]
    fn split_guards_respect_prior_edits_and_the_requested_target() {
        let body = format!("    {SLOT} = Pull();\n    if ({SLOT} is null)\n        {JUMP}\n");
        let site = GuardSite {
            start: body.find("    if").unwrap(),
            owner: 1,
            depth: 1,
            reverse: false,
        };
        let code = Code {
            body: vec![format!("{SLOT} = Pull();")],
            condition: Some(format!("{SLOT} is null")),
            ..Default::default()
        };
        let mut plan = Plan::default();
        let result = check(&code, site, JUMP, &body, &plan).unwrap();
        assert_eq!(
            result.2,
            format!("    if (({SLOT} = Pull()) is null) {NULL_THROW}\n")
        );
        assert!(check(&code, site, "goto L_40;", &body, &plan).is_none());
        plan.edits.push((0, site.start, String::new(), 0));
        assert!(check(&code, site, JUMP, &body, &plan).is_none());
    }
}
