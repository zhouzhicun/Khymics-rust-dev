//! Name only materialized SSA locals. Keep the internal names stable through
//! structuring, expression proofs and dead declaration removal.
use super::*;
use crate::infer::Access;
use std::collections::{BTreeMap, HashMap, HashSet};

fn stem(raw: &str) -> Option<String> {
    let raw = raw
        .strip_prefix("m_")
        .unwrap_or(raw)
        .trim_start_matches('_');
    let raw = raw
        .strip_prefix('m')
        .filter(|s| s.starts_with(|c: char| c.is_ascii_uppercase()))
        .unwrap_or(raw);
    if !(2..=60).contains(&raw.len())
        || !raw.as_bytes()[0].is_ascii_alphabetic()
        || !raw.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
    {
        return None;
    }
    let mut result = raw.to_owned();
    let caps = raw.bytes().take_while(u8::is_ascii_uppercase).count();
    let n = if caps > 1 && raw.as_bytes().get(caps).is_some_and(u8::is_ascii_lowercase) {
        caps - 1
    } else {
        caps
    };
    result[..n].make_ascii_lowercase();
    if matches!(
        result.as_str(),
        "var"
            | "dynamic"
            | "value"
            | "global"
            | "nameof"
            | "await"
            | "yield"
            | "field"
            | "nint"
            | "nuint"
            | "args"
            | "record"
            | "required"
            | "scoped"
            | "init"
    ) || ident(&result) != result
    {
        result.push_str("Value");
    }
    Some(result)
}

fn call_name(name: &str) -> Option<String> {
    if let Some(s) = name.strip_prefix("get_") {
        return stem(s);
    }
    for prefix in ["Get", "Find", "Create", "Is", "Has", "Can"] {
        if let Some(rest) = name.strip_prefix(prefix)
            && rest.starts_with(|c: char| c.is_ascii_uppercase())
        {
            return stem(if matches!(prefix, "Get" | "Find" | "Create") {
                rest
            } else {
                name
            });
        }
    }
    None
}

impl Writer<'_> {
    pub(super) fn name_locals(&self, source: String, phis: &str) -> String {
        if !self.model.readable_names || (self.decls.is_empty() && phis.is_empty()) {
            return source;
        }
        let mut origins = HashMap::<Id, (Reg, String)>::new();
        for s in &self.g.steps {
            if s.ins.op == Op::Load
                && let Some((bytes, count)) = crate::stack::layout(&s.ins)
            {
                for n in 0..count {
                    let Some(r) = s.ins.operands.get(n).and_then(|o| reg(o)) else {
                        continue;
                    };
                    let Some(id) = s.written(r) else { continue };
                    let Some(access) = self.analysis.access(self.model, s, n, bytes) else {
                        continue;
                    };
                    let label = match access {
                        Access::Length(_) => Some(String::from("length")),
                        Access::Member(_, f) | Access::Nested(_, _, f) | Access::Static(_, f)
                            if f.width == bytes =>
                        {
                            self.model
                                .md
                                .fields
                                .get(f.number)
                                .and_then(|f| stem(&f.name))
                        }
                        _ => None,
                    };
                    if let Some(label) = label {
                        origins.insert(id, (r, label));
                    }
                }
            } else if let Some(mid) = (match s.ins.flow {
                Flow::Call(t) => self
                    .model
                    .unique(t)
                    .or_else(|| self.analysis.calls.get(&s.ins.pc).copied()),
                Flow::CallIndirect => self.analysis.calls.get(&s.ins.pc).copied(),
                _ => None,
            }) && let mask = self.model.return_mask(mid)
                && mask.count_ones() == 1
                && let r = mask.trailing_zeros() as Reg
                && let Some(id) = s.written(r)
                && let Some(label) = call_name(&self.model.md.methods[mid].name)
            {
                origins.insert(id, (r, label));
            }
        }
        // Use the same grounded phi traversal as metadata inference.
        // A backedge through a different X register may preserve the name.
        // Never prefer one field name when two incoming origins disagree.
        let joins: HashMap<_, _> = self
            .g
            .blocks
            .iter()
            .flat_map(|b| &b.phis)
            .map(|p| (p.id, p))
            .collect();
        for p in self.g.blocks.iter().flat_map(|b| &b.phis) {
            if let Some(label) = crate::usage::joined_value(
                p.id,
                &joins,
                |id| self.analysis.root(id),
                |id| origins.get(&id).map(|(_, n)| n.as_str()),
            ) {
                origins.insert(p.id, (p.reg, label.to_owned()));
            }
        }
        let locals: HashSet<_> = self
            .decls
            .lines()
            .chain(phis.lines())
            .filter_map(|line| {
                line.trim_end()
                    .strip_suffix(';')?
                    .split_whitespace()
                    .next_back()
            })
            .collect();
        let hints = origins
            .into_iter()
            .filter_map(|(id, (r, name))| {
                let key = ident_of(r, id);
                locals.contains(key.as_str()).then_some((key, name))
            })
            .collect();
        rewrite(source, hints)
    }
}

// The writer emits ordinary escaped literals and line comments. Reject
// unsupported lexical forms rather than risking a partial substitution.
fn rewrite(source: String, hints: BTreeMap<String, String>) -> String {
    if hints.is_empty() {
        return source;
    }
    let mut reserved = HashSet::new();
    let mut blocked = HashSet::new();
    let mut sites = Vec::new();
    let mut chars = source.char_indices().peekable();
    let mut previous = None;
    let mut in_body = false;
    while let Some((from, c)) = chars.next() {
        match c {
            '{' => in_body = true,
            '/' if chars.next_if(|(_, ch)| *ch == '/').is_some() => {
                chars.find(|(_, ch)| *ch == '\n');
                continue;
            }
            '/' if chars.peek().is_some_and(|(_, ch)| *ch == '*') => return source,
            '"' | '\'' => {
                if matches!(previous, Some('@' | '$')) {
                    return source;
                }
                loop {
                    match chars.next() {
                        Some((_, ch)) if ch == c => break,
                        Some((_, '\\')) => {
                            chars.next();
                        }
                        Some((_, '\n')) | None => return source,
                        _ => {}
                    }
                }
            }
            c if unicode_ident::is_xid_continue(c) => {
                while chars
                    .next_if(|(_, ch)| unicode_ident::is_xid_continue(*ch))
                    .is_some()
                {}
                let end = chars.peek().map_or(source.len(), |v| v.0);
                let word = &source[from..end];
                reserved.insert(word.to_owned());
                if hints.contains_key(word) {
                    // Do not rename the method, constructor, return type, member
                    // initializer or a call that happens to have an SSA-like name.
                    if !in_body
                        || matches!(previous, Some('.' | '@' | ':'))
                        || source[end..].trim_start().starts_with('(')
                        || (matches!(previous, Some('{' | ','))
                            && source[end..].trim_start().starts_with('='))
                    {
                        blocked.insert(word);
                    }
                    sites.push((from, end));
                }
            }
            c if c.is_whitespace() => continue,
            _ => {}
        }
        previous = Some(c);
    }
    let mut replacements = HashMap::new();
    let mut suffixes = HashMap::new();
    let mut result = String::with_capacity(source.len());
    let mut last = 0;
    for (start, end) in sites {
        let key = &source[start..end];
        if blocked.contains(key) {
            continue;
        }
        let name = replacements.entry(key).or_insert_with(|| {
            let base = &hints[key];
            let n = suffixes.entry(base).or_insert(0usize);
            loop {
                *n += 1;
                let candidate = if *n == 1 {
                    base.clone()
                } else {
                    format!("{base}{n}")
                };
                if reserved.insert(candidate.clone()) {
                    break candidate;
                }
            }
        });
        result.push_str(&source[last..start]);
        result.push_str(name);
        last = end;
    }
    result.push_str(&source[last..]);
    result
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn reserve_arguments_and_keep_literal_or_member_names() {
        let s = r#"void F(int speed, int @speed2) {
  int __x0_7;
  int __x1_8;
  __x0_7 = __x1_8 + __x0_70; // __x0_7
  log("__x1_8", '\'');
}"#;
        let hints = BTreeMap::from([
            ("__x0_7".into(), "speed".into()),
            ("__x1_8".into(), "speed".into()),
        ]);
        let renamed = rewrite(s.into(), hints.clone());
        assert!(renamed.contains("speed3 = speed4 + __x0_70; // __x0_7"));
        assert!(renamed.contains("\"__x1_8\""));
        assert_eq!(rewrite(renamed.clone(), hints.clone()), renamed);
        for sample in [
            "int F(){int __x0_7; x.__x0_7 = __x0_7;}",
            "int __x0_7(){int __x0_7; return __x0_7;}",
            "__x0_7(){int __x0_7; Use(__x0_7);}",
            "void F(){int __x0_7; new Data{ __x0_7 = __x0_7 };}",
            "int __x0_7; log($\"{__x0_7}\");",
            "int __x0_7; log(@\"abc\");",
        ] {
            assert_eq!(rewrite(sample.into(), hints.clone()), sample);
        }
    }
    #[test]
    fn managed_origins_avoid_keywords_and_do_not_invent_names_for_unknown_calls() {
        assert_eq!(stem("m_URLParser").as_deref(), Some("urlParser"));
        assert_eq!(stem("_Class").as_deref(), Some("classValue"));
        assert_eq!(call_name("get_Height").as_deref(), Some("height"));
        assert_eq!(call_name("GetComponent").as_deref(), Some("component"));
        assert_eq!(call_name("HasValue").as_deref(), Some("hasValue"));
        assert_eq!(call_name("Getting"), None);
        assert_eq!(stem("<Prop>k__BackingField"), None);
    }
}
