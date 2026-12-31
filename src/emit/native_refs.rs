//! Count only helper tokens in the C# subset produced by the writer.
//! It emits ordinary quoted strings/chars with escapes and // comments.
//! Keep the historical substring count separately for CSV compatibility.

pub(crate) fn contains(source: &str) -> bool {
    matching(source, |_| true).next().is_some()
}

pub(super) fn inputs(source: &str) -> usize {
    matching(source, |rest| {
        rest.starts_with("Input(")
            || rest.starts_with("After(")
            || rest.starts_with("StructWord(")
            || rest.starts_with("FromWords<")
    })
    .count()
}

fn matching(source: &str, wanted: impl Fn(&str) -> bool) -> impl Iterator<Item = usize> {
    let mut scanned = 0;
    let mut quote = None;
    let mut comment = false;
    source
        .match_indices("Native.")
        .filter_map(move |(at, prefix)| {
            let after = &source[at + prefix.len()..];
            if !wanted(after)
                || !after
                    .as_bytes()
                    .first()
                    .is_some_and(|c| c.is_ascii_alphabetic() || *c == b'_')
                || source[..at]
                    .chars()
                    .next_back()
                    .is_some_and(|c| c == '@' || unicode_ident::is_xid_continue(c))
            {
                return None;
            }
            // Inspect each byte at most once, even for a long expression with
            // many helpers. Earlier lines cannot affect the current token.
            let part = &source[scanned..at];
            let line = if let Some((_, last)) = part.rsplit_once('\n') {
                quote = None;
                comment = false;
                last
            } else {
                part
            };
            scanned = at + prefix.len();
            if !comment {
                let mut bytes = line.bytes().peekable();
                while let Some(c) = bytes.next() {
                    match quote {
                        Some(_) if c == b'\\' => {
                            bytes.next();
                        }
                        Some(q) if q == c => quote = None,
                        None if c == b'"' || c == b'\'' => quote = Some(c),
                        None if c == b'/' && bytes.peek() == Some(&b'/') => {
                            comment = true;
                            break;
                        }
                        _ => {}
                    }
                }
            }
            (!comment && quote.is_none()).then_some(at)
        })
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn only_emitted_helpers_count_as_inputs() {
        let text = r#"return Native.Read("Native.Input(\"x1\") Native.After(", Native.Input("x0")); // Native.Input(
            _ = Native.FromWords<int>(Native.StructWord(a), Native.After(4));
            _ = "Native.Input( Native.Input(" + Native.Input("v1");"#;
        assert_eq!(inputs(text), 5);
        assert_eq!(matching(text, |_| true).count(), 6);
        for line in [
            "MyNative.Input(x)",
            "例Native.After(y)",
            "@Native.Input(z)",
            r#""a\" // Native.Input( b""#,
            "char c = '\\''; // Native.After(",
            "// Native.Read()",
            "Native.",
            "Native. ",
        ] {
            assert!(!contains(line), "{line}");
        }
        assert!(contains("var c = '/'; Native.ldr8(x);"));
        assert!(contains("\"a//\" + Native.Read();"));
    }
}
