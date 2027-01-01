//! Condition codes describe a particular SSA definition of NZCV. A later
//! register write cannot change the operands of an earlier comparison.
use super::*;
use crate::arm64::Condition::{self, *};

#[derive(Clone, Copy)]
enum Rule {
    Sub,
    Add,
    And,
    Float,
}

pub(super) enum Source {
    Flags(Predicate),
    Boolean(Condition),
}

pub(super) struct Predicate {
    rule: Rule,
    wide: bool,
    a: String,
    b: String,
}

fn relation(a: &str, b: &str, symbol: &str, negate: bool) -> String {
    let expr = format!("{} {symbol} {}", guarded(a), guarded(b));
    if negate { format!("!({expr})") } else { expr }
}

impl Predicate {
    // FCMP gives 1000, 0110, 0010, 0011 for less, equal, greater and
    // unordered. A negated ordered predicate includes the unordered case.
    fn floating(&self, cc: Condition) -> String {
        let (a, b) = (&self.a, &self.b);
        let (op, negate) = match cc {
            Eq => ("==", false),
            Ne => ("!=", false),
            Mi | Lo => ("<", false),
            Ls => ("<=", false),
            Ge => (">=", false),
            Gt => (">", false),
            Pl | Hs => ("<", true),
            Hi => ("<=", true),
            Lt => (">=", true),
            Le => (">", true),
            Vs | Vc => {
                let ty = if self.wide { "double" } else { "float" };
                let mut test = format!("{ty}.IsNaN({a})");
                if a != b && !matches!(b.as_str(), "0.0" | "0.0F" | "0") {
                    let _ = write!(test, " || {ty}.IsNaN({b})");
                }
                return if cc == Vc {
                    format!("!({test})")
                } else {
                    format!("({test})")
                };
            }
            Al | Nv => return "true".into(),
        };
        relation(a, b, op, negate)
    }
    fn mask(&self, cc: Condition) -> String {
        // AND(S) and TST set N and Z from the truncated result and
        // clear C and V. In particular, HS is never a signed comparison.
        let op = match cc {
            Eq => "==",
            Ne => "!=",
            Mi | Lt => "<",
            Pl | Ge => ">=",
            Gt => ">",
            Le => "<=",
            Hs | Hi | Vs => return "false".into(),
            Lo | Ls | Vc | Al | Nv => return "true".into(),
        };
        let ty = if self.wide { "long" } else { "int" };
        let b = if imm(&self.b).is_some_and(|n| (0..=i32::MAX as i64).contains(&n)) {
            self.b.clone()
        } else {
            format!("({ty})({})", self.b)
        };
        format!("unchecked(({ty})({}) & {b}) {op} 0", self.a)
    }
    fn arithmetic(&self, cc: Condition) -> String {
        let (a, b) = (&self.a, &self.b);
        let signed = if self.wide { "long" } else { "int" };
        let unsigned = if self.wide { "ulong" } else { "uint" };
        let sub = matches!(self.rule, Rule::Sub);
        let symbol = match cc {
            Eq => "==",
            Ne => "!=",
            Ge | Hs => ">=",
            Gt | Hi => ">",
            Le | Ls => "<=",
            Lt | Lo => "<",
            Pl | Vc => ">=",
            Mi | Vs => "<",
            Al | Nv => return "true".into(),
        };
        if sub {
            match cc {
                Hs | Lo | Hi | Ls => {
                    return format!(
                        "({unsigned}){} {symbol} ({unsigned}){}",
                        guarded(a),
                        guarded(b)
                    );
                }
                Eq | Ne | Ge | Gt | Le | Lt => return relation(a, b, symbol, false),
                _ => {}
            }
        }
        // Sign tests inspect the wrapped difference, unlike GE and LT.
        // Sign overflow depends on both input signs and the result sign.
        let x = format!("({signed})({a})");
        let y = format!("({signed})({b})");
        let op = if sub { "-" } else { "+" };
        match cc {
            Eq | Ne | Mi | Pl => format!("unchecked({x} {op} {y}) {symbol} 0"),
            Vs | Vc => {
                let complement = if sub { "" } else { "~" };
                format!("unchecked({complement}({x} ^ {y}) & ({x} ^ ({x} {op} {y}))) {symbol} 0")
            }
            // In two's complement ~b = -1-b. These comparisons work
            // even for the most negative operand, which cannot be negated.
            Hs | Lo | Hi | Ls | Ge | Lt | Gt | Le => {
                let cast = if matches!(cc, Hs | Lo | Hi | Ls) {
                    unsigned
                } else {
                    signed
                };
                let positive = matches!(cc, Hs | Hi | Ge | Gt);
                let rel = if positive { ">" } else { "<=" };
                let test = format!("unchecked(({cast})({a}) {rel} ~({cast})({b}))");
                match cc {
                    Hi | Gt => format!("({test} && unchecked({x} + {y}) != 0)"),
                    Ls | Le => format!("({test} || unchecked({x} + {y}) == 0)"),
                    _ => test,
                }
            }
            Al | Nv => "true".into(),
        }
    }
    fn test(&self, cc: Condition) -> String {
        match self.rule {
            Rule::Sub | Rule::Add => self.arithmetic(cc),
            Rule::And => self.mask(cc),
            Rule::Float => self.floating(cc),
        }
    }
}

impl Writer<'_> {
    pub(super) fn branch(&self, s: &Step) -> String {
        if let Some(cc) = s.ins.condition
            && let Some(id) = s.read(FLAGS)
            && let Some(p) = self.comparisons.get(&id)
        {
            return match p {
                Source::Flags(p) => p.test(cc),
                Source::Boolean(same) if *same == cc => self.values[id as usize].clone(),
                Source::Boolean(inverse) => {
                    debug_assert_eq!(*inverse as u8 ^ 1, cc as u8);
                    format!("!({})", self.values[id as usize])
                }
            };
        }
        let cc = s.ins.condition.map_or("unknown", Condition::name);
        format!("Native.Test({}, \"{cc}\")", self.get(s, FLAGS))
    }
    // Only replace the bundle itself if *every* use is the same
    // predicate or its exact complement. A carry, a phi, or a distant
    // consumer outside this bounded lookahead keeps the physical NZCV.
    pub(super) fn common_test(&self, at: usize, id: Id) -> Option<Condition> {
        let mut remaining = self.g.uses[id as usize];
        let mut first = None;
        for next in self.g.steps[at + 1..].iter().take(24) {
            if next.read(FLAGS) != Some(id) {
                continue;
            }
            if !matches!(next.ins.flow, Flow::Conditional(_))
                && !matches!(
                    next.ins.mnemonic.as_str(),
                    "cset"
                        | "csetm"
                        | "csel"
                        | "fcsel"
                        | "csinc"
                        | "csneg"
                        | "csinv"
                        | "cinc"
                        | "cneg"
                        | "cinv"
                )
            {
                return None;
            }
            let cc = next.ins.condition?;
            if cc as u8 >= 14 || *first.get_or_insert(cc) as u8 >> 1 != cc as u8 >> 1 {
                return None;
            }
            remaining = remaining.checked_sub(1)?;
            if remaining == 0 {
                return first;
            }
        }
        None
    }
    fn boolean_flags(&mut self, s: &Step, id: Id, cc: Condition, expr: String, c: &mut Code) {
        self.comparisons.insert(id, Source::Boolean(cc));
        self.assign(s, FLAGS, expr, false, c);
    }

    // If the incoming condition fails, a conditional compare writes the
    // literal NZCV nibble. Evaluate it with the consumer's condition,
    // not the condition guarding the compare.
    pub(super) fn conditional_compare(&mut self, s: &Step, c: &mut Code) -> Option<()> {
        let id = s.written(FLAGS)?;
        let cc = self.common_test(self.at, id)?;
        let prev = s.read(FLAGS)?;
        let Source::Flags(before) = self.comparisons.get(&prev)? else {
            return None;
        };
        let gate = before.test(s.ins.condition?);
        let [lhs, _, literal, _] = s.ins.operands.as_slice() else {
            return None;
        };
        let fallback = u8::try_from(imm(literal)?).ok().filter(|v| *v < 16)?;
        let fp = matches!(s.ins.mnemonic.as_str(), "fccmp" | "fccmpe");
        let (a, b) = (self.arg(s, 0), self.arg(s, 1));
        let p = if fp && lhs.starts_with(['s', 'd']) {
            Predicate {
                rule: Rule::Float,
                wide: lhs.starts_with('d'),
                a,
                b,
            }
        } else if !fp {
            let wide = lhs.starts_with('x');
            let ty = if wide { "long" } else { "int" };
            // Force signed width even when a preceding operation left
            // an unsigned or a wider dynamic value in the local.
            let narrow = |n, x| {
                self.flag_value(s, n, x)
                    .map(|v| format!("unchecked(({ty})({v}))"))
            };
            Predicate {
                rule: if s.ins.mnemonic == "ccmp" {
                    Rule::Sub
                } else {
                    Rule::Add
                },
                wide,
                a: narrow(0, a)?,
                b: narrow(1, b)?,
            }
        } else {
            return None;
        };
        let rhs = p.test(cc);
        let expr = if cc.test(fallback) {
            format!("(!({gate}) || ({rhs}))")
        } else {
            format!("(({gate}) && ({rhs}))")
        };
        self.boolean_flags(s, id, cc, expr, c);
        Some(())
    }
    fn flag_value(&self, s: &Step, n: usize, value: String) -> Option<String> {
        let Some(id) = reg(s.ins.operands.get(n)?).and_then(|r| s.read(r)) else {
            return Some(value);
        };
        let root = self.analysis.root(id);
        let info = self
            .analysis
            .ty(id)
            .or_else(|| *self.argument_types.get(root as usize)?)
            .and_then(|ty| self.model.info(ty as u32));
        if self.managed_bools.contains(&root) || info.is_some_and(|t| t.kind == 2 && !t.by_ref) {
            return Some(format!("({value} ? 1 : 0)"));
        }
        if self.analysis.inferred_vector(id)
            || info.is_some_and(|t| t.by_ref || crate::infer::reference(self.model, t))
        {
            return None;
        }
        Some(self.compare_value(s, n, value))
    }
    // A dynamic managed result retains its declared enum. Project only
    // this comparison operand to the width read by the instruction. X MOV
    // aliases are complete copies. Never infer the upper half of a W result.
    pub(super) fn enum_comparison(&self, s: &Step, value: &str) -> Option<String> {
        if self.enum_results.is_empty() {
            return None;
        }
        let [src, rhs] = s.ins.operands.as_slice() else {
            return None;
        };
        let kind = *self
            .enum_results
            .get(&self.analysis.root(s.read(reg(src)?)?))?;
        let wide = src.starts_with('x');
        if wide && kind < 10 {
            return None;
        }
        let truncated = !wide && kind >= 10;
        match s.ins.mnemonic.as_str() {
            // Zero implicitly converts to a C# enum. Unsigned backing
            // types still need the register sign for signed predicates.
            "cmp" if imm(rhs)? != 0 || truncated || matches!(kind, 9 | 11) => {}
            "cbz" | "cbnz" if truncated => {}
            _ => return None,
        }
        // The enum and the comparison have the same signed representation
        // only in these two cases. All other casts must wrap in checked code.
        let cast = if wide { "long" } else { "int" };
        if matches!((wide, kind), (false, 8) | (true, 10)) {
            Some(format!("({cast})({value})"))
        } else {
            Some(format!("unchecked(({cast})({value}))"))
        }
    }

    pub(super) fn record_condition(&mut self, s: &Step, n: usize, c: &mut Code) {
        let Some(id) = s.written(FLAGS).filter(|id| self.g.uses[*id as usize] != 0) else {
            return;
        };
        let op = s.ins.mnemonic.as_str();
        let a = self.arg(s, n);
        let b = self.shifted(s, n + 1);
        // Avoid building and retaining a fallback call for each compare /
        // branch pair. Conservatively keep it for non-predicate consumers.
        let direct = self.common_test(self.at, id);
        // BICS discards all bits set in the right operand. On two
        // canonical predicates only bit zero is observable. Both sides
        // retain their original eager evaluation order.
        if op == "bics"
            && let Some(cc @ (Eq | Ne)) = direct
            && let Some(x) = reg(&s.ins.operands[n]).and_then(|r| s.read(r))
            && let Some(y) = reg(&s.ins.operands[n + 1]).and_then(|r| s.read(r))
            && self.managed_bool(y)
            && let Some(left) = self
                .bool_masks
                .get(&x)
                .or_else(|| self.managed_bool(x).then_some(&a))
        {
            let value = format!("(({left}) & !({b}))");
            let test = if cc == Eq { format!("!{value}") } else { value };
            self.boolean_flags(s, id, cc, test, c);
            return;
        }
        // CMP Xn,#0 compares both fields of a packed integer input.
        // A W-width compare selects only the first member in arg().
        if self.projection.is_some()
            && let Some(cc @ (Eq | Ne)) = direct
            && op == "cmp"
            && let [src, rhs] = s.ins.operands.as_slice()
            && src.starts_with('x')
            && imm(rhs) == Some(0)
            && let Some(r) = reg(src)
            && let Some(lo) = self.integer_input(s, r, false)
            && let Some(hi) = self.integer_input(s, r, true)
        {
            let test = if cc == Eq {
                format!("({lo} == 0 && {hi} == 0)")
            } else {
                format!("({lo} != 0 || {hi} != 0)")
            };
            self.boolean_flags(s, id, cc, test, c);
            return;
        }
        // Canonical Boolean inputs are exactly zero or one. Preserve
        // the full flags for other masks, order comparisons or carry tests.
        if let Some(cc @ (Eq | Ne)) = direct
            && matches!(op, "cmp" | "tst")
            && let [lhs, rhs] = s.ins.operands.as_slice()
            && ((op == "cmp" && imm(rhs) == Some(0)) || (op == "tst" && imm(rhs) == Some(1)))
            && let Some(input) = reg(lhs).and_then(|r| s.read(r))
            && self.managed_bool(input)
        {
            let test = if cc == Eq { format!("!({a})") } else { a };
            self.boolean_flags(s, id, cc, test, c);
            return;
        }
        // CMP Xn, #0 tests the address itself. An integer comparison on
        // a dynamic reference can invoke a user-defined operator instead.
        if let Some(cc @ (Eq | Ne)) = direct
            && op == "cmp"
            && s.ins.word >> 31 != 0
            && let [lhs, rhs] = s.ins.operands.as_slice()
            && lhs.starts_with('x')
            && (imm(rhs) == Some(0) || rhs == "xzr")
            && let Some(input) = reg(lhs).and_then(|r| s.read(r))
            && (self.analysis.inferred_vector(input)
                || self
                    .analysis
                    .ty(input)
                    .or_else(|| {
                        self.argument_types
                            .get(self.analysis.root(input) as usize)
                            .copied()
                            .flatten()
                    })
                    .and_then(|ty| self.model.info(ty as u32))
                    .is_some_and(|t| crate::infer::reference(self.model, t)))
        {
            let test = format!(
                "{} is {}null",
                guarded(&a),
                if cc == Eq { "" } else { "not " }
            );
            self.boolean_flags(s, id, cc, test, c);
            return;
        }
        // Comparing object pointers must not dispatch a user-defined ==
        // operator. Delegate equality in a CompareExchange retry loop, for
        // example, can succeed for distinct objects with identical targets.
        if let Some(cc @ (Eq | Ne)) = direct
            && matches!(op, "cmp" | "subs")
            && s.ins.operands.len() == n + 2
            && s.ins.operands[n..].iter().all(|arg| {
                arg.starts_with('x')
                    && reg(arg).and_then(|r| s.read(r)).is_some_and(|id| {
                        self.analysis.inferred_vector(id)
                            || self
                                .analysis
                                .ty(id)
                                .and_then(|ty| self.model.info(ty as u32))
                                .is_some_and(|t| crate::infer::reference(self.model, t))
                    })
            })
        {
            let typed = s.ins.operands[n..].iter().zip([&a, &b]).all(|(arg, text)| {
                reg(arg).and_then(|r| s.read(r)).is_some_and(|id| {
                    self.atomic_types.contains_key(&id) && self.values[id as usize] == *text
                })
            });
            let test = if typed {
                format!("object.ReferenceEquals({a}, {b})")
            } else {
                format!("object.ReferenceEquals((object)({a}), (object)({b}))")
            };
            self.boolean_flags(
                s,
                id,
                cc,
                if cc == Ne { format!("!{test}") } else { test },
                c,
            );
            return;
        }
        if let Some(cc @ (Eq | Ne)) = direct
            && op == "tst"
            && n == 0
            && s.ins.operands.len() == 2
            && imm(&s.ins.operands[1]) == Some(255)
            && !self.parts.is_empty()
            && let Some(test) = self.low_byte_bool(s)
        {
            self.boolean_flags(
                s,
                id,
                cc,
                if cc == Eq { format!("!({test})") } else { test },
                c,
            );
            return;
        }
        let raw = direct
            .is_none()
            .then(|| format!("Native.Flags(\"{op}\", {a}, {b})"));
        let wide = s.ins.word >> 31 != 0;
        let pred = match op {
            "fcmp" | "fcmpe" if s.ins.operands[n].starts_with(['d', 's']) => Some(Predicate {
                rule: Rule::Float,
                wide: s.ins.operands[n].starts_with('d'),
                a,
                b,
            }),
            "cmp" | "subs" => Some(Predicate {
                rule: Rule::Sub,
                wide,
                a: self
                    .enum_comparison(s, &a)
                    .unwrap_or_else(|| self.compare_value(s, n, a)),
                b: self.compare_value(s, n + 1, b),
            }),
            "bics" => self
                .flag_value(s, n, a)
                .zip(self.flag_value(s, n + 1, b))
                .map(|(a, b)| {
                    let ty = if wide { "long" } else { "int" };
                    Predicate {
                        rule: Rule::And,
                        wide,
                        a,
                        b: format!("~({ty})({b})"),
                    }
                }),
            "tst" | "ands" | "cmn" | "adds" if s.ins.operands.len() == n + 2 => self
                .flag_value(s, n, a)
                .zip(self.flag_value(s, n + 1, b))
                .map(|(a, b)| Predicate {
                    rule: if matches!(op, "tst" | "ands") {
                        Rule::And
                    } else {
                        Rule::Add
                    },
                    wide,
                    a,
                    b,
                }),
            _ => None,
        };
        if let (Some(cc), Some(pred)) = (direct, &pred) {
            self.boolean_flags(s, id, cc, pred.test(cc), c);
            return;
        }
        let raw = raw.unwrap_or_else(|| {
            format!(
                "Native.Flags(\"{op}\", {}, {})",
                self.arg(s, n),
                self.shifted(s, n + 1)
            )
        });
        if let Some(pred) = pred
            && (self.g.uses[id as usize] == 1
                || raw.len() <= 128 && !pred.a.contains("Native.") && !pred.b.contains("Native."))
        {
            self.comparisons.insert(id, Source::Flags(pred));
            self.values[id as usize] = raw;
            return;
        }
        self.assign(s, FLAGS, raw, false, c);
    }
}
