//! A D load from two adjacent Singles is a pair of lanes only if every
//! subsequent use agrees. The plan is bounded to a straight-line window.
//! Capture both fields at the load, including when a later store aliases it.
use super::*;

const VECTOR: &str = "global::System.Numerics.Vector2";

fn lane(name: &str) -> bool {
    name.ends_with(".s[0]") || name.ends_with(".s[1]")
}

enum PairOp {
    Reverse,
    Broadcast,
    Binary(char),
}

// The proof and the emitter must agree on both source shapes.
fn operation(s: &Step) -> Option<PairOp> {
    let [dst, x, rest @ ..] = s.ins.operands.as_slice() else {
        return None;
    };
    if !dst.ends_with(".2s") {
        return None;
    }
    let op = s.ins.mnemonic.as_str();
    match (op, rest) {
        ("rev64", []) if x.ends_with(".2s") => Some(PairOp::Reverse),
        ("dup", []) if lane(x) => Some(PairOp::Broadcast),
        (_, [y]) if x.ends_with(".2s") && (y.ends_with(".2s") || op == "fmul" && lane(y)) => {
            Some(PairOp::Binary(match op {
                "fadd" => '+',
                "fsub" => '-',
                "fmul" => '*',
                "fdiv" => '/',
                _ => return None,
            }))
        }
        _ => None,
    }
}

struct Live {
    id: Id,
    left: u32,
    // An unrelated D load serving only scalar consumers is not a pair.
    vector: bool,
}

impl Writer<'_> {
    pub(in crate::emit) fn float_word_op(&self, s: &Step) -> Option<String> {
        let a = self.arg(s, 1);
        Some(match operation(s)? {
            PairOp::Reverse => format!("new {VECTOR}({a}.Y, {a}.X)"),
            PairOp::Broadcast => format!("new {VECTOR}({a})"),
            PairOp::Binary(sign) => format!("({a} {sign} {})", self.arg(s, 2)),
        })
    }

    fn two_fields(&self, s: &Step, n: usize, span: &Span) -> Option<[String; 2]> {
        let mem = s.ins.memory.as_ref()?;
        if mem.writeback
            || mem.post_index
            || mem.index.is_some()
            || span.root != 0
            || self.model.md.methods[self.id].flags & 16 != 0
            || !s.ins.operands.get(n)?.starts_with('d')
            || !matches!(
                s.ins.mnemonic.as_str(),
                "ldr" | "ldur" | "ldp" | "str" | "stur" | "stp"
            )
            || self.stack.get(&s.ins.pc).is_some()
        {
            return None;
        }
        let (names, kinds) = self.copy_members(span, s.ins.op == Op::Store)?;
        if kinds != [copy::Piece::Primitive(12), copy::Piece::Primitive(12)] {
            return None;
        }
        names.try_into().ok()
    }

    fn scalar_or_store(&self, s: &Step, r: Reg) -> Option<()> {
        let ins = &s.ins;
        let args = &ins.operands;
        let op = ins.mnemonic.as_str();
        if ins.op == Op::Store {
            let (bytes, count) = crate::stack::layout(ins)?;
            let mut matched = false;
            for n in 0..count {
                let name = args.get(n)?;
                if reg(name) != Some(r) {
                    continue;
                }
                matched = true;
                if bytes == 8 {
                    let span = self.analysis.span(self.model, s, n, 8)?;
                    self.two_fields(s, n, &span)?;
                } else if bytes == 4 && name.starts_with('s') {
                    let (_, ty) = self.managed_access(s, n, bytes)?;
                    if self.model.info(ty as u32)?.kind != 12 {
                        return None;
                    }
                } else {
                    return None;
                }
            }
            return matched.then_some(());
        }
        if !args.first()?.starts_with('s') {
            return None;
        }
        if op == "dup" {
            return lane(args.get(1)?).then_some(());
        }
        (scalar::float_inputs(op)
            && !args
                .iter()
                .any(|a| reg(a) == Some(r) && !a.starts_with('s')))
        .then_some(())
    }

    // Track a closed set of D loads, vector results and their scalar or
    // packed consumers. Any phi, escape, opaque instruction or wider use
    // leaves the original bit representation in place.
    fn float_word_plan(&self, first: Id) -> Option<Vec<Id>> {
        let mut live = Vec::<Live>::new();
        let tracked = |id: Id, vector| {
            let left = self.g.uses[id as usize];
            (left > 0 && !self.consumed.contains(&id)).then_some(Live { id, left, vector })
        };
        for (delta, s) in self.g.steps[self.at..].iter().take(20).enumerate() {
            let ins = &s.ins;
            if ins.flow != Flow::Next || delta != 0 && self.g.index.contains_key(&ins.pc) {
                return None;
            }
            if ins.op == Op::Load && ins.operands.first()?.starts_with('d') {
                let (8, count) = crate::stack::layout(ins)? else {
                    return None;
                };
                for n in 0..count {
                    let span = self.analysis.span(self.model, s, n, 8)?;
                    self.two_fields(s, n, &span)?;
                    live.push(tracked(s.written(reg(ins.operands.get(n)?)?)?, false)?);
                }
                continue;
            }
            let pair = ins.operands.first().is_some_and(|a| a.ends_with(".2s"));
            let mut used = false;
            for &(r, id) in &s.inputs {
                let Some(v) = live.iter_mut().find(|e| e.id == id) else {
                    continue;
                };
                v.left = v.left.checked_sub(1)?;
                used = true;
                if pair
                    || self
                        .scalar_sum(s)
                        .is_some_and(|p| p.bits == 32 && p.src + V0 == r)
                {
                    v.vector = true;
                } else {
                    self.scalar_or_store(s, r)?;
                }
            }
            if used && pair {
                operation(s)?;
                for src in &ins.operands[1..] {
                    let id = s.read(reg(src)?)?;
                    if !live.iter().any(|e| e.id == id) {
                        return None;
                    }
                }
                live.push(tracked(s.written(reg(ins.operands.first()?)?)?, true)?);
            }
            if used && live.iter().all(|e| e.left == 0) {
                return (live.iter().all(|e| e.vector) && live.iter().any(|e| e.id == first))
                    .then(|| live.into_iter().map(|e| e.id).collect());
            }
        }
        None
    }

    pub(super) fn float_word(
        &mut self,
        s: &Step,
        n: usize,
        span: &Span,
        c: &mut Code,
    ) -> Option<()> {
        let r = reg(s.ins.operands.get(n)?)?;
        let [x, y] = self.two_fields(s, n, span)?;
        if s.ins.op == Op::Load {
            let id = s.written(r)?;
            if !self.float_pairs.contains(&id) {
                let ids = self.float_word_plan(id)?;
                self.float_pairs.extend(ids);
            }
            self.assign(s, r, format!("new {VECTOR}({x}, {y})"), true, c);
        } else {
            let id = s.read(r)?;
            if !self.float_pairs.contains(&id) {
                return None;
            }
            let source = self.get(s, r);
            c.body
                .push(format!("({x}, {y}) = ({source}.X, {source}.Y);"));
        }
        Some(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn sample(words: &[u32], kind: u8, offset: u32, readonly: bool) -> String {
        let mut elf = crate::native::tests::example();
        elf[0x480..0x48b].copy_from_slice(b"Example.dll");
        let flags = u64::from(kind) << 16 | if readonly { 0x20 } else { 0 };
        for (addr, val) in [
            (0x680, 0u64),
            (0x688, 0x120000),
            (0x698, 0x0c0000),
            (0x6a0, 0),
            (0x6a8, flags),
            (0x6f0, 16 | (u64::from(offset) << 32)),
            (0x6f8, 24 | (28 << 32)),
        ] {
            elf[addr..addr + 8].copy_from_slice(&val.to_le_bytes());
        }
        let input = crate::input::Inputs {
            elf,
            metadata: crate::metadata::tests::fixture(31, 4),
        };
        let mut m = Model::load(&input).unwrap();
        let d = &mut m.md.types[0];
        d.byval_type = 0;
        d.field_count = 4;
        m.md.fields = ["a", "b", "c", "d"]
            .into_iter()
            .map(|name| crate::metadata::FieldDef {
                name: name.into(),
                type_index: if name == "b" { 2 } else { 1 },
                ..m.md.fields[0].clone()
            })
            .collect();
        m.md.methods[0].parameters.clear();
        m.md.methods[0].return_type = 1;
        let data = words
            .iter()
            .flat_map(|i| i.to_le_bytes())
            .collect::<Vec<_>>();
        recover_body(&m, 0, 64, false, (0x4000, &data))
            .unwrap()
            .source
    }

    #[test]
    fn pairwise_sum_honors_width_and_reads_the_snapshot_before_overwrite() {
        let mut words = [0x6d410001, 0x2e21dc00, 0x7e30d800, 0xd65f03c0];
        let text = sample(&words, 12, 20, false);
        assert!(
            text.contains(".X + ") && text.contains(".Y)") && !text.contains("Native."),
            "{text}"
        );
        words[2] = 0x7e70d800;
        assert!(!sample(&words, 12, 20, false).contains("Vector2("));
    }
    #[test]
    fn paired_load_arithmetic_aliasing_store_and_high_lane() {
        // ldp d1,d0,[x0,#16]; fsub v0.2s,v0.2s,v1.2s;
        // str d0,[x0,#16]; dup s0,v0.s[1]; ret
        let words = [0x6d410001, 0x0ea1d400, 0xfd000800, 0x5e0c0400, 0xd65f03c0];
        let text = sample(&words, 12, 20, false);
        assert!(
            !text.contains("Native.")
                && text.contains("Vector2(this.a, this.b)")
                && text.contains("Vector2(this.c, this.d)")
                && text.contains("(this.a, this.b) = (")
                && text.contains(".Y;"),
            "{text}"
        );
        for (k, at, readonly) in [(8, 20, false), (12, 19, false), (12, 20, true)] {
            assert!(!sample(&words, k, at, readonly).contains("Vector2("));
        }
        for (i, w) in [
            (1, 0x4ea1d400), // full Q input
            (1, 0x0ea2d400), // unproven source v2
            (2, 0xfd000c20), // store to another object
            (3, 0x1e604000),
        ] {
            // D scalar, not S
            let mut bad = words;
            bad[i] = w;
            let src = sample(&bad, 12, 20, false);
            assert!(!src.contains("Vector2("), "{src}");
        }
    }
}
