//! A protected value-producing call can return a default on an exception.
//! Keep the guard and argument evaluation outside each protected statement.
//! Never use the normal result of the call on the exceptional edge.
use super::{
    Detached, ExceptionGraph, Flow, Graph, Wrapper, assigned_on_entry, destination, frame, whole,
};
use crate::{
    emit::{Code, Writer, ident_of},
    graph::{Id, V0},
};

// Clang may share the constant assignment with a normal early return,
// or put the constant on a detached path and branch to the epilogue.
fn fallback(
    mut pc: u64,
    kind: u8,
    restore: &[u32],
    word: impl Fn(u64) -> Option<u32>,
) -> Option<String> {
    let advance = |pc: &mut u64| -> Option<u32> {
        let mut w = word(*pc)?;
        if let Some(to) = destination(*pc, w, false) {
            *pc = to;
            w = word(*pc)?;
        }
        *pc = pc.checked_add(4)?;
        Some(w)
    };
    let w = advance(&mut pc)?;
    let result = match (w, kind) {
        (0x1e2703e0, 12) => "0.0F".to_owned(),
        (0x9e6703e0, 13) => "0.0D".to_owned(),
        _ => whole::constant(w, kind, false)?,
    };
    let mut first = advance(&mut pc)?;
    if kind == 2 && first == 0x12000000 {
        first = word(pc)?;
        pc += 4;
    }
    if restore.first() != Some(&first) {
        return None;
    }
    for w in &restore[1..] {
        if word(pc)? != *w {
            return None;
        }
        pc += 4;
    }
    (word(pc)? == super::RET).then_some(result)
}

// The protected block replaces a preserved FP register only on success.
// On failure the register retains its incoming value, even if that value
// is signed zero or a NaN. Require the preceding guard to carry that very
// SSA definition to the same join as the normal call.
fn retained(g: &Graph, block: usize, call: usize, pc: u64, saved: u32, branch: u32) -> Option<Id> {
    let b = g.blocks.get(block)?;
    let [pred] = b.preds.as_slice() else {
        return None;
    };
    let [join] = b.edges.as_slice() else {
        return None;
    };
    let p = g.blocks.get(*pred)?;
    if p.edges != [*join, b.start] || destination(pc, branch, false)? != *join {
        return None;
    }
    let [copy, go] = g.steps.get(call + 1..b.ops.end)? else {
        return None;
    };
    let f = copy.ins.word & 31;
    if !(8..=15).contains(&f) || copy.ins.word != 0x4ea01c00 | f || go.ins.flow != Flow::Jump(*join)
    {
        return None;
    }
    let lane = V0 + f as u8;
    let first = g.steps.first()?.ins.word;
    let pair = 0xa90103e0 | (g.steps.get(2)?.ins.word & super::PAIR);
    if first != 0xfc1e0fe0 | f
        || g.steps.get(1)?.ins.word != 0xf90007fe
        || g.steps.get(2)?.ins.word != pair
        || super::saved(pair)? & (1 << saved) == 0
    {
        return None;
    }
    let tail = &g.blocks[*g.index.get(join)?];
    if g.steps
        .get(3..tail.ops.start)?
        .iter()
        .any(|s| s.read(crate::graph::SP).is_some() || s.written(crate::graph::SP).is_some())
    {
        return None;
    }
    let transfer = 0x4ea01c00 | f << 16 | f << 5;
    if !g.steps[tail.ops.clone()].iter().map(|s| s.ins.word).eq([
        pair | 0x400000,
        0xf94007fe,
        transfer,
        0xfc4207e0 | f,
        super::RET,
    ]) {
        return None;
    }
    let phi = tail.phis.iter().find(|x| x.reg == lane)?;
    let value = phi.args.iter().find(|(i, _)| *i == Some(*pred))?.1;
    if b.phis.iter().any(|x| x.reg == lane)
        || g.steps[b.ops.start..=call]
            .iter()
            .any(|s| s.written(lane).is_some())
    {
        return None;
    }
    Some(value)
}

impl Writer<'_> {
    pub(in crate::emit) fn fallback_catch(
        &self,
        bytes: &[u8],
        eh: &ExceptionGraph,
        codes: &mut [Code],
    ) -> Option<()> {
        let ExceptionGraph::Decoded { edges, sites, .. } = eh else {
            return None;
        };
        let g = self.g;
        let m = self.model;
        let method = &m.md.methods[self.id];
        let ret = m.info(method.return_type as u32)?;
        if method.name.starts_with('.')
            || ret.by_ref
            || !matches!(ret.kind, 2 | 8 | 9 | 12 | 13)
            || method
                .parameters
                .iter()
                .any(|p| !assigned_on_entry(m.info(p.type_index as u32)))
        {
            return None;
        }
        let d = eh.shared_dispatch()?;
        let code = Detached::new(g.steps.first()?.ins.pc, bytes, g);
        let wrapper = Wrapper {
            model: m,
            code: &code,
            sites,
        };
        let a = wrapper.accepted(&d, &sites[edges.first()?.site].actions, |_| None)?;
        if d.writes & !(0x3ffff | 1 << a.saved) != 0 || wrapper.site(a.pc)?.landing_pad.is_some() {
            return None;
        }
        wrapper.call(a.pc, "__cxa_end_catch")?;
        let p = a.pc + 4;
        let word = |pc| {
            code.word(pc).or_else(|| {
                g.steps
                    .binary_search_by_key(&pc, |s| s.ins.pc)
                    .ok()
                    .map(|j| g.steps[j].ins.word)
            })
        };
        let mut protected = vec![];
        let mut covered = std::collections::HashSet::new();
        for edge in edges {
            let call = g
                .steps
                .binary_search_by_key(&edge.call, |s| s.ins.pc)
                .ok()?;
            let i = g.blocks.partition_point(|b| b.ops.end <= call);
            let Flow::Call(target) = g.steps[call].ins.flow else {
                return None;
            };
            let func = &m.md.methods[m.unique(target)?];
            let t = m.info(func.return_type as u32)?;
            let r = if matches!(t.kind, 12 | 13) { V0 } else { 0 };
            let id = g.steps[call].written(r)?;
            let [line] = codes[i].body.as_slice() else {
                return None;
            };
            let lhs = ident_of(r, id);
            let expr = line
                .strip_prefix(&format!("{lhs} = "))?
                .strip_suffix(");")?;
            let (name, args) = expr.split_once('(')?;
            if t.by_ref
                || !matches!(t.kind, 2 | 8 | 9 | 12 | 13)
                || func.flags & 0x17 != 0x16
                || func.generic_container >= 0
                || !name.ends_with(&format!(".{}", func.name))
                || !name
                    .bytes()
                    .all(|b| b.is_ascii_alphanumeric() || b"_:.".contains(&b))
                || !simple(args)
                || self.lookup.skip.get(i).copied().unwrap_or(false)
                || !covered.insert(i)
            {
                return None;
            }
            protected.push((i, call));
        }
        let result = if let Some((n, mask)) = frame(&g.steps) {
            if mask & 1 << a.saved == 0
                || g.steps[n..g.steps.len() - n - 1].iter().any(|s| {
                    s.read(crate::graph::SP).is_some() || s.written(crate::graph::SP).is_some()
                })
            {
                return None;
            }
            let restore: Vec<_> = g.steps[g.steps.len() - 1 - n..g.steps.len() - 1]
                .iter()
                .map(|s| s.ins.word)
                .collect();
            fallback(p, ret.kind, &restore, word)?
        } else {
            let [(i, call)] = protected.as_slice() else {
                return None;
            };
            if ret.kind != 12 {
                return None;
            }
            let id = retained(g, *i, *call, p, a.saved, word(p)?)?;
            let label = &self.values[id as usize];
            if *label != ident_of(V0 + ((g.steps[*call + 1].ins.word & 31) as u8), id) {
                return None;
            }
            label.clone()
        };
        let header = if a.object {
            "catch"
        } else {
            "catch (global::System.Exception)"
        };
        for (i, _) in protected {
            let c = &mut codes[i];
            c.body = vec![
                "try".into(),
                "{".into(),
                format!("    {}", c.body[0]),
                "}".into(),
                header.into(),
                "{".into(),
                format!("    return {result};"),
                "}".into(),
            ];
        }
        Some(())
    }
}

fn simple(s: &str) -> bool {
    if let Some(literal) = s.strip_prefix('"').and_then(|v| v.strip_suffix('"')) {
        return !literal.contains(['"', '\\']);
    }
    s.is_empty()
        || s.split(", ")
            .all(|a| !a.is_empty() && a.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_'))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn constant_requires_matching_result_type_and_exact_restore() {
        const POP: u32 = 0xa8c14ffe;
        const RET: u32 = super::super::RET;
        let read = |kind, words: &[u32]| {
            fallback(0x1000, kind, &[POP], |pc| {
                words.get(pc.checked_sub(0x1000)? as usize / 4).copied()
            })
        };
        // The first branch may share the default with a normal return.
        let default = [0x14000002, 0x52800020, 0x2a1f03e0, 0x12000000, POP, RET];
        assert_eq!(read(2, &default).as_deref(), Some("false"));
        // The second may skip unrelated code and join the restore.
        let fp = [0x1e2703e0, 0x14000002, 0x94000020, POP, RET];
        assert_eq!(read(12, &fp).as_deref(), Some("0.0F"));
        assert_eq!(read(13, &fp), None);
        assert_eq!(read(13, &[0x9e6703e0, POP, RET]).as_deref(), Some("0.0D"));
        assert_eq!(
            read(9, &[0x12800000, POP, RET]).as_deref(),
            Some("uint.MaxValue")
        );
        assert_eq!(read(8, &[0x12800000, POP, RET]).as_deref(), Some("-1"));
        for (i, word) in [
            (0, 0x14000000), // self-loop
            (0, 0x94000002), // call, not branch
            (2, 0x52800040), // not bool
            (3, 0x12000400), // wrong mask
            (4, POP ^ 1),    // wrong saved pair
            (5, 0xd61f0000), // indirect exit
        ] {
            let mut bad = default;
            bad[i] = word;
            assert_eq!(read(2, &bad), None, "changed word {i} to {word:x}");
        }
        assert_eq!(read(2, &default[..5]), None);
    }

    #[test]
    fn exceptional_join_reads_only_the_pre_call_definition() {
        // Save D8/LR and X20/X19. A guard skips the call. The normal edge
        // overwrites V8 with the result; the handler branches to the join.
        let words = [
            0xfc1e0fe8_u32,
            0xf90007fe,
            0xa9014ff4,
            0x1e2703e8,
            0x340000a1,
            0xd503201f,
            0x94000040,
            0x4ea01c08,
            0x14000001,
            0xa9414ff4,
            0xf94007fe,
            0x4ea81d00,
            0xfc4207e8,
            0xd65f03c0,
        ];
        let check = |words: &[u32], saved, branch| {
            let bytes: Vec<_> = words.iter().flat_map(|w| w.to_le_bytes()).collect();
            let g = Graph::build(0x1000, &bytes, |_| 0, 1 << V0).unwrap();
            retained(&g, g.index[&0x1014], 6, 0x1020, saved, branch)
                .map(|id| Some(id) == g.steps[3].written(V0 + 8))
        };
        assert_eq!(check(&words, 19, 0x14000001), Some(true));
        assert_eq!(check(&words, 21, 0x14000001), None);
        assert_eq!(check(&words, 19, 0x14000002), None);
        for (i, word) in [
            (0, 0xfc1e0fe9),  // saves a different FP register
            (5, 0x1e2e1008),  // clobbers the saved guard value before the call
            (7, 0x4ea11c28),  // takes the normal result from V1
            (11, 0x4ea91d20), // returns V9
            (12, 0xfc4107e8), // restores the wrong frame size
        ] {
            let mut bad = words;
            bad[i] = word;
            assert_eq!(check(&bad, 19, 0x14000001), None, "changed word {i}");
        }
    }

    #[test]
    fn guard_does_not_move_effectful_arguments_under_the_catch() {
        for arg in ["", "flag, value", "42", "\"plain text\""] {
            assert!(simple(arg));
        }
        for arg in [
            "Read()",
            "other.Value",
            "array[i]",
            "x++",
            "(string)v",
            "\"a\", \"b\"",
        ] {
            assert!(!simple(arg));
        }
    }
}
