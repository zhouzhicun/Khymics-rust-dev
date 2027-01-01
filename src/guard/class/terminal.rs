//! A void method can end with a fast return or an external tail call to
//! the class initializer. Both exits must restore exactly the same frame.
//! Keep the tail call and its epilogue at the original program point.
use super::*;

fn restore(s: &Step) -> bool {
    let Some(m) = s.ins.memory.as_ref() else {
        return false;
    };
    if m.base != "sp" || m.index.is_some() || m.offset < 0 || s.ins.flow != Flow::Next {
        return false;
    }
    let count = match s.ins.mnemonic.as_str() {
        "ldp" => 2,
        "ldr" => 1,
        _ => return false,
    };
    s.ins
        .operands
        .iter()
        .take(count)
        .all(|name| name.starts_with('x') && matches!(reg(name), Some(19..=30)))
        && s.written(MEM).is_none()
}

pub(super) fn prove(
    g: &Graph,
    facts: &Facts,
    offset: i64,
    init: impl Fn(u64) -> bool,
    class: impl Fn(Id) -> Option<i32>,
) -> Option<(usize, usize, Id)> {
    let i = g.blocks.len().checked_sub(3)?;
    let [head, fast, slow] = &g.blocks[i..] else {
        return None;
    };
    let [.., source, flag, test] = &g.steps[head.ops.clone()] else {
        return None;
    };
    let [restore_fast @ .., ret] = &g.steps[fast.ops.clone()] else {
        return None;
    };
    let [restore_slow @ .., call] = &g.steps[slow.ops.clone()] else {
        return None;
    };
    let Flow::Jump(target) = call.ins.flow else {
        return None;
    };
    if head.edges != [slow.start, fast.start]
        || fast.preds != [i]
        || slow.preds != [i]
        || !fast.phis.is_empty()
        || !slow.phis.is_empty()
        || !fast.edges.is_empty()
        || slow.edges != [target]
        || g.index.contains_key(&target)
        || !init(target)
        || ret.ins.word != 0xd65f03c0
        || restore_fast.len() != restore_slow.len()
        || restore_fast
            .iter()
            .zip(restore_slow)
            .any(|(a, b)| a.ins.word != b.ins.word || !restore(a))
    {
        return None;
    }
    let (id, _, _) = pointer(source)?;
    let ty = *facts.classes.get(&id)?;
    let word = flag.ins.word;
    let r = (word & 31) as u8;
    let cond = flag.written(r)?;
    if !facts.class_slots.contains_key(&id)
        || class(id) != Some(ty)
        || source.written(0) != Some(id)
        || call.read(0) != Some(id)
        || g.uses[id as usize] != 2
        || word & 0xffc0_03e0 != 0xb940_0000
        || i64::from((word >> 10) & 4095) * 4 != offset
        || r == 0
        || r == 31
        || flag.read(0) != Some(id)
        || test.ins.word & 0xff00_001f != (0x3400_0000 | u32::from(r))
        || test.ins.flow != Flow::Conditional(slow.start)
        || test.read(r) != Some(cond)
        || g.uses[cond as usize] != 1
    {
        return None;
    }
    Some((i, head.ops.end - 2, id))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn only_fold_private_matching_void_epilogues_and_exact_flag() {
        let ops = [
            0xf9400280, 0xb940e008, 0x34000088, 0xa9414ff4, 0xf84207fe, 0xd65f03c0, 0xa9414ff4,
            0xf84207fe, 0x14000030,
        ];
        let check = |words: &[u32], known: bool, fixed: bool| {
            let bytes = words
                .iter()
                .copied()
                .flat_map(u32::to_le_bytes)
                .collect::<Vec<_>>();
            let g = Graph::build(0, &bytes, |_| 1, 0).unwrap();
            let id = g.steps[0].written(0).unwrap();
            let mut f = Facts::default();
            f.classes.insert(id, 7);
            if fixed {
                f.class_slots.insert(id, 64);
            }
            prove(&g, &f, 224, |_| known, |_| Some(7)).is_some()
        };
        assert!(check(&ops, true, true));
        assert!(!check(&ops, false, true));
        assert!(!check(&ops, true, false));
        for (idx, word) in [
            (1, 0xb940e408), // different displacement
            (1, 0xb940e028), // flag from a different class
            (2, 0x35000088), // reverse condition
            (2, 0x34000089), // stale or unrelated flag
            (6, 0xa94153f4), // different epilogue
            (7, 0xf84207e0), // overwrite argument
            (8, 0x94000030), // not a tail call
        ] {
            let mut altered = ops;
            altered[idx] = word;
            assert!(!check(&altered, true, true), "{idx} {word:x}");
        }
        let mut store = ops;
        store[3] = 0xf90007f4;
        store[6] = store[3];
        assert!(!check(&store, true, true));
    }
}
