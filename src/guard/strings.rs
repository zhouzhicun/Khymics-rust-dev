//! Clang may select two slot addresses before dereferencing the winner.
//! A verified entry guard publishes both literals on all paths to the body.
//! Keep the select and the value definition at their original SSA positions.
use super::*;
use std::collections::HashSet;

pub(crate) fn resolve(g: &Graph, f: &mut Facts) {
    if f.literal_slots.len() < 2 || f.fixed_slot_addresses.is_empty() {
        return;
    }
    let published: HashSet<_> = g.steps[g.blocks[1].ops.clone()]
        .iter()
        .filter(|s| matches!(s.ins.flow, Flow::Call(_)))
        .filter_map(|s| f.literal_slots.get(&s.read(0)?).copied())
        .collect();
    if published.is_empty() {
        return;
    }
    for block in g.blocks.iter().skip(2) {
        let steps = &g.steps[block.ops.clone()];
        for (i, s) in steps.iter().enumerate() {
            if s.ins.mnemonic != "csel" {
                continue;
            }
            let Some((sources, result)) = selection(g, f, &published, s, &steps[i + 1..]) else {
                continue;
            };
            for src in sources {
                // The RELRO loads are private to this select. Never rewrite
                // another use of a slot pointer as a managed string.
                let literal = f.slots.remove(&src).unwrap();
                f.derefs.insert(src, literal);
            }
            f.selected_strings.insert(result);
        }
    }
}

fn selection(
    g: &Graph,
    f: &Facts,
    published: &HashSet<u64>,
    s: &Step,
    rest: &[Step],
) -> Option<([Id; 2], Id)> {
    let arm = |i: usize| {
        let op = s.ins.operands.get(i)?;
        let id = s.read(reg(op)?)?;
        (op.starts_with('x')
            && g.uses[id as usize] == 1
            && f.fixed_slot_addresses.contains(&id)
            && f.slots.contains_key(&id)
            && !f.derefs.contains_key(&id)
            && published.contains(f.literal_slots.get(&id)?))
        .then_some(id)
    };
    let out = single_use(g, s)?;
    let dst = s.ins.operands.first()?;
    if !dst.starts_with('x') || s.ins.condition.is_none() {
        return None;
    }
    let pair = [arm(1)?, arm(2)?];
    if pair[0] == pair[1] {
        return None;
    }
    for load in rest.iter().take(12) {
        if load.read(reg(dst)?) == Some(out) {
            let (value, base, offset) = super::class::pointer(load)?;
            return (out == base && offset == 0 && g.uses[value as usize] > 0)
                .then_some((pair, value));
        }
        if load.ins.flow != Flow::Next || load.written(MEM).is_some() {
            return None;
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;

    // CSEL X9, X9, X10, EQ followed by a non-writing instruction and LDR X1,[X9].
    fn check(select: u32, middle: u32, read: u32, change: impl FnOnce(&mut Facts)) -> bool {
        let bytes = [select, middle, read, 0xaa0103e0, 0xd65f03c0]
            .into_iter()
            .flat_map(u32::to_le_bytes)
            .collect::<Vec<_>>();
        let g = Graph::build(0x1000, &bytes, |_| 1, 1).unwrap();
        let mut f = Facts::default();
        for id in [9, 10] {
            f.fixed_slot_addresses.insert(id);
            f.literal_slots.insert(id, 8 * u64::from(id));
            f.slots.insert(id, "\"a\"".into());
        }
        change(&mut f);
        selection(&g, &f, &HashSet::from([72, 80]), &g.steps[0], &g.steps[1..]).is_some()
    }

    #[test]
    fn select_requires_published_addresses_whole_registers_and_a_private_dereference() {
        let (select, nop, load) = (0x9a8a0129, 0xd503201f, 0xf9400121);
        assert!(check(select, nop, load, |_| {}));
        for (s, m, l) in [
            (select ^ (1 << 31), nop, load), // W9 truncates the pointer
            (select, nop, load ^ (1 << 30)), // LDR W1
            (select, nop, load + 0x400),     // offset
            (select, nop, 0xf8408521),       // post-index
            (select, 0xaa0903e2, load),      // address also copied into x2
            (select, 0xf9000260, load),      // memory changes
            (select, 0xaa0a03e2, load),      // alternate use of one input
        ] {
            assert!(!check(s, m, l, |_| {}), "{s:x} {m:x} {l:x}");
        }
        assert!(!check(select, nop, load, |f| {
            f.fixed_slot_addresses.remove(&9);
        }));
        assert!(!check(select, nop, load, |f| {
            f.literal_slots.insert(9, 88);
        }));
        assert!(!check(select, nop, load, |f| {
            f.literal_slots.remove(&10);
        }));
    }
}
