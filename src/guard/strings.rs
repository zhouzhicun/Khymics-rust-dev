//! Clang may merge slot addresses before dereferencing the winner.
//! A verified entry guard publishes the literals on every path to the body.
//! Keep the select and the value definition at their original SSA positions.
use super::*;
use std::collections::{HashMap, HashSet};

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
    fold(g, f, &published, 2);
}

// A published constant address may already have independent loads. Count
// only those which usage analysis has resolved to that exact literal. One
// remaining use may feed a merge, but a copy or an escape must keep the
// original pointer. A single consumer per edge also bounds the walk below.
fn leaves(g: &Graph, f: &Facts, published: &HashSet<u64>) -> HashMap<Id, u32> {
    let mut left: HashMap<_, _> = f
        .literal_slots
        .iter()
        .filter_map(|(&id, address)| {
            (published.contains(address)
                && f.fixed_slot_addresses.contains(&id)
                && f.slots.contains_key(&id)
                && !f.derefs.contains_key(&id))
            .then_some((id, g.uses[id as usize]))
        })
        .collect();
    if left.len() >= 2 && left.values().any(|&uses| uses > 1) {
        for s in &g.steps {
            if let Some((value, base, 0)) = super::class::pointer(s)
                && let Some(count) = left.get_mut(&base)
                && f.derefs.get(&value) == f.slots.get(&base)
            {
                *count -= 1;
            }
        }
    }
    left.retain(|_, count| *count == 1);
    left
}

fn select(g: &Graph, step: &Step) -> Option<(Id, [Id; 2])> {
    let ins = &step.ins;
    if ins.mnemonic != "csel" || ins.condition.is_none() || !ins.operands.first()?.starts_with('x')
    {
        return None;
    }
    let input = |i: usize| {
        let op = ins.operands.get(i)?;
        op.starts_with('x').then_some(())?;
        step.read(reg(op)?)
    };
    let pair = [input(1)?, input(2)?];
    (pair[0] != pair[1]).then_some((single_use(g, step)?, pair))
}

// Enumerate acyclic choices in definition order. A phi must be grounded on
// every incoming edge. Keep the phi, its edge copies and each condition in
// place. Only their representation changes from slot pointers to strings.
fn fold(g: &Graph, f: &mut Facts, published: &HashSet<u64>, first: usize) {
    let leaves = leaves(g, f, published);
    if leaves.len() < 2 {
        return;
    }
    let mut choices: HashMap<Id, (usize, usize, Vec<Id>)> = HashMap::new();
    let mut pending = Vec::new();
    for (i, block) in g.blocks.iter().enumerate().skip(first) {
        for p in &block.phis {
            if p.reg < 31
                && g.uses[p.id as usize] == 1
                && p.args.len() >= 2
                && p.args.iter().all(|&(pred, id)| {
                    pred.is_some_and(|b| b >= first && b < i)
                        && (leaves.contains_key(&id) || choices.contains_key(&id))
                })
            {
                choices.insert(
                    p.id,
                    (
                        i,
                        block.ops.start,
                        p.args.iter().map(|&(_, id)| id).collect(),
                    ),
                );
            }
        }
        let mut start = block.ops.start;
        for at in block.ops.clone() {
            let s = &g.steps[at];
            if let Some((out, pair)) = select(g, s)
                && pair
                    .iter()
                    .all(|id| leaves.contains_key(id) || choices.contains_key(id))
            {
                choices.insert(out, (i, at + 1, pair.to_vec()));
            } else if let Some((value, base, 0)) = super::class::pointer(s)
                && let Some(&(owner, origin, _)) = choices.get(&base)
                && owner == i
                && origin >= start
                && at - origin < 12
                && g.uses[value as usize] > 0
            {
                // Distinct trees cannot share an input. A merged pointer
                // must end at a full-width private load, never at a store.
                pending.push(base);
                while let Some(id) = pending.pop() {
                    if let Some((_, _, args)) = choices.remove(&id) {
                        pending.extend(args);
                    } else {
                        let literal = f.slots.remove(&id).unwrap();
                        f.derefs.insert(id, literal);
                    }
                }
                f.selected_strings.insert(value);
            }
            if s.ins.flow != Flow::Next || s.written(MEM).is_some() {
                start = at + 1;
            }
        }
    }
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
        fold(&g, &mut f, &HashSet::from([72, 80]), 0);
        !f.selected_strings.is_empty()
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

    fn merged(yes: u32, no: u32, effect: u32, read: u32, publish: bool) -> bool {
        // CBZ W0,else / LDR X8,[X1] / B join / LDR X8,[X2].
        let bytes = [0x34000060, yes, 0x14000002, no, effect, read, 0xd65f03c0]
            .into_iter()
            .flat_map(u32::to_le_bytes)
            .collect::<Vec<_>>();
        let g = Graph::build(0x1000, &bytes, |_| 1, 1).unwrap();
        let mut f = Facts::default();
        for (i, va) in [(1, 72), (3, 80)] {
            if g.steps[i].ins.mnemonic == "ldr" {
                let id = g.steps[i].written(8).unwrap();
                f.fixed_slot_addresses.insert(id);
                f.literal_slots.insert(id, va);
                f.slots.insert(id, format!("s{va}"));
            }
        }
        let slots = f.slots.clone();
        let mut published = HashSet::from([72]);
        if publish {
            published.insert(80);
        }
        fold(&g, &mut f, &published, 0);
        if f.selected_strings.is_empty() {
            assert_eq!(slots, f.slots);
            assert!(f.derefs.is_empty());
            return false;
        }
        assert_eq!(slots, f.derefs);
        assert_eq!(
            f.selected_strings,
            HashSet::from([g.steps[5].written(0).unwrap()])
        );
        true
    }
    #[test]
    fn all_incoming_slots_must_be_published_and_the_phi_must_not_escape() {
        let (yes, no, nop, load) = (0xf9400028, 0xf9400048, 0xd503201f, 0xf9400100);
        assert!(merged(yes, no, nop, load, true));
        assert!(!merged(yes, no, nop, load, false));
        assert!(!merged(yes, 0xaa0203e8, nop, load, true)); // normal pointer
        assert!(!merged(yes, no, 0xaa0803e4, load, true)); // shared phi
        assert!(!merged(yes, no, 0xf9000081, load, true)); // memory effect
        assert!(!merged(yes, no, nop, load + 0x400, true)); // offset
        assert!(!merged(yes, no, nop, 0xb9400100, true)); // narrow
    }
    #[test]
    fn shared_address_requires_an_independently_resolved_full_load() {
        let bytes = [0xf9400125_u32, 0x9a8a0129, 0xf9400120, 0xd65f03c0]
            .into_iter()
            .flat_map(u32::to_le_bytes)
            .collect::<Vec<_>>();
        let g = Graph::build(0x1000, &bytes, |_| 1, 1).unwrap();
        for direct in [None, Some("other"), Some("s9")] {
            let mut f = Facts::default();
            for id in [9, 10] {
                f.fixed_slot_addresses.insert(id);
                f.literal_slots.insert(id, 8 * u64::from(id));
                f.slots.insert(id, format!("s{id}"));
            }
            if let Some(s) = direct {
                f.derefs.insert(g.steps[0].written(5).unwrap(), s.into());
            }
            fold(&g, &mut f, &HashSet::from([72, 80]), 0);
            assert_eq!(f.selected_strings.len(), usize::from(direct == Some("s9")));
        }
    }
}
