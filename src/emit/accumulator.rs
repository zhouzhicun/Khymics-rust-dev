//! A loop-carried Boolean may be lowered to an integer bitwise update.
//! Prove the entire family of header phis at once, including nested loops.
//! Unconverted readers (including x-register views) veto the conversion.
use super::*;
use crate::structure::EdgeValues;
use std::collections::{HashMap, HashSet};

// MVN complements the entire shifted word. Only its low bit can be
// substituted by logical negation, and only before an exclusive AND #1.
// Share the proof between local declaration and expression lowering.
pub(super) fn inversion(g: &Graph, i: usize, input: Id) -> Option<()> {
    let mvn = g.steps.get(i)?;
    let [dst, src] = mvn.ins.operands.as_slice() else {
        return None;
    };
    if mvn.ins.mnemonic != "mvn" || !dst.starts_with('w') || mvn.read(reg(src)?) != Some(input) {
        return None;
    }
    let result = mvn.written(reg(dst)?)?;
    let next = g.steps.get(i + 1)?;
    let [_, a, b] = next.ins.operands.as_slice() else {
        return None;
    };
    (g.uses[result as usize] == 1
        && next.ins.mnemonic == "and"
        && a == dst
        && imm(b) == Some(1)
        && next.read(reg(a)?) == Some(result)
        && next.ins.pc == mvn.ins.pc + 4
        && !g.index.contains_key(&next.ins.pc))
    .then_some(())
}

fn prove(
    g: &Graph,
    values: &values::Values,
    r: Reg,
    root: Id,
    updated: Id,
    at: usize,
) -> Option<(HashSet<Id>, EdgeValues)> {
    if g.steps.len() > 4096 {
        return None;
    }
    let candidates = g
        .blocks
        .iter()
        .flat_map(|b| &b.phis)
        .filter(|p| p.reg == r)
        .map(|p| (p.id, p))
        .collect::<HashMap<_, _>>();
    let mut edges = EdgeValues::new();
    let mut joins = HashSet::new();
    let mut uses = HashMap::from([(root, 1u32)]);
    let mut work = vec![root];
    while let Some(id) = work.pop() {
        if !joins.insert(id) {
            continue;
        }
        let phi = *candidates.get(&id)?;
        if joins.len() > 64
            || phi.args.is_empty()
            || phi.args.len() > 64
            || values.get(id as usize)?.is_empty()
        {
            return None;
        }
        for &(pred, src) in &phi.args {
            let from = g.blocks.get(pred?)?.start;
            if src == updated || candidates.contains_key(&src) {
                *uses.entry(src).or_default() += 1;
                if src != updated {
                    work.push(src);
                }
                continue;
            }
            let init = match values.get(src as usize)?.as_str() {
                "0" => "false",
                "1" => "true",
                _ => return None,
            };
            edges.insert((from, id), init.to_owned());
        }
    }
    if edges.is_empty() || !uses.contains_key(&updated) {
        return None;
    }
    // Check every remaining reader. Only a complement with an exclusive
    // bit-zero consumer is equivalent to Boolean negation.
    let mut terminal = false;
    for (i, s) in g.steps.iter().enumerate().skip(at + 1) {
        if s.read(r) == Some(updated) {
            inversion(g, i, updated)?;
            *uses.get_mut(&updated)? += 1;
            terminal = true;
        }
    }
    (terminal && uses.iter().all(|(&id, &n)| g.uses[id as usize] == n)).then_some((joins, edges))
}

impl Writer<'_> {
    pub(super) fn accumulator_input(&self, s: &Step) -> Option<&'static str> {
        let id = s.written(0)?;
        if self.g.uses[id as usize] != 1 || !self.managed_bools.contains(&id) {
            return None;
        }
        let (at, op) = self
            .g
            .steps
            .iter()
            .enumerate()
            .skip(self.at + 1)
            .take(32)
            .find(|(_, op)| op.read(0) == Some(id))?;
        let [dst, a, b] = op.ins.operands.as_slice() else {
            return None;
        };
        if !matches!(op.ins.mnemonic.as_str(), "orr" | "and" | "eor")
            || !dst.starts_with('w')
            || !(dst == a && b == "w0" || dst == b && a == "w0")
        {
            return None;
        }
        let r = reg(dst)?;
        prove(self.g, &self.values, r, op.read(r)?, op.written(r)?, at)?;
        Some("bool")
    }
    pub(super) fn accumulate(&mut self, s: &Step, r: Reg, c: &mut Code) -> Option<()> {
        let dst = s.written(r)?;
        let [rd, a, b] = s.ins.operands.as_slice() else {
            return None;
        };
        if !rd.starts_with('w') || self.managed_bools.is_empty() {
            return None;
        }
        let value = if rd == a {
            b
        } else if rd == b {
            a
        } else {
            return None;
        };
        let flag = s.read(reg(value)?)?;
        if !self.managed_bools.contains(&self.analysis.root(flag))
            || self.values[flag as usize].is_empty()
        {
            return None;
        }
        let root = s.read(r)?;
        let (joins, edges) = prove(self.g, &self.values, r, root, dst, self.at)?;
        let op = match s.ins.mnemonic.as_str() {
            "orr" => "|",
            "and" => "&",
            "eor" => "^",
            _ => return None,
        };
        let expr = format!("({} {op} {})", self.arg(s, 1), self.arg(s, 2));
        self.managed_bools.extend(joins);
        self.managed_bools.insert(dst);
        self.bool_initializers.extend(edges);
        self.assign_value(s, r, expr, Some("bool"), c);
        Some(())
    }

    pub(super) fn invert_accumulator(&mut self, s: &Step, r: Reg, c: &mut Code) -> Option<()> {
        let src = s.read(reg(s.ins.operands.get(1)?)?)?;
        if !self.managed_bool(src) || self.values[src as usize].is_empty() {
            return None;
        }
        inversion(self.g, self.at, src)?;
        self.assign_bit(s, r, s.written(r)?, format!("!({})", self.arg(s, 1)), c);
        Some(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn logical_not_requires_an_exclusive_unshifted_low_bit() {
        let accepts = |mvn: u32, mask: u32, reader: u32| {
            let code = [mvn, mask, reader, 0xd65f03c0]
                .into_iter()
                .flat_map(u32::to_le_bytes)
                .collect::<Vec<_>>();
            let g = Graph::build(0x4000, &code, |_| 0, 1).unwrap();
            inversion(&g, 0, g.steps[0].read(0).unwrap()).is_some()
        };
        let mvn = 0x2a2003e8; // mvn w8,w0
        let and = 0x12000100; // and w0,w8,#1
        let nop = 0xd503201f;
        assert!(accepts(mvn, and, nop));
        assert!(!accepts(0x2a2007e8, and, nop)); // lsl #1
        assert!(!accepts(0xaa2003e8, and, nop)); // x-register complement
        assert!(!accepts(mvn, 0x12000500, nop)); // and #3
        assert!(!accepts(mvn, 0x12000120, nop)); // unrelated w9
        assert!(!accepts(mvn, and, 0xaa0803e1)); // second reader of x8
    }

    #[test]
    fn masked_word_complement_is_logical_only_for_managed_bits() {
        let emit = |kind: u64| {
            let mut elf = crate::native::tests::example();
            elf[0x480..0x48b].copy_from_slice(b"Example.dll");
            elf[0x688..0x690].copy_from_slice(&(kind << 16).to_le_bytes());
            let input = crate::input::Inputs {
                elf,
                metadata: crate::metadata::tests::fixture(31, 4),
            };
            let mut m = Model::load(&input).unwrap();
            m.md.types[0].generic_container = -1;
            let f = &mut m.md.methods[0];
            f.flags = 0x16;
            f.return_type = 0;
            f.parameters[0].type_index = 0;
            f.generic_container = -1;
            m.addresses[0] = Some(0x4100);
            m.address_map
                .insert(0x4100, crate::model::AddressMethods::Single(0));
            let code = [0x94000040, 0x2a2003e8, 0x12000100, 0xd65f03c0]
                .into_iter()
                .flat_map(u32::to_le_bytes)
                .collect::<Vec<_>>();
            let g = Graph::build(0x4000, &code, |_| 1, 1).unwrap();
            let facts = crate::usage::Facts::default();
            let a = crate::infer::Analysis::new(&g, &m, 0, &facts);
            crate::emit::render(&m, &g, 0, facts, a).unwrap().0
        };
        let predicate = emit(2);
        assert!(
            predicate.contains("bool __x0_") && predicate.contains("return !("),
            "{predicate}"
        );
        assert!(!predicate.contains('~') && !predicate.contains("dynamic "));
        let word = emit(8);
        assert!(
            word.contains('~') && word.contains("& 1") && !word.contains("!("),
            "{word}"
        );
    }

    #[test]
    fn only_closed_bit_recurrences_may_change_representation() {
        let prove_loop = |seed: &str, reader: u32, mask: u32| {
            let bytes = [
                0x2a1f03f6, // mov w22,wzr
                0x2a0002d6, // orr w22,w22,w0
                reader, 0x35ffffc1, // cbnz w1,loop
                0x2a3603e8, // mvn w8,w22
                mask,       // and w8,w8,#1
                0x2a0803e0, 0xd65f03c0,
            ]
            .into_iter()
            .flat_map(u32::to_le_bytes)
            .collect::<Vec<_>>();
            let g = Graph::build(0x4000, &bytes, |_| 0, 1).unwrap();
            let mut values = values::Values::new(&g.uses);
            let root = g.steps[1].read(22).unwrap();
            values[root as usize] = "join".into();
            values[g.steps[0].written(22).unwrap() as usize] = seed.into();
            let (_, edges) = prove(&g, &values, 22, root, g.steps[1].written(22).unwrap(), 1)?;
            edges.get(&(0x4000, root)).cloned()
        };
        let mask = 0x12000108;
        let nop = 0xd503201f;
        assert_eq!(prove_loop("0", nop, mask).as_deref(), Some("false"));
        assert_eq!(prove_loop("1", nop, mask).as_deref(), Some("true"));
        assert_eq!(prove_loop("2", nop, mask), None);
        assert_eq!(prove_loop("0", 0x2a1603e2, mask), None);
        assert_eq!(prove_loop("0", nop, 0x12000508), None);
    }
}
