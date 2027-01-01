//! Apply the type of an exclusive consumer to the edge copies, not to
//! the original SSA values. No instructions are moved across branches.
use super::*;
use crate::graph::{Block, Phi};
use crate::structure::EdgeValues;
use std::collections::HashMap;

// The mask emitter converts only these canonical W operations to a
// predicate while preserving a word result for any integer readers.
pub(super) fn bit_reader(s: &Step) -> bool {
    matches!(s.ins.mnemonic.as_str(), "and" | "eor")
        && matches!(s.ins.operands.as_slice(), [dst, src, mask]
            if dst.starts_with('w') && src.starts_with('w') && imm(mask) == Some(1))
}

// Phi arguments are uses too, though they do not appear in steps.
// Count each incoming edge, including repeated values on distinct arms.
// Only narrow a managed source when every outstanding use is accounted
// for by a join with Boolean-compatible consumers.
pub(super) fn joined_reads(g: &Graph, at: usize, id: Id, reg: Reg, mut left: u32) -> bool {
    let start = g.blocks.partition_point(|b| b.ops.start <= at);
    for b in g.blocks.iter().skip(start).take(16) {
        let Some(p) = b.phis.iter().find(|p| p.reg == reg && p.args.len() <= 16) else {
            continue;
        };
        let n = p.args.iter().filter(|&&(_, arg)| arg == id).count() as u32;
        if n != 0 {
            if n > left || !branch_users(g, b, p) {
                return false;
            }
            left -= n;
            if left == 0 {
                return true;
            }
        }
    }
    false
}

fn branch_users(g: &Graph, b: &Block, p: &Phi) -> bool {
    let mut left = g.uses[p.id as usize];
    if left == 0 || left > 16 {
        return false;
    }
    for s in g.steps.iter().skip(b.ops.start).take(64) {
        if s.read(p.reg) != Some(p.id) {
            continue;
        }
        if !(matches!(s.ins.mnemonic.as_str(), "cbz" | "cbnz")
            && s.ins.operands[0].starts_with('w')
            || bit_reader(s))
        {
            return false;
        }
        left -= 1;
        if left == 0 {
            return true;
        }
    }
    false
}

impl Writer<'_> {
    fn bool_join(&self, b: &Block, p: &Phi) -> Option<EdgeValues> {
        let mut typed = false;
        let mut changes = EdgeValues::new();
        for &(pred, id) in &p.args {
            let text = self.values.get(id as usize)?;
            if text.is_empty() {
                return None;
            }
            if self.managed_bool(id) {
                typed = true;
            } else if let Some(expr) = self.bool_masks.get(&id) {
                typed = true;
                changes.insert((self.g.blocks[pred?].start, p.id), expr.clone());
            } else {
                let replacement = match text.as_str() {
                    "0" => "false",
                    "1" => "true",
                    _ => return None,
                };
                changes.insert((self.g.blocks[pred?].start, p.id), replacement.into());
            }
        }
        (typed && branch_users(self.g, b, p)).then_some(changes)
    }

    // A private argument join may select a different enum constant on
    // each path. Dynamic dispatch with boxed integers loses the enum.
    fn enum_join(&self, b: &Block, p: &Phi) -> Option<(String, EdgeValues)> {
        if p.reg >= 8 || self.g.uses[p.id as usize] != 1 {
            return None;
        }
        let s = self.g.steps[b.ops.clone()]
            .iter()
            .find(|s| s.read(p.reg) == Some(p.id))?;
        let Flow::Call(pc) = s.ins.flow else {
            return None;
        };
        let m = self.model;
        let f = &m.md.methods[m.unique(pc)?];
        if f.generic_container != -1 || self.analysis.specialized.contains_key(&s.ins.pc) {
            return None;
        }
        let (_, _, ty) = m.abi_inputs(f).find(|&(r, recv, _)| r == p.reg && !recv)?;
        let t = m.info(ty as u32)?;
        if t.by_ref || t.kind != 0x11 {
            return None;
        }
        let backing = m.info(crate::infer::enum_storage(m, ty)? as u32)?;
        if backing.kind != 8 {
            return None;
        }
        let d = m.md.types.get(t.definition? as usize)?;
        let name = m.public_name(t)?;
        let mut changes = EdgeValues::new();
        for &(pred, id) in &p.args {
            let value = self.values.get(id as usize)?;
            let word = value.parse::<i32>().ok()?;
            if self.constants.bits(id)? != word as u32 as u128 {
                return None;
            }
            let label = field_store::named_variant(m, ty, d, backing.kind, 4, word.into())?;
            changes.insert(
                (self.g.blocks[pred?].start, p.id),
                format!("{name}.{label}"),
            );
        }
        Some((name, changes))
    }

    pub(super) fn discrete_joins(
        &mut self,
        index: usize,
        types: &mut HashMap<Id, String>,
        edges: &mut EdgeValues,
    ) {
        let b = &self.g.blocks[index];
        for p in &b.phis {
            if p.reg >= crate::graph::SP
                || !(2..=16).contains(&p.args.len())
                || p.args.iter().any(|a| a.0.is_none_or(|i| i >= index))
                || self.values[p.id as usize] != ident_of(p.reg, p.id)
            {
                continue;
            }
            if let Some(changes) = self.bool_join(b, p) {
                self.managed_bools.insert(p.id);
                types.insert(p.id, "bool".into());
                edges.extend(changes);
            } else if let Some((name, changes)) = self.enum_join(b, p) {
                types.insert(p.id, name);
                edges.extend(changes);
            }
        }
    }
}

#[test]
fn branch_joins_exclude_integer_consumers_and_backing_word_tests() {
    for (consumer, ok) in [
        (0x35000048, true),  // cbnz w8, +8
        (0x34000048, true),  // cbz w8, +8
        (0xb4000048, false), // cbz x8, +8
        (0x12000100, true),  // and w0, w8, #1
        (0x52000100, true),  // eor w0, w8, #1
        (0x12000500, false), // and w0, w8, #3
        (0x7100051f, false), // cmp w8, #1
        (0x11000500, false), // add w0, w8, #1
    ] {
        let bytes = [
            0x34000061u32,
            0x52800028,
            0x14000002,
            0x52800008,
            consumer,
            0x52800000,
            0xd65f03c0,
        ]
        .into_iter()
        .flat_map(u32::to_le_bytes)
        .collect::<Vec<_>>();
        let mut g = Graph::build(0x1000, &bytes, |_| 0, 0).unwrap();
        let b = g.blocks.iter().find(|b| b.start == 0x1010).unwrap();
        let phi = b.phis.iter().find(|p| p.reg == 8).unwrap();
        assert_eq!(branch_users(&g, b, phi), ok, "{}", g.dump());
        g.uses[phi.id as usize] += 1;
        assert!(!branch_users(&g, b, phi));
    }
}

// CINC reverses the encoded CSINC condition. The assembler's printed
// predicate is also the one used by Writer::branch.
fn increment_arms(op: &str, a: u32, b: u32) -> Option<(u32, u32)> {
    match op {
        "cinc" => Some((a.wrapping_add(1), a)),
        "csinc" => Some((a, b.wrapping_add(1))),
        _ => None,
    }
}

impl Writer<'_> {
    // Keep the condition in place. Only the unique direct consumer can
    // identify the enum, and both alternatives must have a declared name.
    pub(super) fn enum_increment(&self, s: &Step, r: Reg) -> Option<String> {
        if r >= 8 || s.ins.word & 0xffe00c00 != 0x1a800400 {
            return None;
        }
        let id = s.written(r)?;
        if self.g.uses[id as usize] != 1 {
            return None;
        }
        let call = self
            .g
            .steps
            .get(self.at + 1..)?
            .iter()
            .take(16)
            .find(|q| q.read(r) == Some(id))?;
        let Flow::Call(pc) = call.ins.flow else {
            return None;
        };
        let m = self.model;
        let f = m.md.methods.get(m.unique(pc)?)?;
        if m.helpers.contains_key(&pc)
            || self.analysis.specialized.contains_key(&call.ins.pc)
            || f.generic_container != -1
            || m.typedef(f.declaring_type).generic_container != -1
        {
            return None;
        }
        let (_, _, ty) = m.abi_inputs(f).find(|&(p, recv, _)| p == r && !recv)?;
        let t = m.info(ty as u32)?;
        if t.by_ref || t.kind != 0x11 {
            return None;
        }
        let k = m.info(crate::infer::enum_storage(m, ty)? as u32)?.kind;
        if !matches!(k, 8 | 9) {
            return None;
        }
        let bits = |shift: u32| {
            u32::try_from(
                self.constants
                    .bits(s.read(((s.ins.word >> shift) & 31) as Reg)?)?,
            )
            .ok()
        };
        let (yes, no) = increment_arms(&s.ins.mnemonic, bits(5)?, bits(16)?)?;
        let d = m.md.types.get(t.definition? as usize)?;
        let tyname = m.public_name(t)?;
        let label = |word: u32| field_store::named_variant(m, ty, d, k, 4, word.into());
        Some(format!(
            "({} ? {tyname}.{} : {tyname}.{})",
            self.branch(s),
            label(yes)?,
            label(no)?
        ))
    }
}

#[test]
fn conditional_increment_respects_alias_polarity_and_register_width() {
    assert_eq!(increment_arms("cinc", 41, 41), Some((42, 41)));
    assert_eq!(increment_arms("csinc", 17, 41), Some((17, 42)));
    assert_eq!(increment_arms("csinc", 11, u32::MAX), Some((11, 0)));
    assert_eq!(increment_arms("csneg", 11, 7), None);
}
