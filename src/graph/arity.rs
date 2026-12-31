//! A callee can exclude an argument, never supply one. Work on the
//! caller's remaining speculative inputs only, after signature refinement.
//! No declaration, return type, or clobber set is inferred here.
use super::*;
use crate::{arm64::Op, model::Model};

const BANK: u128 = 0xff | (0xff << V0);
const CANDIDATES: u128 = BANK | (1 << 8);
const RETURN: u128 = 3 | (15 << V0);
const WORDS: usize = 192;
const LEAF_WORDS: usize = 32;

#[derive(Default, Clone, Copy)]
struct Summary {
    reads: u128,
    // May reach a return without a write. Such registers can be handed
    // through to a later use, including an identity return.
    preserved: u128,
}

impl Summary {
    fn mask(self, outputs: u128) -> Option<u128> {
        // X8 might denote a caller-owned result buffer. Keep that whole
        // call untouched. A result passed through without a write still
        // needs its entry register if the caller observes that result.
        if self.reads & bit(8) != 0 {
            return None;
        }
        Some((self.reads | (self.preserved & outputs & RETURN)) & BANK)
    }
}

// AdvSIMD: only instructions that overwrite the architectural destination.
// An element source still reads its whole incoming register for this proof.
// Never treat INS, indexed arithmetic or a fused accumulator as a full kill.
fn vector_accesses(w: u32) -> Option<(u128, u128)> {
    let lane = |r: u32| bit(V0 + (r & 31) as Reg);
    let dst = lane(w);
    let lhs = lane(w >> 5);
    // FP three-same: FADD, FSUB, FMUL, FDIV. Q=0 / sz=1 is reserved.
    if matches!(
        w & 0xbfa0_fc00,
        0x0e20_d400 | 0x0ea0_d400 | 0x2e20_dc00 | 0x2e20_fc00
    ) && w & 0x4040_0000 != 0x0040_0000
    {
        return Some((lhs | lane(w >> 16), dst));
    }
    // DUP (element), including its scalar MOV alias. The least significant
    // set bit in imm5 is the element-size selector. Require S or D.
    let size = ((w >> 16) & 31).trailing_zeros();
    match (w & 0xffe0_fc00, size) {
        (0x0e00_0400, 2) | (0x4e00_0400 | 0x5e00_0400, 2 | 3) => Some((lhs, dst)),
        _ => None,
    }
}

fn accesses(ins: &Instruction) -> Option<(u128, u128)> {
    if ins.op == Op::Vector {
        return vector_accesses(ins.word);
    }
    // MRS Xt, TPIDR_EL0 has no incoming integer or vector operand.
    if ins.word & !31 == 0xd53b_d040 {
        return Some((0, bit((ins.word & 31) as u8)));
    }
    match ins.op {
        Op::Opaque | Op::Atomic | Op::VectorShift | Op::Trap => return None,
        Op::Load | Op::Store
            if !matches!(
                ins.mnemonic.as_str(),
                "ldr"
                    | "ldrb"
                    | "ldrh"
                    | "ldrsw"
                    | "ldrsb"
                    | "ldrsh"
                    | "ldur"
                    | "ldurb"
                    | "ldurh"
                    | "ldursw"
                    | "ldursb"
                    | "ldursh"
                    | "ldp"
                    | "ldpsw"
                    | "ldnp"
                    | "str"
                    | "strb"
                    | "strh"
                    | "stur"
                    | "sturb"
                    | "sturh"
                    | "stp"
                    | "stnp"
            ) || ins.memory.is_none() =>
        {
            return None;
        }
        _ => {}
    }
    // Lane writes are not full definitions of their architectural root.
    if ins.operands.iter().any(|o| o.starts_with(['v', '{'])) {
        return None;
    }
    Some(ins.register_masks())
}

/// Each bit reaching a PC means some path has not overwritten this entry
/// value. Revisit a join when another such path arrives, including loop
/// back-edges. Once every bit was overwritten no subsequent use can add
/// to the answer. Unknown effects before that point abandon the proof.
fn analyze(
    start: u64,
    bytes: &[u8],
    direct: impl FnMut(u64) -> Option<Summary>,
) -> Option<Summary> {
    candidate_inputs(CANDIDATES, start, bytes, direct)
}

fn candidate_inputs(
    candidates: u128,
    start: u64,
    bytes: &[u8],
    direct: impl FnMut(u64) -> Option<Summary>,
) -> Option<Summary> {
    walk_inputs(candidates, start, bytes, false, direct)
}

fn walk_inputs(
    candidates: u128,
    start: u64,
    bytes: &[u8],
    follow_tail: bool,
    mut direct: impl FnMut(u64) -> Option<Summary>,
) -> Option<Summary> {
    if !start.is_multiple_of(4)
        || bytes.is_empty()
        || !bytes.len().is_multiple_of(4)
        || bytes.len() > WORDS * 4
    {
        return None;
    }
    let index = |pc: u64| {
        let delta = usize::try_from(pc.checked_sub(start)?).ok()?;
        (delta < bytes.len() && delta.is_multiple_of(4)).then_some(delta / 4)
    };
    let mut reached = vec![0u128; bytes.len() / 4];
    let mut todo = vec![(0usize, candidates)];
    let mut budget = WORDS * 3;
    let mut summary = Summary::default();
    let mut calls = 8usize;
    let mut exit = false;
    while let Some((i, incoming)) = todo.pop() {
        let mut live = incoming & !reached[i];
        if live == 0 {
            continue;
        }
        budget = budget.checked_sub(1)?;
        reached[i] |= live;
        let pc = start.checked_add((i * 4) as u64)?;
        let ins = decode(u32::from_le_bytes(bytes[i * 4..][..4].try_into().ok()?), pc);
        let (reads, writes) = accesses(&ins)?;
        summary.reads |= reads & live;
        live &= !writes;
        match ins.flow {
            Flow::Call(target) => {
                calls = calls.checked_sub(1)?;
                let nested = direct(target)?;
                summary.reads |= nested.reads & live;
                live &= nested.preserved;
            }
            Flow::Return if ins.mnemonic == "ret" => {
                summary.preserved |= live;
                exit = true;
                continue;
            }
            // A B to another proven entry returns to this frame's caller.
            // Its preserved inputs must therefore reach the outer summary.
            Flow::Jump(dst) if follow_tail && index(dst).is_none() => {
                calls = calls.checked_sub(1)?;
                let nested = direct(dst)?;
                summary.reads |= nested.reads & live;
                summary.preserved |= nested.preserved & live;
                exit = true;
                continue;
            }
            Flow::Jump(dst) | Flow::Conditional(dst) => {
                todo.push((index(dst)?, live));
                if matches!(ins.flow, Flow::Jump(_)) {
                    continue;
                }
            }
            Flow::Next => {}
            _ => return None,
        }
        if live != 0 {
            todo.push((index(pc.checked_add(4)?)?, live))
        } else {
            exit = true;
        }
    }
    exit.then_some(summary)
}

fn body<'a>(m: &Model<'a>, entry: u64, max: usize) -> Option<(u64, &'a [u8])> {
    let read = |pc| {
        let bounds = m.native.function_range(pc)?;
        let len = usize::try_from(bounds.end.checked_sub(pc)?).ok()?;
        if bounds.start != pc || len > max * 4 || !pc.is_multiple_of(4) {
            return None;
        }
        m.native.bytes_at(pc, len)
    };
    let bytes = read(entry)?;
    // A single unconditional B may be the entire frame. Follow it once,
    // only to another exact frame entry. Never chase an import or a BR.
    if let Ok(word) = bytes.try_into()
        && let Flow::Jump(dst) = decode(u32::from_le_bytes(word), entry).flow
    {
        if dst == entry {
            return None;
        }
        return Some((dst, read(dst)?));
    }
    Some((entry, bytes))
}

fn inputs(m: &Model<'_>, target: u64, candidates: u128) -> Option<Summary> {
    let (start, bytes) = body(m, target, WORDS)?;
    candidate_inputs(candidates, start, bytes, |dest| {
        if m.helpers.contains_key(&dest) {
            // Match the caller's established AAPCS64 effects. In
            // particular a register-transparent fence kills no input.
            let effects = m.effects(dest);
            return Some(Summary {
                reads: effects.inputs,
                preserved: !effects.clobbers,
            });
        }
        // At most one level: another unbound BL in this body stops
        // analysis. Preserve registers which any leaf path hands back.
        let (entry, bytes) = body(m, dest, LEAF_WORDS)?;
        analyze(entry, bytes, |_| None)
    })
}

// The helper signature constrains reads. An ABI caller-saved mask by
// itself does not prove an overwrite. Keep a possible through-value
// unless the exact leaf code kills it on every return path.
fn context_helper(mask: u128, declared: u128, code: Option<(u64, &[u8])>) -> Summary {
    let mut s = Summary {
        reads: declared,
        preserved: mask,
    };
    if let Some((start, body)) = code
        && let Some(proven) = candidate_inputs(mask, start, body, |_| None)
    {
        s.reads |= proven.reads;
        s.preserved &= proven.preserved;
    }
    s
}

// A constructor's hidden argument is a single live-in. Follow it through
// a bounded number of exact direct callees, retaining its value after a
// call if any return path preserved it. A long frame can prove an early
// kill, but a live path that leaves the inspected prefix still fails.
fn context_inputs<'a>(
    addr: u64,
    mask: u128,
    frames: &mut usize,
    code: &impl Fn(u64) -> Option<&'a [u8]>,
    helper: &impl Fn(u64) -> Option<Summary>,
) -> Option<Summary> {
    *frames = frames.checked_sub(1)?;
    let bytes = code(addr)?;
    let prefix = &bytes[..bytes.len().min(4 * WORDS)];
    walk_inputs(mask, addr, prefix, true, |target| {
        helper(target).or_else(|| context_inputs(target, mask, frames, code, helper))
    })
}

fn trim(s: &mut Step, mask: u128) -> bool {
    // Native.Call prints positional values. Never shift an occupied later
    // slot left across a hole, even across the integer/SIMD bank boundary.
    let end = s
        .inputs
        .iter()
        .map(|&(r, _)| r)
        .filter(|&r| mask & bit(r) != 0)
        .max();
    let n = s.inputs.len();
    s.inputs
        .retain(|&(r, _)| BANK & bit(r) == 0 || end.is_some_and(|last| r <= last));
    n != s.inputs.len()
}

impl Graph {
    // Some tail-forwarding constructors don't materialize a hidden argument.
    // Absence from the managed signature does not establish its irrelevance.
    pub(crate) fn ignores_context(m: &Model<'_>, addr: u64, reg: Reg) -> bool {
        // Retain the existing direct-base helper ABI contract. New overload
        // and parameterized skip proofs require actual kills instead.
        if (1..8).contains(&reg)
            && let Some(s) = inputs(m, addr, bit(reg))
        {
            return s.reads & bit(reg) == 0;
        }
        Self::unused_context(m, addr, reg)
    }

    pub(crate) fn unused_context(m: &Model<'_>, addr: u64, reg: Reg) -> bool {
        // Stop on each path once this particular hidden argument is killed.
        // Other incoming registers need no proof for this query.
        if !(1..8).contains(&reg) {
            return false;
        }
        let mask = bit(reg);
        let dead = |s: Summary| s.reads & mask == 0;
        let code = |pc| {
            let bounds = m.native.function_range(pc)?;
            let len = usize::try_from(bounds.end.checked_sub(pc)?).ok()?;
            if bounds.start != pc || !len.is_multiple_of(4) {
                return None;
            }
            m.native.bytes_at(pc, len.min(WORDS * 4))
        };
        let helper = |target| {
            m.helpers.get(&target)?;
            let effects = m.effects(target);
            Some(context_helper(
                mask,
                effects.inputs,
                body(m, target, LEAF_WORDS),
            ))
        };
        context_inputs(addr, mask, &mut 8, &code, &helper).is_some_and(dead)
    }
    pub(crate) fn limit_unknown_inputs(&mut self, m: &Model<'_>, unresolved: &[usize]) {
        let mut cache = HashMap::new();
        let mut changed = false;
        for &i in unresolved {
            let s = &mut self.steps[i];
            let Flow::Call(addr) = s.ins.flow else {
                continue;
            };
            if !s.inputs.iter().any(|&(r, _)| BANK & bit(r) != 0) {
                continue;
            }
            if cache.len() >= 64 && !cache.contains_key(&addr) {
                continue;
            }
            if let Some(summary) = *cache
                .entry(addr)
                .or_insert_with(|| inputs(m, addr, CANDIDATES))
            {
                let outputs = s.outputs.iter().fold(0u128, |mask, &(r, id)| {
                    if self.uses[id as usize] != 0 {
                        mask | bit(r)
                    } else {
                        mask
                    }
                });
                if let Some(mask) = summary.mask(outputs) {
                    changed |= trim(s, mask);
                }
            }
        }
        if changed {
            self.uses = retain_live(&mut self.blocks, &self.steps, self.uses.len());
        }
    }
}

#[cfg(test)]
mod tests;
