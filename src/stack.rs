//! First solve frame-relative addresses, then separately prove lifetime and
//! non-escape before replacing stack memory. Offsets are relative to entry SP.
mod plan;
mod reloads;
mod returned;
pub(crate) use plan::{Action, BoxValue, Plan, RecordOp};
pub(crate) use reloads::reference_spills;
pub(crate) use returned::returned_references;

use crate::arm64::{Instruction, Memory, register_bits};
use crate::graph::{Graph, Reg, SP, Step, reg};
use std::collections::{HashMap, VecDeque};

/// (element width in bytes, element count) for ordinary loads and stores.
/// Exclusive, ordered and atomic accesses must retain their native semantics.
pub(crate) fn layout(ins: &Instruction) -> Option<(i64, usize)> {
    let width = || Some(i64::from(register_bits(ins.operands.first()?)?) / 8);
    Some(match ins.mnemonic.as_str() {
        "ldr" | "str" | "ldur" | "stur" => (width()?, 1),
        "ldp" | "stp" | "ldnp" | "stnp" => (width()?, 2),
        "ldrb" | "ldrsb" | "strb" | "ldurb" | "ldursb" | "sturb" => (1, 1),
        "ldrh" | "ldrsh" | "strh" | "ldurh" | "ldursh" | "sturh" => (2, 1),
        "ldrsw" | "ldursw" => (4, 1),
        "ldpsw" => (4, 2),
        _ => return None,
    })
}

fn gpr64(name: &str) -> Option<Reg> {
    match name {
        "sp" => Some(SP),
        "lr" => Some(30),
        "fp" => Some(29),
        _ => match crate::arm64::numbered(name)? {
            (b'x', slot, "") => Some(slot),
            _ => None,
        },
    }
}

#[derive(Clone, Copy, Default)]
struct State {
    offsets: [Option<i64>; 32],
    // Keep possible provenance when two paths disagree about the exact offset.
    derived: u32,
}

#[derive(Default)]
struct Effect {
    local: Option<i64>,
    address: Option<i64>,
    assignment: Option<(Reg, i64)>,
}

impl State {
    /// The first edge seeds a block, subsequent edges can only discard facts.
    fn merge(&mut self, other: &Self) -> bool {
        let mut changed = other.derived & !self.derived != 0;
        self.derived |= other.derived;
        for (old, new) in self.offsets.iter_mut().zip(&other.offsets) {
            if old.is_some() && old != new {
                *old = None;
                changed = true;
            }
        }
        changed
    }

    fn get(&self, name: &str) -> Option<i64> {
        self.offsets[gpr64(name)? as usize]
    }

    fn assignment(&self, ins: &Instruction) -> Option<(Reg, i64)> {
        let args = &ins.operands;
        if !matches!(
            ins.op,
            crate::arm64::Op::Copy
                | crate::arm64::Op::Logical
                | crate::arm64::Op::Add
                | crate::arm64::Op::Sub
                | crate::arm64::Op::Select
        ) {
            return None;
        }
        let dest = gpr64(args.first()?)?;
        let value = match ins.mnemonic.as_str() {
            "mov" if args.len() == 2 => self.get(&args[1])?,
            // Entry SP is 16-byte aligned. ORR by a mask confined to
            // these bits preserves the same aligned base. This is bitwise,
            // not addition: a set bit at the source stays set.
            "orr" if args.len() == 3 && dest != SP => {
                let bits = u8::from_str_radix(args[2].strip_prefix("#0x")?, 16).ok()?;
                (bits < 16).then_some(self.get(&args[1])? | i64::from(bits))?
            }
            // ADD/SUB (immediate), including the optional 12-bit shift.
            // Register forms and W-register truncation lose base provenance.
            "add" | "adds" | "sub" | "subs" if ins.word & 0x9f80_0000 == 0x9100_0000 => {
                let base = self.get(args.get(1)?)?;
                let shift = if ins.word & (1 << 22) != 0 { 12 } else { 0 };
                let delta = i64::from((ins.word >> 10) & 0xfff) << shift;
                if ins.word & (1 << 30) == 0 {
                    base.checked_add(delta)?
                } else {
                    base.checked_sub(delta)?
                }
            }
            "csel" => {
                let a = self.get(args.get(1)?)?;
                (a == self.get(args.get(2)?)?).then_some(a)?
            }
            _ => return None,
        };
        Some((dest, value))
    }

    fn memory(&self, ins: &Instruction, mem: &Memory) -> Option<Effect> {
        let base = gpr64(&mem.base)?;
        let previous = self.offsets[base as usize]?;
        let (width, count) = layout(ins)?;
        if mem
            .index
            .as_deref()
            .is_some_and(|s| !matches!(s, "xzr" | "wzr"))
        {
            return None;
        }
        // Overlap between a writeback register and a transfer register is
        // architecturally constrained-unpredictable on AArch64.
        if mem.writeback
            && ins
                .operands
                .iter()
                .take(count)
                .any(|s| reg(s) == Some(base))
        {
            return None;
        }
        let adjusted = previous.checked_add(mem.offset)?;
        let address = if mem.post_index { previous } else { adjusted };
        let writeback = mem.writeback.then_some((base, adjusted));
        // Pre-indexing can allocate space before the transfer. A
        // post-indexed pop reads the frame before the SP update.
        let sp = match writeback {
            Some((SP, after)) if !mem.post_index => Some(after),
            _ => self.offsets[SP as usize],
        };
        let in_frame =
            sp.is_some_and(|start| start <= address) && address <= -(width * count as i64);
        Some(Effect {
            local: in_frame.then_some(address),
            address: Some(address),
            assignment: writeback,
        })
    }

    fn effect(&self, s: &Step) -> Effect {
        match &s.ins.memory {
            Some(mem) => self.memory(&s.ins, mem).unwrap_or_default(),
            None => Effect {
                local: None,
                address: None,
                assignment: self.assignment(&s.ins),
            },
        }
    }
    fn apply(&mut self, s: &Step, effect: &Effect) {
        // These definitions include ABI call clobbers and the kill-all
        // effect of undecodable words. A load never recovers an old alias.
        for &(r, _) in &s.outputs {
            if r <= SP {
                self.offsets[r as usize] = None;
                self.derived &= !(1u32 << r);
            }
        }
        if let Some((r, value)) = effect.assignment {
            self.offsets[r as usize] = Some(value);
            self.derived |= 1u32 << r;
        }
    }
    fn step(&mut self, s: &Step) -> Effect {
        let effect = self.effect(s);
        self.apply(s, &effect);
        effect
    }
}

// Consumers run only on final facts. A late predecessor or a loop backedge
// can invalidate a slot, in which case even an earlier visit is unsafe.
fn walk(g: &Graph, mut visit: impl FnMut(usize, usize, &State, &Effect)) {
    if g.blocks.is_empty() {
        return;
    }
    // An unseen block differs from a reached block with no known offsets.
    let mut incoming = vec![None; g.blocks.len()];
    let mut entry = State::default();
    entry.offsets[SP as usize] = Some(0);
    entry.derived = 1 << SP;
    incoming[0] = Some(entry);
    // In a forward DAG every incoming state is final in block order.
    // No replay or work queue is needed. Back edges (including late
    // outlined predecessors) still use the convergence pass below.
    let forward = g
        .blocks
        .iter()
        .enumerate()
        .all(|(i, b)| b.preds.iter().all(|&p| p < i));
    if !forward {
        converge(g, &mut incoming);
    }
    for (b, block) in g.blocks.iter().enumerate() {
        let Some(mut state) = incoming[b].take() else {
            continue;
        };
        for index in block.ops.clone() {
            let s = &g.steps[index];
            let effect = state.effect(s);
            // The observation sees the exact pre-state, without copying all
            // 32 offsets on every instruction.
            visit(b, index, &state, &effect);
            state.apply(s, &effect);
        }
        if forward {
            for pc in &block.edges {
                if let Some(&next) = g.index.get(pc) {
                    propagate(&mut incoming[next], &state);
                }
            }
        }
    }
}

fn propagate(to: &mut Option<State>, state: &State) -> bool {
    match to {
        Some(previous) => previous.merge(state),
        unseen => {
            *unseen = Some(*state);
            true
        }
    }
}
fn converge(g: &Graph, incoming: &mut [Option<State>]) {
    let mut pending = VecDeque::from([0]);
    let mut queued = vec![false; g.blocks.len()];
    while let Some(b) = pending.pop_front() {
        queued[b] = false;
        let block = &g.blocks[b];
        let mut state = incoming[b].unwrap();
        for s in &g.steps[block.ops.clone()] {
            state.step(s);
        }
        for pc in &block.edges {
            let Some(&next) = g.index.get(pc) else {
                continue;
            };
            if propagate(&mut incoming[next], &state) && !queued[next] {
                pending.push_back(next);
                queued[next] = true;
            }
        }
    }
}

/// A stack argument read in the entry block before any possible clobber.
/// Dynamic frame allocation later in this function does not affect the proof.
pub(crate) fn incoming_pointer(g: &Graph, offset: i64) -> Option<crate::graph::Id> {
    let mut state = State::default();
    state.offsets[SP as usize] = Some(0);
    let entry = g.blocks.first()?;
    if !entry.preds.is_empty() || offset < 0 {
        return None;
    }
    for s in &g.steps[entry.ops.clone()] {
        if s.ins.flow != crate::arm64::Flow::Next {
            return None;
        }
        let e = state.step(s);
        if s.written(crate::graph::MEM).is_some() && e.local.is_none() {
            return None;
        }
        if s.ins.op == crate::arm64::Op::Load
            && let Some((8, count)) = layout(&s.ins)
            && let Some(base) = e.address
        {
            for i in 0..count {
                let r = &s.ins.operands[i];
                if r.starts_with('x') && base.checked_add(i as i64 * 8)? == offset {
                    return s.written(reg(r)?);
                }
            }
        }
    }
    None
}

// Final incoming facts only. An indirect call can have an ABI result
// pointer in X8 even when its ordinary method arguments occupy X0..X7.
pub(crate) fn indirect_frames(g: &Graph) -> HashMap<u64, (i64, [Option<i64>; 9])> {
    let mut result = HashMap::new();
    walk(g, |_, i, state, _| {
        let s = &g.steps[i];
        if s.ins.flow == crate::arm64::Flow::CallIndirect
            && let Some(sp) = state.offsets[SP as usize]
        {
            result.insert(s.ins.pc, (sp, std::array::from_fn(|r| state.offsets[r])));
        }
    });
    result
}

/// Read exact pre-call offsets after convergence. X8 is independent
/// of the ordinary integer argument bank.
pub(crate) fn call_frames(g: &Graph, mut observe: impl FnMut(u64, i64, &[Option<i64>; 32])) {
    walk(g, |_, i, state, _| {
        let s = &g.steps[i];
        if matches!(s.ins.flow, crate::arm64::Flow::Call(_))
            && let Some(sp) = state.offsets[SP as usize]
        {
            observe(s.ins.pc, sp, &state.offsets);
        }
    });
}

/// Incoming frame and both argument addresses, only at fully shared
/// candidates. The fixed-point walk rejects differing predecessor offsets.
pub(crate) fn result_frames(g: &Graph) -> HashMap<u64, [i64; 3]> {
    let mut result = HashMap::new();
    walk(g, |_, i, state, _| {
        let step = &g.steps[i];
        if matches!(step.ins.flow, crate::arm64::Flow::Call(_))
            && let (Some(sp), Some(a), Some(b)) = (
                state.offsets[SP as usize],
                state.offsets[0],
                state.offsets[1],
            )
            && sp <= a
            && sp <= b
            && a < 0
            && b < 0
            && a != b
        {
            result.insert(step.ins.pc, [sp, a, b]);
        }
    });
    result
}

/// At direct calls only, the number of bytes between an in-frame X1
/// address and the incoming SP. Offset agreement is required on all paths.
/// The caller still has to prove the full width of its byref argument.
pub(crate) fn byref_capacity(g: &Graph) -> HashMap<u64, i64> {
    argument_capacity(g, 1)
}
pub(crate) fn argument_capacity(g: &Graph, reg: usize) -> HashMap<u64, i64> {
    let mut result = HashMap::new();
    walk(g, |_, i, state, _| {
        let step = &g.steps[i];
        if matches!(step.ins.flow, crate::arm64::Flow::Call(_))
            && let (Some(sp), Some(p)) = (state.offsets[SP as usize], state.offsets[reg])
            && sp <= p
            && p < 0
            && let Some(capacity) = p.checked_neg()
        {
            result.insert(step.ins.pc, capacity);
        }
    });
    result
}

#[test]
fn direct_borrow_tracks_frame_bounds_and_full_width_copies() {
    let capacity = |words: &[u32]| {
        let bytes = words
            .iter()
            .copied()
            .chain([0x94000400, 0xd65f03c0])
            .flat_map(u32::to_le_bytes)
            .collect::<Vec<_>>();
        let g = Graph::build(0x1000, &bytes, |_| 2, 0).unwrap();
        byref_capacity(&g)
            .get(&(0x1000 + 4 * words.len() as u64))
            .copied()
    };
    let alloc = 0xd10083ff; // SUB SP,SP,#32
    let ptr = 0x910043f5; // ADD X21,SP,#16
    let copy = 0xaa1503e1;
    assert_eq!(capacity(&[alloc, ptr, copy]), Some(16));
    assert_eq!(capacity(&[alloc, ptr, 0x94000200, copy]), Some(16));
    assert_eq!(capacity(&[alloc, ptr, 0x2a1503e1]), None); // narrowing MOV
    assert_eq!(capacity(&[alloc, ptr, 0x910083ff, copy]), None); // popped frame
    assert_eq!(capacity(&[alloc, 0x910083e1]), None); // incoming SP
    assert_eq!(capacity(&[alloc, 0xd10043e1]), None); // below SP
    assert_eq!(capacity(&[alloc, ptr, 0xb4000040, 0x910023f5, copy]), None); // two incoming addresses
}

#[cfg(test)]
fn analyze(g: &Graph) -> HashMap<u64, i64> {
    let mut slots = HashMap::new();
    walk(g, |_, index, _, effect| {
        if let Some(slot) = effect.local {
            slots.insert(g.steps[index].ins.pc, slot);
        }
    });
    slots
}

#[cfg(test)]
mod tests {
    use super::*;

    const ALLOC: u32 = 0xd10083ff; // sub sp,sp,#32
    const BASE: u32 = 0x910003f3; // mov x19,sp
    const STORE: u32 = 0xf9000261; // str x1,[x19]
    const LOAD_SP: u32 = 0xf94003e1; // ldr x1,[sp]

    #[test]
    fn frame_registers_require_full_width_integer_operands() {
        let check = |name: &str| {
            let expected = reg(name).filter(|&r| r <= SP && register_bits(name) == Some(64));
            assert_eq!(gpr64(name), expected, "{name}");
        };
        for name in ["sp", "wsp", "fp", "lr", "xzr", "wzr", "nzcv"] {
            check(name);
        }
        for bank in ["x", "w", "v", "q", "d", "s", "b", "h"] {
            for number in 0..=32 {
                for suffix in ["", ".2s", ".d[0]", "[1]"] {
                    check(&format!("{bank}{number}{suffix}"));
                }
            }
        }
    }

    #[test]
    fn ordered_stack_walk_matches_fixed_point_before_each_step() {
        let arms = [BASE, 0x910023f3, 0xaa0003f3, 0xd503201f];
        for first in arms {
            for second in arms {
                // Merge x19 from both arms, then access the frame across a pop.
                let bytes = [
                    ALLOC, 0xb4000060, first, 0x14000002, second, STORE, 0xf84087e1, LOAD_SP,
                    0xd65f03c0,
                ]
                .into_iter()
                .flat_map(u32::to_le_bytes)
                .collect::<Vec<_>>();
                let g = Graph::build(0x1000, &bytes, |_| 0, 0).unwrap();
                assert!(g.blocks.iter().any(|b| b.preds.len() == 2));
                let mut states = vec![None; g.blocks.len()];
                let mut entry = State::default();
                entry.offsets[SP as usize] = Some(0);
                entry.derived = 1 << SP;
                states[0] = Some(entry);
                converge(&g, &mut states);
                let mut seen = Vec::new();
                walk(&g, |b, i, before, e| {
                    let st = states[b].as_mut().unwrap();
                    assert_eq!(before.offsets, st.offsets);
                    assert_eq!(before.derived, st.derived);
                    let expected = st.step(&g.steps[i]);
                    assert_eq!(
                        (e.local, e.address, e.assignment),
                        (expected.local, expected.address, expected.assignment)
                    );
                    seen.push(i);
                });
                assert!(seen.into_iter().eq(0..g.steps.len()));
            }
        }
    }

    fn check(words: &[u32], expected: &[(u64, i64)]) {
        let bytes = words
            .iter()
            .copied()
            .chain([0xd65f03c0])
            .flat_map(u32::to_le_bytes)
            .collect::<Vec<_>>();
        let g = Graph::build(0x1000, &bytes, |_| 0, 0).unwrap();
        let expected = expected
            .iter()
            .map(|&(i, off)| (0x1000 + 4 * i, off))
            .collect();
        assert_eq!(analyze(&g), expected, "{}", g.dump());
    }

    #[test]
    fn frame_pointer_alias_and_pre_post_indexing() {
        check(
            &[
                0xa9be7bfd, // stp fp,lr,[sp,#-32]!
                0x910003fd, // mov fp,sp
                0x910023b3, // add x19,fp,#8
                0xaa1303e9, // mov x9,x19
                0xf8408521, // ldr x1,[x9],#8
                0xf9000121, // str x1,[x9]
                0xf8008e62, // str x2,[x19,#8]!
                STORE, 0xa8c27bfd, // ldp fp,lr,[sp],#32
                LOAD_SP,
            ],
            &[(0, -32), (4, -24), (5, -16), (6, -16), (7, -16), (8, -32)],
        );
    }

    #[test]
    fn calls_and_register_overwrites_kill_volatile_aliases() {
        for call in [0x94000008, 0xd63f0000] {
            // bl and blr
            check(
                &[
                    ALLOC, BASE, 0xaa1303e9, // mov x9,x19
                    call, 0xf9000121, // str x1,[x9]
                    STORE, 0xf9400273, // ldr x19,[x19]
                    STORE, LOAD_SP,
                ],
                &[(5, -32), (6, -32), (8, -32)],
            );
        }
    }

    #[test]
    fn only_entire_transfers_inside_the_current_frame_are_local() {
        check(
            &[
                ALLOC, 0x3dc007e0, // ldr q0,[sp,#16]
                0xad4087e0, // ldp q0,q1,[sp,#16] crosses entry SP
                0x39407fe0, // ldrb w0,[sp,#31]
                0x7d403fe0, // ldr h0,[sp,#30]
                0x694307e0, // ldpsw x0,x1,[sp,#24]
                0xf94013e1, // ldr x1,[sp,#32]
                0xf85f83e1, // ldur x1,[sp,#-8]
                0xf8696be1, // ldr x1,[sp,x9]
            ],
            &[(1, -16), (3, -1), (4, -2), (5, -8)],
        );
    }

    #[test]
    fn disagreement_at_a_diamond_discards_only_the_conflicting_alias() {
        for other in [BASE, 0x910023f3] {
            // x19 = sp or sp + 8
            let code = [ALLOC, 0xb4000060, BASE, 0x14000002, other, STORE, LOAD_SP];
            if other == BASE {
                check(&code, &[(5, -32), (6, -32)])
            } else {
                check(&code, &[(6, -32)])
            }
        }
    }

    #[test]
    fn a_backedge_can_invalidate_an_initially_proven_slot() {
        // x19 advances by 8 each trip, SP is invariant.
        check(
            &[ALLOC, BASE, STORE, 0x91002273, 0xb5ffffc1, LOAD_SP],
            &[(5, -32)],
        );
        // A fresh alias of SP on every trip converges to the same offset.
        check(
            &[ALLOC, BASE, STORE, BASE, 0xb5ffffc1, LOAD_SP],
            &[(2, -32), (5, -32)],
        );
    }

    #[test]
    fn truncated_or_dynamic_base_is_lost_until_reestablished() {
        check(
            &[
                0xd14007ff, // sub sp,sp,#1,lsl #12
                0x910003fd, // mov fp,sp
                BASE,
                0x2a1303e9, // mov w9,w19
                0xf9000121, // str x1,[x9]
                0xcb2063ff, // sub sp,sp,x0
                LOAD_SP,
                0x910003bf, // mov sp,fp
                LOAD_SP,
                0xffff_ffff, // undecodable
                LOAD_SP,
            ],
            &[(8, -4096)],
        );
    }
}

#[cfg(test)]
mod tests_plan;
