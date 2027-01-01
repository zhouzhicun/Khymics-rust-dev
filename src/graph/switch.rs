//! Recover bounded, relative AArch64 jump tables. The machine instructions
//! stay in SSA, including the selector read and any live address arithmetic.
use super::{Block, Decoded, FLAGS, Id, Reg, Step, bit, reg};
use crate::arm64::{Flow, Instruction};
use std::collections::HashMap;
mod wide;

#[derive(Clone)]
pub struct Switch {
    pub load: usize,
    pub index: Reg,
    /// The checked register and the actual index may differ after a
    /// call. In this case keep the physical dispatch for the default.
    pub(crate) residual: bool,
    /// An unsigned W comparison against these same low 32 selector bits.
    /// The bounded edge must be the physical fallthrough.
    pub(crate) direct_guard: bool,
    pub(crate) cases: Vec<(u64, Vec<usize>)>,
    branch: usize,
    suppressed: u32,
}

impl Switch {
    pub fn skip(&self, i: usize) -> bool {
        self.branch
            .checked_sub(i)
            .is_some_and(|d| d < 32 && self.suppressed & (1 << d) != 0)
    }

    // Only elide definitions consumed entirely by the removed chain. A case
    // may observe a temporary or an instruction interleaved with the dispatch.
    pub(super) fn prune(&mut self, steps: &[Step], uses: &[u32]) {
        let mut removed = HashMap::<Id, u32>::new();
        for d in 0..(32 - self.suppressed.leading_zeros()) {
            let i = self.branch - d as usize;
            if !self.skip(i) {
                continue;
            }
            let s = &steps[i];
            if s.outputs
                .iter()
                .any(|&(_, v)| removed.get(&v).copied().unwrap_or(0) != uses[v as usize])
            {
                self.suppressed &= !(1 << d);
                continue;
            }
            for &(r, v) in &s.inputs {
                if i != self.load || r != self.index {
                    *removed.entry(v).or_default() += 1;
                }
            }
        }
    }
}

// Follow reaching definitions only after all switch targets have contributed
// their edges. A loop with no write preserves the incoming fact. The function
// entry itself has unconstrained registers, including on a back edge.
// None continues the search, Some(ok) decides the current path.
fn all_definitions(
    blocks: &[Block],
    steps: &[Step],
    guard: usize,
    mut check: impl FnMut(&Step, u64) -> Option<bool>,
) -> bool {
    let mut pending = vec![guard];
    let mut visited = std::collections::HashSet::new();
    let mut budget = 512;
    let mut found = false;
    'walk: while let Some(i) = pending.pop() {
        if !visited.insert(i) {
            continue;
        }
        let b = &blocks[i];
        for step in steps[b.ops.clone()].iter().rev() {
            if budget == 0 {
                return false;
            }
            budget -= 1;
            if let Some(ok) = check(step, b.start) {
                if !ok {
                    return false;
                }
                found = true;
                continue 'walk;
            }
        }
        if i == 0 || b.preds.is_empty() || b.preds.len() + pending.len() > 128 {
            return false;
        }
        pending.extend(b.preds.iter().copied());
    }
    found
}

fn upper_half_zero(blocks: &[Block], steps: &[Step], guard: usize, r: Reg) -> bool {
    all_definitions(blocks, steps, guard, |step, _| {
        // Step outputs also cover call clobbers and unknown opcodes.
        step.written(r)?;
        let op = &step.ins;
        Some(
            matches!(
                op.mnemonic.as_str(),
                "mov" | "add" | "sub" | "ldr" | "ldrb" | "ldrh"
            ) && op
                .operands
                .first()
                .is_some_and(|dst| dst.starts_with('w') && reg(dst) == Some(r)),
        )
    })
}

// Establish equality of the low 32 bits on every incoming path, either
// from STR Wn,[SP,#offset] or the matching LDR into the checked register.
// A second access to the same stack frame is harmless only if every byte
// written lies outside the four-byte selector. Never skip an alias or call.
fn exact_spill(blocks: &[Block], steps: &[Step], guard: usize, store: u32) -> bool {
    let checked = (store & 31) as Reg;
    let offset = i64::from((store >> 10) & 4095) * 4;
    all_definitions(blocks, steps, guard, |step, _| {
        let op = &step.ins;
        if op.word == store || op.word == (store | 0x0040_0000) {
            return Some(true);
        }
        if matches!(op.flow, Flow::Jump(_) | Flow::Conditional(_)) || op.mnemonic == "cmp" {
            return None;
        }
        if !interleaved(op) || step.written(checked).is_some() || step.written(super::SP).is_some()
        {
            return Some(false);
        }
        if step.written(super::MEM).is_some() {
            let (Some(m), Some((width, count))) = (&op.memory, crate::stack::layout(op)) else {
                return Some(false);
            };
            if m.base != "sp" || (m.offset < offset + 4 && m.offset + width * count as i64 > offset)
            {
                return Some(false);
            }
        }
        None
    })
}

// Some paths store the checked value, others reload it from the very
// same slot. This proves a common source for a candidate table extent,
// but *not* equality of the two reads across aliases and calls. Require
// both paths and an unchanged frame. Only specialize known index values.
fn joined_spill(blocks: &[Block], steps: &[Step], guard: usize, store: u32) -> bool {
    let checked = (store & 31) as Reg;
    let mut kinds = 0;
    let valid = all_definitions(blocks, steps, guard, |s, _| {
        if s.ins.word == store {
            kinds |= 1;
        } else if s.ins.word == store | 0x00400000 {
            // LDR Wn,[sp,#same]
            kinds |= 2;
        } else if s.written(checked).is_some()
            || s.written(super::SP).is_some()
            || s.ins.mnemonic == ".word"
        {
            return Some(false);
        } else {
            return None;
        }
        Some(true)
    });
    valid && kinds == 3
}

struct Hoisted {
    reg: Reg,
    page: u64,
    add: u64,
}

struct Guard {
    proof: u64,
    branch: u64,
    long_guard: bool,
    taken: bool,
    upper: Option<Reg>,
    spill: Option<u32>,
    hoisted: Option<Hoisted>,
}

pub(super) struct Candidate {
    guard: Option<Guard>,
    start: u64,
    branch: u64,
    data: Switch,
}
impl Candidate {
    pub(super) fn cross_block(&self) -> bool {
        self.guard.as_ref().is_some_and(|g| {
            g.long_guard || g.taken || g.upper.is_some() || g.hoisted.is_some() || g.spill.is_some()
        })
    }

    pub(super) fn targets(&self) -> impl Iterator<Item = u64> + '_ {
        self.data.cases.iter().map(|c| c.0)
    }

    // Recheck after discovering ALL successors. A late branch into either
    // the condition or the dispatcher would bypass part of the proof.
    pub(super) fn bind(
        self,
        blocks: &[Block],
        steps: &[Step],
        index: &HashMap<u64, usize>,
        calls: &dyn Fn(u64, Option<Reg>) -> bool,
    ) -> Option<(usize, Switch)> {
        let i = *index.get(&self.start)?;
        let b = &blocks[i];
        for pc in self.targets() {
            let target = &blocks[*index.get(&pc)?];
            if steps.get(target.ops.start)?.ins.mnemonic == ".word" {
                return None;
            }
        }
        // Even an in-block range proof can be invalidated by a newly
        // discovered target between the selector and BR. Both must
        // still be in the original block after adding every table edge.
        if steps.get(b.ops.end.checked_sub(1)?)?.ins.pc != self.branch {
            return None;
        }
        let mut sw = self.data;
        if let Some(guard) = self.guard {
            let &[pred] = b.preds.as_slice() else {
                return None;
            };
            let prev = &blocks[pred];
            if i == 0
                || steps.get(prev.ops.end.checked_sub(1)?)?.ins.pc != guard.branch
                || prev.start > guard.proof
                || guard
                    .upper
                    .is_some_and(|r| !upper_half_zero(blocks, steps, pred, r))
                || guard.hoisted.is_some_and(|base| {
                    !all_definitions(blocks, steps, pred, |step, start| {
                        step.written(base.reg)?;
                        Some(step.ins.pc == base.add && start <= base.page)
                    })
                })
                || prev.edges.len() != 2
                || prev.edges[0] == prev.edges[1]
                || prev.edges[usize::from(!guard.taken)] != b.start
            {
                return None;
            }
            if let Some(store) = guard.spill {
                if store & 0x4000_0000 != 0 {
                    wide::prove(blocks, steps, pred, guard.proof, store, calls)?;
                } else if !exact_spill(blocks, steps, pred, store) {
                    if !joined_spill(blocks, steps, pred, store) {
                        return None;
                    }
                    sw.residual = true;
                    sw.suppressed = 0;
                }
            }
        }
        let delta = sw.branch.checked_sub(sw.load)?;
        sw.branch = b.ops.end - 1;
        sw.load = sw.branch.checked_sub(delta)?;
        steps[sw.load].read(sw.index)?;
        Some((i, sw))
    }
}

fn rn(word: u32) -> Reg {
    ((word >> 5) & 31) as Reg
}
fn rm(word: u32) -> Reg {
    ((word >> 16) & 31) as Reg
}

// Find the reaching definition inside a single straight-line window.
fn definition(ins: &Decoded, start: usize, end: usize, r: Reg) -> Option<usize> {
    if r == 31 {
        return None;
    }
    for i in (start..end).rev() {
        let op = ins.get(i)?;
        if op.flow != Flow::Next || op.mnemonic == ".word" {
            return None;
        }
        if op.register_masks().1 & bit(r) != 0 {
            return Some(i);
        }
    }
    None
}

// Scheduling may mix the dispatch with unrelated work. Leave these
// instructions in SSA and in program order. Only Dispatch::def can select
// an instruction for removal and Switch::prune checks all its consumers.
fn interleaved(op: &Instruction) -> bool {
    if op.flow != Flow::Next {
        return false;
    }
    match op.mnemonic.as_str() {
        "adr" | "adrp" | "add" | "mov" | "movz" | "movn" | "nop" => true,
        // Scalar FP immediate writes only a SIMD register, never a GPR or NZCV.
        "fmov" => op.word & 0xff20_1fe0 == 0x1e20_1000,
        // Scalar FP arithmetic cannot affect integer dispatch operands
        // or the condition flags. Keep the operations in program order.
        "fdiv" | "fmul" | "fadd" | "fsub" => op.word & 0xffa0_cc00 == 0x1e20_0800,
        // A conditional frame push is live only on this edge. Do not
        // promote general writeback stores to interleaved instructions.
        "str" if op.word & 0xffe0_0fff == 0xf800_0ffe => {
            let imm9 = (op.word >> 12) & 511;
            imm9 >= 256 && imm9 & 15 == 0
        }
        "ldr" | "ldrb" | "ldrh" | "ldrsb" | "ldrsh" | "ldrsw" | "ldp" | "str" | "strb" | "strh"
        | "stp" => op
            .memory
            .as_ref()
            .is_some_and(|m| !m.writeback && !m.post_index && m.index.is_none()),
        _ => false,
    }
}

// A failed speculative proof retries the original shorter search.
const LOCAL_GUARD_WINDOW: usize = 16;

// Prove the bounds branch reads this CMP's flags, and the selector
// arriving at the branch is still the value compared. Candidate::bind
// rejects any newly discovered edge bypassing the comparison.
fn bounds_cmp(ins: &Decoded, guard: usize, cross_block: bool) -> Option<usize> {
    let mut changed = 0;
    // Stack initialization may schedule a long run of stores here. This
    // scan is independent of the suppression mask for the dispatch below.
    let window = if cross_block { 32 } else { LOCAL_GUARD_WINDOW };
    for i in (guard.saturating_sub(window)..guard).rev() {
        let op = ins.get(i)?;
        if op.word & 0x7fc0_001f == 0x7100_001f {
            return (changed & (bit(FLAGS) | bit(rn(op.word))) == 0).then_some(i);
        }
        if !interleaved(op) {
            return None;
        }
        changed |= op.register_masks().1;
    }
    None
}

fn page_offset(word: u32) -> u64 {
    u64::from((word >> 10) & 0xfff) << (12 * ((word >> 22) & 1))
}

fn relative_address(op: &Instruction, offset: u64) -> Option<u64> {
    if !matches!(op.mnemonic.as_str(), "adr" | "adrp") {
        return None;
    }
    u64::from_str_radix(op.operands.get(1)?.strip_prefix("#0x")?, 16)
        .ok()?
        .checked_add(offset)
}

// An optimizer may hoist ADRP + ADD outside the dispatch loop. This is
// only a proposal. Bind must find this exact ADD on every incoming path
// and prove that its basic block still contains the page definition.
fn hoisted_base(ins: &Decoded, guard: usize, r: Reg) -> Option<(u64, Hoisted)> {
    if !(19..=29).contains(&r) {
        return None;
    }
    let add = (guard.saturating_sub(256)..guard).rev().find(|&i| {
        ins.get(i).is_some_and(|op| {
            op.word & 0xff80_001f == 0x9100_0000 | u32::from(r) && rn(op.word) == r
        })
    })?;
    let page = definition(ins, add.saturating_sub(16), add, r)?;
    let (page, add) = (ins.get(page)?, ins.get(add)?);
    Some((
        relative_address(page, page_offset(add.word))?,
        Hoisted {
            reg: r,
            page: page.pc,
            add: add.pc,
        },
    ))
}

struct Dispatch<'a> {
    ins: &'a Decoded,
    start: usize,
    branch: usize,
    mask: u32,
}
impl Dispatch<'_> {
    fn def(&mut self, before: usize, r: Reg) -> Option<usize> {
        let i = definition(self.ins, self.start, before, r)?;
        self.mask |= 1 << (self.branch - i);
        Some(i)
    }
    fn address(&mut self, before: usize, r: Reg) -> Option<u64> {
        let pos = self.def(before, r)?;
        let mut op = self.ins.get(pos)?;
        let mut off = 0;
        if op.word & 0xff80_0000 == 0x9100_0000 {
            off = page_offset(op.word);
            let page = self.def(pos, rn(op.word))?;
            op = self.ins.get(page)?;
        }
        relative_address(op, off)
    }
}

// A low contiguous mask or a non-wrapping unsigned bitfield directly
// bounds the actual index. Keep that instruction in SSA: switch labels
// describe its result, not the unmasked or unshifted source register.
fn selector_count(op: &Instruction) -> Option<usize> {
    let w = op.word;
    if rn(w) == 31 || w & 31 == 31 || op.mnemonic == ".word" {
        return None;
    }
    let bits = if let Some(field) = op.bitfield {
        if field.kind != crate::arm64::FieldKind::Unsigned || field.rotate > field.end {
            return None;
        }
        field.end - field.rotate + 1
    } else {
        // AND W/X immediate, no rotation, one full-width element.
        // Limiting imms to 0..11 also excludes repeated W masks.
        if !matches!(w & 0xffff_0000, 0x1200_0000 | 0x9240_0000) {
            return None;
        }
        ((w >> 10) & 63) as u8 + 1
    };
    (bits <= 12).then(|| 1usize << bits)
}

struct Bounds {
    count: usize,
    checked: Reg,
    first: usize,
    guard: Option<Guard>,
}

fn local_bounds(ins: &Decoded, block: std::ops::Range<usize>) -> Option<Bounds> {
    // Start with the value used by BR and work back to the index at
    // the load. A closer mask can feed an entirely unrelated operation.
    // recognize still validates each opcode, width and address below.
    let start = block.start.max(block.end.saturating_sub(31));
    let word = |i: usize| Some(ins.get(i)?.word);
    let add = definition(ins, start, block.end, rn(word(block.end)?))?;
    let load = definition(ins, start, add, rm(word(add)?))?;
    let mut checked = rm(word(load)?);
    let mut before = load;
    loop {
        let i = definition(ins, start, before, checked)?;
        let op = ins.get(i)?;
        if let Some(count) = selector_count(op) {
            return Some(Bounds {
                count,
                checked,
                first: i + 1,
                guard: None,
            });
        }
        checked = copy_source(op.word)?;
        before = i;
    }
}

fn copy_source(word: u32) -> Option<Reg> {
    (word & 0x7fe0_ffe0 == 0x2a00_03e0 && rm(word) != 31).then(|| rm(word))
}

fn guarded_bounds(ins: &Decoded, guard: usize, entry: u64, cross_block: bool) -> Option<Bounds> {
    let check = ins.get(guard)?;
    let Flow::Conditional(target) = check.flow else {
        return None;
    };
    let cmp = bounds_cmp(ins, guard, cross_block)?;
    let test = ins.get(cmp)?;
    let limit = ((test.word >> 10) & 0xfff) as usize;
    // Unsigned HI/HS put the bounded path on fallthrough. LS/LO put
    // it on the taken edge, possibly far away from the comparison.
    let (taken, count) = match check.word & 0xff00_001f {
        0x5400_0008 => (false, limit + 1),
        0x5400_0002 => (false, limit),
        0x5400_0009 if cross_block => (true, limit + 1),
        0x5400_0003 if cross_block => (true, limit),
        _ => return None,
    };
    let start_pc = if taken {
        target
    } else {
        check.pc.checked_add(4)?
    };
    let first = usize::try_from(start_pc.checked_sub(entry)? / 4).ok()?;
    Some(Bounds {
        count,
        checked: rn(test.word),
        first,
        guard: Some(Guard {
            proof: test.pc,
            branch: check.pc,
            long_guard: guard - cmp > LOCAL_GUARD_WINDOW,
            taken,
            upper: None,
            spill: None,
            hoisted: None,
        }),
    })
}

// Relative offsets can be extended either by the indexed load or by
// the address ADD, before scaling. For extended-register ADD accept
// only an exact-width extension of a raw W load. A narrower extension
// would discard part of the row; a wider one can change its sign.
fn relative_row(load: u32, sum: u32) -> Option<(usize, bool, u32)> {
    let (width, signed) = match load & 0xffe0_0c00 {
        0x3860_0800 => (1, false), // LDRB W
        0x7860_0800 => (2, false), // LDRH W
        0xb860_0800 => (4, false), // LDR W
        0x38a0_0800 => (1, true),  // LDRSB X
        0x78a0_0800 => (2, true),  // LDRSH X
        0xb8a0_0800 => (4, true),  // LDRSW X
        _ => return None,
    };
    let (signed, shift) = match sum & 0xffe0_0000 {
        0x8b00_0000 => (signed, (sum >> 10) & 63), // ADD Xd,Xn,Xm,LSL
        0x8b20_0000 if !signed => {
            // UXTB/H/W and SXTB/H/W encode log2(row bytes) in option[1:0].
            let option = (sum >> 13) & 7;
            if 1 << (option & 3) != width {
                return None;
            }
            (option & 4 != 0, (sum >> 10) & 7)
        }
        _ => return None,
    };
    matches!(shift, 0 | 2).then_some((width, signed, shift))
}

pub(super) fn recognize<'a>(
    ins: &Decoded,
    (guard, block): (Option<usize>, std::ops::Range<usize>),
    entry: u64,
    end: u64,
    table: &impl Fn(u64, usize) -> Option<&'a [u8]>,
    budget: &mut usize,
    cross_block: bool,
) -> Option<Candidate> {
    let branch = block.end;
    let br = ins.get(branch)?;
    if br.word & 0xffff_fc1f != 0xd61f_0000 {
        return None;
    }
    let begin = block.start;
    let Bounds {
        mut count,
        checked,
        first: start,
        mut guard,
    } = local_bounds(ins, block).or_else(|| guarded_bounds(ins, guard?, entry, cross_block))?;
    if branch.checked_sub(start)? >= u32::BITS as usize || !(2..=4096).contains(&count) {
        return None;
    }
    // The table base and anchor may be scheduled ahead of an in-block
    // mask. Their definitions must reach the use without clobbers. The
    // selector proof itself must still precede the indexed load.
    let mut d = Dispatch {
        ins,
        start: if guard.is_none() {
            begin.max(branch.saturating_sub(31))
        } else {
            start
        },
        branch,
        mask: 1,
    };
    let add = d.def(branch, rn(br.word))?;
    let sum = ins.get(add)?.word;
    let anchor = d.address(add, rn(sum))?;
    let load = d.def(add, rm(sum))?;
    if load < start {
        return None;
    }
    let word = ins.get(load)?.word;
    let (width, signed, shift) = relative_row(word, sum)?;
    // Register offset form only. Stride must match the exact row width.
    let extend = (word >> 13) & 7;
    let index = rm(word);
    if index == 31
        || checked == 31
        || !matches!(extend, 2 | 3 | 6 | 7)
        || (width > 1 && word & (1 << 12) == 0)
    {
        return None;
    }
    // Trace exact MOV aliases of ORR Wd,WZR,Wm or ORR Xd,XZR,Xm.
    // A W copy zero-extends even if the physical register is unchanged.
    // Keep the actual load operand as the switch selector. A later write
    // to the original register must not change the selected case.
    let mut source = index;
    let mut before = load;
    let mut zero_extended = false;
    let mut shifted = None;

    while let Some(i) = definition(ins, start, before, source) {
        let copy = ins.get(i)?.word;
        // Only the first dispatch instruction may reload a spilled selector.
        // Preserve the load and any MOVs in SSA and emit the actual index.
        if cross_block && i == start && copy & 0xbfc0_03e0 == 0xb940_03e0 {
            // A reloaded selector can require residual dispatch and its
            // read is not the original checked register.
            if shifted.is_some() {
                return None;
            }
            guard.as_mut()?.spill = Some(0xb900_03e0 | (copy & 0x403f_fc00) | u32::from(checked));
            source = checked;
            zero_extended = true;
            break;
        }
        if let Some(r) = copy_source(copy) {
            source = r;
        } else {
            // An unsigned bound may apply to a key *before* the compiler
            // divides it by a power of two. The loaded row, not the key,
            // remains the selector. No omitted rows occur under LSR.
            let g = guard.as_ref()?;
            let cmp = usize::try_from((g.proof - entry) / 4).ok()?;
            let field = ins.get(i)?.bitfield?;
            if shifted.is_some()
                || field.kind != crate::arm64::FieldKind::Unsigned
                || field.end + 1 != field.bits
                || field.rotate == 0
                || (field.bits == 64 && ins.get(cmp)?.word >> 31 == 0)
            {
                return None;
            }
            count = ((count - 1).checked_shr(field.rotate.into())?) + 1;
            if count < 2 {
                return None;
            }
            shifted = Some(i);
            source = rn(copy);
        }
        zero_extended |= copy >> 31 == 0;
        before = i;
    }
    for i in start..branch {
        let op = ins.get(i)?;
        if i != load && Some(i) != shifted && !interleaved(op) && selector_count(op).is_none() {
            return None;
        }
    }
    // A scheduler can sink a zero-extending copy between CMP and
    // B.cond. Only follow exact aliases defined after the comparison:
    // bounds_cmp has proved the checked register and NZCV unmodified,
    // and bind rejects new entries into this guard. Keep the physical
    // selector (and e.g. a simultaneous spill) in SSA.
    if source != checked {
        let g = guard.as_ref()?;
        let cmp = usize::try_from(g.proof.checked_sub(entry)? / 4).ok()?;
        let mut end = usize::try_from(g.branch.checked_sub(entry)? / 4).ok()?;
        while source != checked {
            let i = definition(ins, cmp + 1, end, source)?;
            let w = ins.get(i)?.word;
            source = copy_source(w)?;
            zero_extended |= w >> 31 == 0;
            end = i;
        }
    }
    let direct_guard = if let Some(g) = &guard {
        let cmp = usize::try_from(g.proof.checked_sub(entry)? / 4).ok()?;
        // A chain of exact W/X MOVs preserves all bits used by the
        // emitted uint selector, including on the out-of-range path.
        // A shifted or reloaded index only proves which rows are possible.
        // The renderer separately rejects dispatchers with emitted work.
        !g.taken && g.spill.is_none() && shifted.is_none() && ins.get(cmp)?.word >> 31 == 0
    } else {
        false
    };
    // A W comparison alone cannot constrain the upper half of an X offset.
    if let Some(g) = &mut guard
        && matches!(extend, 3 | 7)
        && !zero_extended
    {
        let cmp = usize::try_from((g.proof - entry) / 4).ok()?;
        if ins.get(cmp)?.word >> 31 == 0 {
            if let Some(pos) = definition(ins, cmp.saturating_sub(16), cmp, checked) {
                let op = ins.get(pos)?;
                let dst = op.operands.first()?;
                if !dst.starts_with('w') || reg(dst) != Some(checked) {
                    return None;
                }
                g.proof = op.pc;
            } else if cross_block {
                g.upper = Some(checked);
            } else {
                return None;
            }
        }
    }
    let base_reg = rn(word);
    let base = if let Some(base) = d.address(load, base_reg) {
        base
    } else if cross_block && definition(ins, start, load, base_reg).is_none() {
        let g = guard.as_mut()?;
        let tail = usize::try_from((g.branch - entry) / 4).ok()?;
        let (base, proof) = hoisted_base(ins, tail, base_reg)?;
        g.hoisted = Some(proof);
        base
    } else {
        return None;
    };
    let bytes = table(base, count * width)?;
    if bytes.len() != count * width {
        return None;
    }
    *budget = budget.checked_sub(count)?;
    let mut cases: Vec<(u64, Vec<usize>)> = Vec::new();
    let mut positions = HashMap::new();
    for (n, row) in bytes.chunks_exact(width).enumerate() {
        let mut raw = [0; 4];
        raw[..width].copy_from_slice(row);
        let raw = u32::from_le_bytes(raw);
        let offset = if signed {
            let bits = 32 - width * 8;
            i64::from(((raw << bits) as i32) >> bits)
        } else {
            i64::from(raw)
        };
        let target = anchor.checked_add_signed(offset << shift)?;
        if target < entry || target >= end || target % 4 != 0 {
            return None;
        }
        let k = *positions.entry(target).or_insert_with(|| {
            cases.push((target, Vec::new()));
            cases.len() - 1
        });
        cases[k].1.push(n);
    }
    if cases.len() < 2 {
        return None;
    }
    Some(Candidate {
        start: ins.get(if guard.is_some() { start } else { begin })?.pc,
        guard,
        branch: br.pc,
        data: Switch {
            index,
            load,
            branch,
            suppressed: d.mask,
            residual: false,
            direct_guard,
            cases,
        },
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::graph::{Graph, MEM};
    use crate::structure::{Code, structure};

    const WORDS: [u32; 12] = [
        0x2a0003e1, // mov w1,w0
        0x7100083f, // cmp w1,#2
        0x54000108, // b.hi default
        0x10000808, // adr x8,table
        0x10000089, // adr x9,case0
        0x3861690a, // ldrb w10,[x8,x1]
        0x8b0a0929, // add x9,x9,x10,lsl #2
        0xd61f0120, // br x9
        0x52800020, // case0: mov w0,#1
        0x14000002, // b done
        0x52800040, // default: mov w0,#2
        0xd65f03c0, // done: ret
    ];
    fn build(words: &[u32], table: &[u8]) -> Graph {
        let bytes: Vec<_> = words.iter().flat_map(|w| w.to_le_bytes()).collect();
        Graph::build_with_tables(
            0x4000,
            &bytes,
            |_| 0,
            1,
            |_| false,
            |_| None,
            |base, len| {
                if base == 0x410c {
                    table.get(..len)
                } else {
                    None
                }
            },
        )
        .unwrap()
    }
    fn preserved(g: &Graph) {
        assert!(g.blocks.iter().all(|b| b.switch.is_none()));
        let indirect = g
            .blocks
            .iter()
            .find(|b| g.steps[b.ops.end - 1].ins.flow == Flow::JumpIndirect)
            .unwrap();
        assert!(indirect.edges.is_empty());
    }
    // Clang AArch64 -O2 lowers an exhaustive switch on a low mask
    // or a zero-extended slice directly, with no CMP or B.cond.
    #[test]
    fn inline_selector_keeps_the_mask_and_uses_the_bounded_value() {
        for op in [
            0x12000401, // and w1,w0,#3
            0x92400401, // and x1,x0,#3
            0x53082401, // ubfx w1,w0,#8,#2
            0xd34d3801, // ubfx x1,x0,#13,#2
        ] {
            let mut words = WORDS;
            words[..3].copy_from_slice(&[0x94001000, 0xd503201f, op]);
            let g = build(&words, &[0, 2, 2, 0]);
            let sw = g.blocks[0].switch.as_ref().unwrap();
            assert_eq!(sw.cases, [(0x4020, vec![0, 3]), (0x4028, vec![1, 2])]);
            assert_eq!(g.steps[sw.load].read(sw.index), g.steps[2].written(1));
            assert!(!sw.residual && !sw.skip(0) && !sw.skip(2));
            assert!((3..8).all(|i| sw.skip(i)));
            preserved(&build(&words, &[0, 2, 2])); // truncated
        }
    }

    #[test]
    fn local_table_and_anchor_can_precede_the_selector_but_not_its_use() {
        let mut words = WORDS;
        words[..5].copy_from_slice(&[
            0x10000868, // adr x8,table at 0x410c
            0x100000e9, // adr x9,case0 at 0x4020
            0xd503201f, 0x12000401, // and w1,w0,#3
            0xd503201f,
        ]);
        let table = [0, 2, 2, 0];
        let g = build(&words, &table);
        let sw = g.blocks[0].switch.as_ref().unwrap();
        assert_eq!(sw.cases, [(0x4020, vec![0, 3]), (0x4028, vec![1, 2])]);
        assert!(sw.skip(0) && sw.skip(1) && !sw.skip(3));
        for op in [0x94001000, 0xaa0003e8, 0xaa0003e9, 0xffffffff] {
            let mut bad = words;
            bad[2] = op;
            preserved(&build(&bad, &table));
        }
        words.swap(3, 5); // a mask after the load does not constrain that memory read
        preserved(&build(&words, &table));
    }

    #[test]
    fn unrelated_mask_cannot_change_the_loaded_selector_bound() {
        let mut words = WORDS;
        let table = [0, 2, 2, 0];
        words[..3].copy_from_slice(&[
            0x12000403, // and w3,w0,#3
            0x2a0303e1, // mov w1,w3
            0x1200000c, // and w12,w0,#1 (independent)
        ]);
        let g = build(&words, &table);
        let sw = g.blocks[0].switch.as_ref().unwrap();
        assert_eq!(sw.cases, [(0x4020, vec![0, 3]), (0x4028, vec![1, 2])]);
        assert!(!sw.skip(0) && !sw.skip(2));
        preserved(&build(&words, &table[..2]));
        words[1] = 0x2a0403e1; // unrelated MOV into the index
        preserved(&build(&words, &table));
        words[1] = 0x12000001; // the index itself now has a 1-bit mask
        let g = build(&words, &table);
        let sw = g.blocks[0].switch.as_ref().unwrap();
        assert_eq!(sw.cases, [(0x4020, vec![0]), (0x4028, vec![1])]);
    }

    #[test]
    fn a_mask_on_a_conditional_path_supplies_its_own_count() {
        let mut words = WORDS;
        words[0] = 0x71001c5f; // cmp w2,#7, unrelated to selector
        words[1] = 0x54000128; // b.hi default
        words[2] = 0x12000401; // and w1,w0,#3
        let g = build(&words, &[0, 2, 2, 0]);
        let sw = g.blocks[1].switch.as_ref().unwrap();
        assert_eq!(sw.cases, [(0x4020, vec![0, 3]), (0x4028, vec![1, 2])]);
        assert!(!sw.skip(2));
    }

    #[test]
    fn inline_bounds_reject_non_dense_values_clobbers_and_side_entries() {
        let mut words = WORDS;
        words[..3].copy_from_slice(&[0xd503201f, 0x12000401, 0xd503201f]);
        let table = [0, 2, 2, 0];
        for op in [
            0x12010401, // rotated low mask
            0x12008401, // repeated 16-bit mask
            0x92000401, // repeated 32-bit mask on X
            0x92400402, // writes another register
            0x120007e1, // constant source
            0x13082401, // signed extraction
            0x53080401, // inserts at a nonzero offset
        ] {
            let mut other = words;
            other[1] = op;
            preserved(&build(&other, &table));
        }
        for op in [0x2a0203e1, 0x94001000, 0xffffffff] {
            let mut other = words;
            other[2] = op;
            preserved(&build(&other, &table));
        }
        words[0] = 0x34000060; // cbz w0, dispatch without mask
        preserved(&build(&words, &table));
        words[0] = 0xd503201f;
        words[4] = 0x10ffffe9; // adr x9,dispatch
        preserved(&build(&words, &table)); // newly discovered case bypasses mask
    }

    #[test]
    fn guarded_widths_and_signed_relative_entries() {
        let g = build(&WORDS, &[0, 2, 2]);
        let dispatch = &g.blocks[1];
        let sw = dispatch.switch.as_ref().unwrap();
        assert_eq!(sw.cases, [(0x4020, vec![0]), (0x4028, vec![1, 2])]);
        assert_eq!(dispatch.edges, [0x4020, 0x4028]);
        assert_eq!(g.blocks[g.index[&0x4028]].preds, [0, 1]);
        assert_eq!((sw.index, sw.load), (1, 5));
        assert!(dispatch.ops.clone().all(|i| sw.skip(i)));
        let mut half = WORDS;
        half[1] = 0x71000c3f; // cmp w1,#3
        half[2] = 0x54000102; // b.hs default
        half[5] = 0x7861790a; // ldrh w10,[x8,x1,lsl #1]
        assert_eq!(
            build(&half, &[0, 0, 2, 0, 2, 0]).blocks[1].edges,
            dispatch.edges
        );
        let mut signed = WORDS;
        signed[4] = 0x100000c9; // adr x9,default
        signed[5] = 0xb8a1790a; // ldrsw x10,[x8,x1,lsl #2]
        signed[6] = 0x8b0a0129; // add x9,x9,x10
        let table: Vec<_> = [-8i32, 0, 0]
            .into_iter()
            .flat_map(i32::to_le_bytes)
            .collect();
        assert_eq!(build(&signed, &table).blocks[1].edges, dispatch.edges);
    }

    #[test]
    fn relative_offsets_extend_at_the_add_before_scaling() {
        // LDRB/H/W reads a raw row. ADD X9,X9,W10,{S,U}XT{B,H,W}
        // determines signedness, even though the load zero-extends.
        for (width, load, add) in [
            (1, 0x3861690a, 0x8b2a0129),
            (2, 0x7861790a, 0x8b2a2129),
            (4, 0xb861790a, 0x8b2a4129),
        ] {
            for scale in [0, 2] {
                for signed in [false, true] {
                    let mut words = WORDS;
                    let mut delta = 8i32 >> scale;
                    if signed {
                        words[4] = 0x100000c9; // adr x9,default
                        delta = -delta;
                    }
                    words[5] = load;
                    words[6] = add | (u32::from(signed) << 15) | (scale << 10);
                    let table: Vec<_> = [delta, 0, delta]
                        .into_iter()
                        .flat_map(|row| row.to_le_bytes().into_iter().take(width))
                        .collect();
                    let g = build(&words, &table);
                    let b = &g.blocks[1];
                    let (first, second) = if signed {
                        (0x4020, 0x4028)
                    } else {
                        (0x4028, 0x4020)
                    };
                    let sw = b.switch.as_ref().unwrap();
                    assert_eq!(sw.cases, [(first, vec![0, 2]), (second, vec![1])]);
                    assert!(b.ops.clone().all(|i| sw.skip(i)));
                    preserved(&build(&words, &table[1..]));
                    if signed {
                        // With unsigned extension, a negative row escapes the method.
                        words[6] ^= 1 << 15;
                        preserved(&build(&words, &table));
                    }
                }
            }
        }
    }

    #[test]
    fn extended_offsets_require_a_matching_row_and_safe_dispatch() {
        // These bytes would map to the same valid targets if a decoder
        // ignored the opcode, extension width or write to the row register.
        for add in [
            0x8b2a2929, // UXTH applied to LDRB
            0x8b2aa929, // SXTH applied to LDRB
            0x8b2a6929, // UXTX
            0x8b2ae929, // SXTX
            0x8b2a0529, // shift 1
            0x8b2a0d29, // shift 3
            0x0b2a0929, // W destination
            0xab2a0929, // ADDS writes flags
            0xcb2a0929, // SUB
            0x8b2b0929, // unrelated row register
            0x8b2a0be9, // SP base
        ] {
            let mut words = WORDS;
            words[6] = add;
            preserved(&build(&words, &[0, 2, 2]));
        }
        let mut words = WORDS;
        words[6] = 0x8b2a0929;
        preserved(&build(&words, &[0, 2, 255])); // out of method
        words[5] = 0x7861790a;
        preserved(&build(&words, &[0, 0, 2, 0, 2, 0])); // truncating UXTB
        words[5] = 0x38a1690a; // LDRSB X10 and a conflicting unsigned ADD
        preserved(&build(&words, &[0, 2, 2]));
        let mut clobber = scheduled(&[], &[], &[0xd503201f]);
        clobber[7] = 0x8b2a0929;
        clobber[6] = 0x2a0003ea; // mov w10,w0 after the load
        preserved(&build(&clobber, &[0, 2, 2]));
    }

    // Insert unrelated instructions while keeping the table at 0x410c
    // and the relative case offsets unchanged.
    fn scheduled(gap: &[u32], setup: &[u32], tail: &[u32]) -> Vec<u32> {
        let mut v = WORDS[..2].to_vec();
        v.extend(gap);
        v.push(WORDS[2] + ((setup.len() + tail.len()) as u32 * 32));
        v.push(WORDS[3] - gap.len() as u32 * 32);
        v.extend(setup);
        v.push(WORDS[4] + tail.len() as u32 * 32);
        v.extend(&WORDS[5..7]);
        v.extend(tail);
        v.extend(&WORDS[7..]);
        v
    }

    #[test]
    fn guarded_lsr_enumerates_only_reachable_rows_not_original_keys() {
        // 0..=8 selects rows 0,1,2. Row 3 physically exists but is not
        // reachable. Keep the LSR and any aliases used by the indexed load.
        for (cmp, lsr) in [(0x7100203f, 0x53027c22), (0xf100203f, 0xd342fc22)] {
            let mut words = scheduled(&[], &[lsr, 0x2a0203e1], &[]);
            words[1] = cmp;
            let g = build(&words, &[0, 2, 2, 0xff]);
            let sw = g.blocks[1].switch.as_ref().unwrap();
            assert_eq!(sw.cases, [(0x4028, vec![0]), (0x4030, vec![1, 2])]);
            assert_eq!(g.steps[sw.load].read(sw.index), g.steps[5].written(1));
            assert!(!sw.skip(4) && !sw.skip(5) && !sw.residual);
            assert!(!sw.direct_guard);
            preserved(&build(&words, &[0, 2]));
            words[2] = (words[2] & !15) | 2; // b.hs, exclusive maximum
            let g = build(&words, &[0, 2]);
            assert_eq!(g.blocks[1].switch.as_ref().unwrap().cases[1].1, [1]);
        }
    }
    #[test]
    fn derived_index_rejects_mixed_width_alias_clobbers_and_bypasses() {
        let mut words = scheduled(&[], &[0x53027c21], &[]);
        words[1] = 0x7100203f;
        let table = [0, 2, 0];
        assert!(build(&words, &table).blocks[1].switch.is_some());
        for bad in [
            0xd342fc21, // lsr x1,x1,#2 after cmp w1, unchecked high half
            0x13027c21, // asr w1,w1,#2
            0x53027c41, // lsr w1,w2,#2 (unrelated)
            0x53020421, // non-LSR bitfield
        ] {
            let mut altered = words.clone();
            altered[4] = bad;
            preserved(&build(&altered, &table));
        }
        let mut changed = scheduled(&[], &[0x52800041, 0x53027c21], &[]);
        changed[1] = words[1];
        preserved(&build(&changed, &table));
        words[0] = 0x34000080; // cbz w0,lsr (skips guard)
        preserved(&build(&words, &table));
    }

    #[test]
    fn long_guard_gap_preserves_stores_and_rejects_early_clobbers() {
        let mut gap = [0xf90017ff; 31]; // str xzr,[sp,#40]
        let g = build(&scheduled(&gap, &[], &[]), &[0, 2, 2]);
        let sw = g.blocks[1].switch.as_ref().unwrap();
        assert_eq!(sw.cases, [(0x409c, vec![0]), (0x40a4, vec![1, 2])]);
        assert_eq!(g.steps[33].read(FLAGS), g.steps[1].written(FLAGS));
        for (i, step) in g.steps.iter().enumerate().take(33).skip(2) {
            assert!(step.written(MEM).is_some());
            assert!(!sw.skip(i));
        }
        for clobber in [0x3100044a, 0x52800021, 0xf8008c29, 0xffffffff] {
            gap[0] = clobber; // changes NZCV, index, writeback or unknown
            preserved(&build(&scheduled(&gap, &[], &[]), &[0, 2, 2]));
        }
        preserved(&build(&scheduled(&[0xf90017ff; 32], &[], &[]), &[0, 2, 2]));
    }

    #[test]
    fn joined_spill_keeps_the_actual_reload_and_an_indirect_default() {
        let mut words = vec![
            0x2a0003f3, // mov w19,w0
            0xb9001ff3, // str w19,[sp,#28]
            0x34000062, // cbz w2,compare
            0xb9401ff3, // ldr w19,[sp,#28]
            0x94001000, // external call may change *slot
            0x71000a7f, // compare: cmp w19,#2
            WORDS[2] + 2 * 32,
            0xb9401fe3, // ldr w3,[sp,#28]
            0x2a0303e3,
            WORDS[3] - 6 * 32,
            WORDS[4],
            0x3863690a, // table[w3]
        ];
        words.extend_from_slice(&WORDS[6..]);
        // With no intervening alias, both reaching definitions agree
        // with the actual first load of the dispatch. Keep the independent
        // memory effects and remove only private table arithmetic.
        for op in [0xd503201f, 0xb9001bff, 0xa9027fff, 0x52800014] {
            let mut clean = words.clone();
            clean[4] = op; // nop / store at 24 / pair at 32 / unrelated mov
            let g = build(&clean, &[0, 2, 2]);
            let sw = g.blocks[g.index[&0x401c]].switch.as_ref().unwrap();
            assert!(!sw.residual && sw.skip(sw.load), "{op:x}");
            assert!(!sw.skip(4) && !sw.skip(7));
        }
        for op in [0x390077ff, 0xa9017fff, 0xf9000120] {
            let mut aliased = words.clone();
            aliased[4] = op; // one byte, second half of a pair, unknown base
            let g = build(&aliased, &[0, 2, 2]);
            assert!(
                g.blocks[g.index[&0x401c]].switch.as_ref().unwrap().residual,
                "{op:x}"
            );
        }
        let g = build(&words, &[0, 2, 2]);
        let block = &g.blocks[g.index[&0x401c]];
        let sw = block.switch.as_ref().unwrap();
        assert!(sw.residual);
        assert_eq!(sw.cases, [(0x4038, vec![0]), (0x4040, vec![1, 2])]);
        assert_eq!(g.steps[sw.load].read(sw.index), g.steps[8].written(3));
        assert!(block.ops.clone().all(|i| !sw.skip(i)));
        let codes: Vec<_> = g
            .blocks
            .iter()
            .map(|b| Code {
                condition: (b.edges.len() == 2 && b.switch.is_none()).then(|| "test".into()),
                switch: b.switch.as_ref().map(|_| "reloaded".into()),
                switch_default: b
                    .switch
                    .as_ref()
                    .map(|_| "return Native.Jump(target);".into()),
                exit: b.edges.is_empty().then(|| "return value;".into()),
                ..Code::default()
            })
            .collect();
        let text = structure(&g, &codes, &vec!["v".into(); g.uses.len()]);
        assert_eq!(text.matches("reloaded").count(), 1);
        assert_eq!(text.matches("Native.Jump").count(), 1);
        assert!(
            text.split_once("default:")
                .unwrap()
                .1
                .trim_start()
                .starts_with("return Native.Jump")
        );
        assert!(!text.contains("unreachable"));
        for (i, op) in [
            (1, 0xb9001bf3),
            (3, 0xb9401bf3),
            (4, 0xd10043ff),
            (4, 0x52800013),
            (4, 0xffffffff),
            (7, 0xb9401be3),
        ] {
            let mut bad = words.clone();
            bad[i] = op;
            preserved(&build(&bad, &[0, 2, 2]));
        }
    }
    #[test]
    fn dispatch_reload_needs_an_exact_spill_on_every_path() {
        let mut words = WORDS.to_vec();
        words.splice(
            1..1,
            [
                0xb9001fe1, // str w1,[sp,#28]
                0xd503201f, // nop
                0x14000001, // b compare
            ],
        );
        words.splice(
            6..6,
            [
                0xb9401fe3, // ldr w3,[sp,#28]
                0x2a0303e3, // mov w3,w3
            ],
        );
        words[5] += 2 * 32;
        words[8] -= 5 * 32;
        words[10] = 0x3863690a; // ldrb w10,[x8,x3]
        let g = build(&words, &[0, 2, 2]);
        let sw = g.blocks[g.index[&0x4018]].switch.as_ref().unwrap();
        assert_eq!(sw.cases, [(0x4034, vec![0]), (0x403c, vec![1, 2])]);
        assert_eq!(sw.index, 3);
        assert_eq!(g.steps[6].read(MEM), g.steps[1].written(MEM));
        assert_eq!(g.steps[sw.load].read(3), g.steps[7].written(3));
        assert!(!sw.skip(1) && !sw.skip(6) && !sw.skip(7));
        for (i, bad) in [
            (1, 0xb9001be1),  // adjacent slot
            (1, 0xb9001fe0),  // unrelated value
            (1, 0xf9000fe1),  // partially overlapping wide store
            (2, 0x52800021),  // changed selector
            (2, 0xd10043ff),  // sub sp,sp,#16
            (2, 0x94001000),  // unknown call effects
            (2, 0x390077ff),  // strb wzr,[sp,#29]
            (2, 0xf9000120),  // possible alias through x9
            (2, 0xffffffff),  // unknown effects
            (6, 0xb9401d23),  // different base x9
            (6, 0xb9401be3),  // adjacent slot
            (6, 0xf9400fe3),  // wrong width
            (13, 0x17fffff7), // new edge bypasses spill
        ] {
            let mut altered = words.clone();
            altered[i] = bad;
            let rejected = build(&altered, &[0, 2, 2]);
            preserved(&rejected);
            assert!(!rejected.index.contains_key(&0x4034));
        }
    }

    #[test]
    fn a_wide_reload_needs_matching_private_slots_on_every_edge() {
        let mut words = vec![
            0xd10103ff, // sub sp,sp,#64
            0xb9001fe0, // str w0,[sp,#28]
            0xb9401fe1, // ldr w1,[sp,#28]
            0x7100083f, // cmp w1,#2
            0x2a0103e3, // mov w3,w1
            0xf90003e3, // str x3,[sp]
            0xd503201f, // nop
            0xd503201f, // nop
            0x14000001, // b compare
            0xb9401fe1, // ldr w1,[sp,#28]
        ];
        words.extend_from_slice(&WORDS[1..3]);
        words.push(0xf94003e3); // ldr x3,[sp]
        words.extend_from_slice(&WORDS[3..]);
        words[11] += 32;
        words[13] -= 10 * 32;
        words[15] = 0x3863690a;
        let g = build(&words, &[0, 2, 2]);
        let sw = g.blocks[g.index[&0x4030]].switch.as_ref().unwrap();
        assert_eq!(sw.cases, [(0x4048, vec![0]), (0x4050, vec![1, 2])]);
        assert!(!sw.residual && !sw.skip(12) && sw.skip(15));
        assert_eq!(g.steps[sw.load].read(3), g.steps[12].written(3));
        for (i, w) in [
            (0, 0xd10043ff),  // selector outside frame
            (1, 0xb4000104),  // bypass the spill
            (2, 0xb9401be1),  // wrong source
            (4, 0xaa0103e3),  // no W-copy proof
            (4, 0x2a0203e3),  // different selector
            (5, 0xf90003e0),  // different stored X register
            (6, 0x39000bff),  // partial overwrite of wide selector
            (6, 0x79003bff),  // partial overwrite of checked value
            (6, 0x910003e1),  // unproven stack alias
            (7, 0x94001000),  // unknown callee
            (7, 0xd10043ff),  // varying frame
            (9, 0xb9401be1),  // mismatched checked value
            (12, 0xf94007e3), // adjacent slot
        ] {
            let mut bad = words.clone();
            bad[i] = w;
            let g = build(&bad, &[0, 2, 2]);
            assert!(g.blocks.iter().all(|b| b.switch.is_none()), "{w:x}");
        }
        // Only a proven direct call can borrow the disjoint local.
        let borrowed = |offset: u32, known: bool| {
            let mut code = words.clone();
            code[6] = 0x910003e1 | (offset << 10);
            code[7] = 0x94001000;
            let bytes = code
                .iter()
                .flat_map(|w| w.to_le_bytes())
                .collect::<Vec<_>>();
            Graph::build_with_spill_facts(
                0x4000,
                &bytes,
                |_| bit(1),
                1,
                |_| false,
                |_| None,
                (
                    |base, len| (base == 0x410c && len == 3).then_some(&[0, 2, 2][..]),
                    |_, borrowed| known && matches!(borrowed, None | Some(1)),
                ),
            )
            .unwrap()
        };
        assert!(borrowed(36, true).blocks.iter().any(|b| b.switch.is_some()));
        assert!(
            borrowed(36, false)
                .blocks
                .iter()
                .all(|b| b.switch.is_none())
        );
        assert!(borrowed(4, true).blocks.iter().all(|b| b.switch.is_none()));
        assert!(borrowed(28, true).blocks.iter().all(|b| b.switch.is_none()));
    }

    #[test]
    fn a_hoisted_base_requires_the_same_address_pair_on_all_paths() {
        let mut words = vec![
            0x90000013, // adrp x19, 0x4000
            0x52800031, // mov w17, #1
            0x91043273, // add x19,x19,#0x10c
            0x94001000, // bl across which x19 is preserved
        ];
        words.extend(WORDS);
        words[7] = 0xd503201f; // no local base definition
        words[9] = 0x38616a6a; // ldrb w10,[x19,x1]
        words[12] = 0x17fffff8; // unchanged x19 on the loop to the selector
        let g = build(&words, &[0, 2, 2]);
        let sw = g.blocks[g.index[&0x401c]].switch.as_ref().unwrap();
        assert_eq!(sw.cases, [(0x4030, vec![0]), (0x4038, vec![1, 2])]);
        assert!(!sw.skip(0) && !sw.skip(2));
        for (i, op) in [
            (1, 0xaa0003f3),  // mov x19,x0 between ADRP and ADD
            (3, 0x52800033),  // W write also invalidates X19
            (7, 0xf9400273),  // redefined inside the dispatcher
            (12, 0x17fffff6), // late entry directly to ADD
        ] {
            let mut invalid = words.clone();
            invalid[i] = op;
            preserved(&build(&invalid, &[0, 2, 2]));
        }
        words[12] = 0xaa0003f3; // mov x19,x0 on the back edge
        words[13] = 0x17fffff7;
        preserved(&build(&words, &[0, 2, 2]));
    }

    #[test]
    fn taken_unsigned_guard_can_target_a_nonadjacent_dispatch() {
        let mut words = WORDS.to_vec();
        words.insert(3, 0xd65f03c0); // out of range: ret
        words[4] -= 32;
        for (cmp, guard) in [
            (WORDS[1], 0x54000049),   // cmp w1,#2; b.ls to dispatch
            (0x71000c3f, 0x54000043), // cmp w1,#3; b.lo to dispatch
        ] {
            words[1] = cmp;
            words[2] = guard;
            let g = build(&words, &[0, 2, 2]);
            let sw = g.blocks[g.index[&0x4010]].switch.as_ref().unwrap();
            assert_eq!(g.blocks[0].edges, [0x4010, 0x400c]);
            assert_eq!(sw.cases, [(0x4024, vec![0]), (0x402c, vec![1, 2])]);
        }
        words[1] = WORDS[1];
        for wrong in [
            0x5400004d, // b.le: negative values are not bounded
            0x54000048, // b.hi reaches the table only when out of range
            0x54000029, // b.ls to the same target as fallthrough
        ] {
            words[2] = wrong;
            if wrong == 0x54000029 {
                words[3] = 0xd503201f;
            } // keep BR reachable
            preserved(&build(&words, &[0, 2, 2]));
        }
        words[2] = 0x54000049;
        words[3] = 0x14000001; // the out-of-range path rejoins the dispatcher
        preserved(&build(&words, &[0, 2, 2]));
        words[3] = 0xd65f03c0;
        words[9] = 0x17fffffb; // an arm bypasses the guard
        preserved(&build(&words, &[0, 2, 2]));
    }

    #[test]
    fn every_path_must_zero_extend_a_wide_offset() {
        fn joined(other: u32) -> Vec<u32> {
            // Both arms converge on the CMP. The unconditional branch also
            // prevents a simple backwards instruction scan finding the MOV.
            let mut v = vec![WORDS[0], 0x34000060, other, 0x14000001]; // cbz w0,cmp
            v.extend(&WORDS[1..]);
            v[6] -= 3 * 32;
            v
        }
        let g = build(&joined(0x51000401), &[0, 2, 2]); // sub w1,w0,#1
        let dispatch = &g.blocks[g.index[&0x4018]];
        assert_eq!(dispatch.switch.as_ref().unwrap().index, 1);
        assert_eq!(dispatch.edges, [0x402c, 0x4034]);
        for op in [
            0xaa0003e1,  // mov x1,x0
            0x94001000,  // bl may clobber x1
            0xffff_ffff, // unknown effects
        ] {
            let rejected = build(&joined(op), &[0, 2, 2]);
            preserved(&rejected);
            assert!(!rejected.index.contains_key(&0x402c));
        }
        let mut words = joined(0x51000401);
        words[0] = 0xd503201f; // one unconstrained live-in via entry
        preserved(&build(&words, &[0, 2, 2]));
        let mut words = joined(0xd503201f);
        words[11] = 0xaa0003e1; // only a newly recovered arm writes x1
        words[12] = 0x17fffff8; // back to CMP
        preserved(&build(&words, &[0, 2, 2]));
        words[11] = 0xd503201f; // unchanged on the back edge
        assert!(
            build(&words, &[0, 2, 2])
                .blocks
                .iter()
                .any(|b| b.switch.is_some())
        );
    }

    #[test]
    fn rejected_cross_block_candidate_keeps_an_independent_local_dispatch() {
        let mut words = WORDS.to_vec();
        words[8] = 0x14000004; // arm zero enters another guard
        words.extend(WORDS);
        words[12] = 0x14000001; // no local W definition
        words[15] -= 12 * 32;
        words[0] = 0x2a0003e2; // W2 is the checked first selector
        words[1] = 0x7100085f;
        words[5] = 0x3862690a;
        let g = build(&words, &[0, 2, 2]);
        assert!(g.blocks[g.index[&0x400c]].switch.is_some());
        assert!(g.blocks[g.index[&0x403c]].switch.is_none());
        assert!(!g.index.contains_key(&0x4050));
    }

    #[test]
    fn late_invalid_case_only_rolls_back_its_own_dispatch() {
        let mut words = WORDS.to_vec();
        words[8] = 0x14000004; // case zero enters an independent guard
        words.extend(WORDS);
        words[15] -= 12 * 32; // same table base from the second ADR
        words[20] = 0x17fffffb; // speculative case jumps past guard two
        let g = build(&words, &[0, 2, 2]);
        assert!(g.blocks[g.index[&0x400c]].switch.is_some());
        assert!(g.blocks[g.index[&0x403c]].switch.is_none());
        assert!(g.blocks[g.index[&0x403c]].edges.is_empty());
        assert!(!g.index.contains_key(&0x4050));
    }

    #[test]
    fn dispatch_reached_only_through_a_rejected_arm_disappears() {
        let mut words = WORDS.to_vec();
        words[8] = 0x17fffffb; // case zero bypasses the first bounds check
        words[9] = 0x14000003; // case one is the only edge to guard two
        words.extend(WORDS);
        words[15] -= 12 * 32;
        let g = build(&words, &[0, 1, 1]);
        preserved(&g);
        assert!(!g.index.contains_key(&0x4020));
        assert!(!g.index.contains_key(&0x4030));
        assert!(!g.index.contains_key(&0x403c));
    }

    #[test]
    fn scheduled_fp_immediates_and_dispatch_mask_boundary() {
        let gap = [0x1e6c100a]; // fmov d10, #0.5
        let words = scheduled(&gap, &[0xd503201f; 27], &[]);
        let g = build(&words, &[0, 2, 2]);
        let sw = g.blocks[1].switch.as_ref().unwrap();
        assert_eq!(g.blocks[1].edges, [0x4090, 0x4098]);
        assert!(sw.skip(4)); // ADR at a distance of 31
        assert!(!sw.skip(2));
        assert!(!sw.skip(5));
        preserved(&build(&scheduled(&gap, &[0xd503201f; 28], &[]), &[0, 2, 2]));
        for op in [
            0x1e260001, // fmov w1, s0 clobbers the selector
            0x1e602008, // fcmp d0, #0 clobbers NZCV
        ] {
            preserved(&build(&scheduled(&[op], &[], &[]), &[0, 2, 2]));
        }
    }

    #[test]
    fn dispatch_traces_exact_selector_copies_and_zero_extension() {
        fn copied(setup: &[u32], index: u32, known_high: bool) -> Graph {
            let mut words = scheduled(&[], setup, &[]);
            if !known_high {
                words[0] = 0xaa0003e1; // mov x1,x0. CMP W1 only restricts the low bits
            }
            words[5 + setup.len()] = 0x3860690a | (index << 16);
            build(&words, &[0, 2, 2])
        }
        for (setup, index, high) in [
            (&[0x2a0103e1][..], 1, false), // mov w1,w1
            (&[0x2a0103e3], 3, false),     // mov w3,w1
            (&[0xaa0103e3], 3, true),      // mov x3,x1 with known high bits
            (&[0x2a0103e3, 0xaa0303e4], 4, false),
            (&[0x2a0103e3, 0x52800021], 3, false), // later write to w1 preserves w3
        ] {
            let g = copied(setup, index, high);
            let sw = g.blocks[1]
                .switch
                .as_ref()
                .unwrap_or_else(|| panic!("selector {setup:x?} {index}"));
            assert_eq!(sw.index, index as Reg);
            assert!(sw.direct_guard);
            assert!(!sw.skip(4));
            assert_eq!(
                g.steps[sw.load].read(index as Reg),
                g.steps[if index == 4 { 5 } else { 4 }].written(index as Reg)
            );
        }
        for bad in [
            &[0xaa0103e3][..],         // mov x3,x1 with unknown high bits
            &[0x2a0203e3],             // wrong source
            &[0x2a0107e3],             // shifted register
            &[0x52800021, 0x2a0103e3], // clobbered source
            &[0x2a0103e3, 0x52800023], // clobbered copy
        ] {
            preserved(&copied(bad, 3, false));
        }
    }

    #[test]
    fn separated_bounds_preserve_flags_stores_and_selector() {
        let words = scheduled(&[0xf90017ff; 8], &[], &[]); // str xzr,[sp,#40]
        let g = build(&words, &[0, 2, 2]);
        let sw = g.blocks[1].switch.as_ref().unwrap();
        assert_eq!(sw.cases, [(0x4040, vec![0]), (0x4048, vec![1, 2])]);
        assert_eq!(g.steps[10].read(FLAGS), g.steps[1].written(FLAGS));
        assert_eq!(g.steps[sw.load].read(1), g.steps[0].written(1));
        for i in 2..10 {
            assert!(!sw.skip(i));
            assert!(g.steps[i].written(MEM).is_some());
            if i > 2 {
                assert_eq!(g.steps[i].read(MEM), g.steps[i - 1].written(MEM));
            }
        }
        assert_eq!(g.steps[sw.load].read(MEM), g.steps[9].written(MEM));
    }

    #[test]
    fn interleaved_dispatch_keeps_effects_and_their_dependencies() {
        let words = scheduled(
            &[0x90000018],             // adrp x24, page
            &[0xf9401e74],             // ldr x20,[x19,#56]
            &[0xf900026a, 0xf9400261], // str x10,[x19] ; ldr x1,[x19]
        );
        let g = build(&words, &[0, 2, 2]);
        let sw = g.blocks[1].switch.as_ref().unwrap();
        assert_eq!(sw.load, 7);
        assert_eq!(g.steps[sw.load].read(1), g.steps[0].written(1));
        assert!(g.steps[5].written(20).is_some());
        assert_eq!(g.steps[9].read(10), g.steps[sw.load].written(10));
        assert_eq!(g.steps[10].read(MEM), g.steps[9].written(MEM));
        // The store consumes the table row, so its load and base must
        // survive. The private ADD and BR are the only live-tail removals.
        for i in [4, 5, 7, 9, 10] {
            assert!(!sw.skip(i));
        }
        assert!(sw.skip(6) && sw.skip(8) && sw.skip(11));
    }

    #[test]
    fn clobbers_and_entries_between_cmp_and_branch_abort_recovery() {
        for gap in [
            0x3100044a, // adds w10,w2,#1 overwrites NZCV
            0x52800021, // mov w1,#1 overwrites checked index
            0xb9400261, // ldr w1,[x19]
            0xf8008c29, // str x9,[x1,#8]!
            0xd5033bbf, // dmb ish
            0xffffffff, // unknown effects
        ] {
            preserved(&build(&scheduled(&[gap], &[], &[]), &[0, 2, 2]));
        }
        for setup in [
            0xf9400268, // overwrites table base
            0xf9400261, // overwrites selector
            0xf8008c29, // writeback to selector
        ] {
            preserved(&build(&scheduled(&[], &[setup], &[]), &[0, 2, 2]));
        }
        preserved(&build(&scheduled(&[], &[], &[0xf9400269]), &[0, 2, 2])); // clobber computed target
        let mut bypass = scheduled(&[0xf90017ff], &[], &[]);
        bypass[9] = 0x17fffff9; // enters after CMP, before B.HI
        let g = build(&bypass, &[0, 2, 2]);
        preserved(&g);
        assert!(!g.index.contains_key(&0x4024));
    }

    #[test]
    fn unsafe_dispatch_and_late_alternate_entries_roll_back() {
        for table in [&[][..], &[0, 2], &[0, 2, 4], &[0, 0, 0]] {
            preserved(&build(&WORDS, table));
        }
        for (i, w) in [
            (0, 0xaa0003e1),  // cmp w1 does not constrain the top half of x1
            (2, 0x5400010c),  // signed greater-than
            (5, 0x3862690a),  // unrelated index
            (5, 0x7861690a),  // missing halfword stride
            (6, 0x8b0a0529),  // wrong target scaling
            (8, 0xffff_ffff), // no decodable instruction at a declared target
            (8, 0x17fffffe),  // newly discovered arm jumps into the dispatch
            (8, 0x17fffffb),  // or bypasses the bounds check
            (8, 0x17fffff9),  // or bypasses the zero-extending definition
        ] {
            let mut words = WORDS;
            words[i] = w;
            let g = build(&words, &[0, 2, 2]);
            preserved(&g);
            assert!(
                !g.index.contains_key(&0x4020),
                "speculative case survived {w:x}"
            );
        }
        let mut words = WORDS;
        words[0] = 0xaa0003e1;
        words[5] = 0x3861490a; // LDRB with UXTW only uses the checked low word
        assert!(build(&words, &[0, 2, 2]).blocks[1].switch.is_some());
    }

    #[test]
    fn live_table_temporaries_and_shared_case_copies_survive() {
        let mut words = WORDS;
        words[10] = 0x0b090140; // add w0,w10,w9: both temporaries are live
        let g = build(&words, &[0, 2, 2]);
        let sw = g.blocks[1].switch.as_ref().unwrap();
        assert!(!sw.skip(5) && !sw.skip(6) && sw.skip(7));
        let dest = &g.blocks[g.index[&0x4028]];
        let phis: Vec<_> = dest.phis.iter().filter(|p| p.reg != MEM).collect();
        assert_eq!(phis.len(), 2);
        let mut values = vec![String::new(); g.uses.len()];
        for (i, phi) in phis.iter().enumerate() {
            values[phi.id as usize] = format!("p{i}");
            for &(pred, id) in &phi.args {
                values[id as usize] = format!("v{}_{i}", pred.unwrap());
            }
        }
        let codes: Vec<_> = g
            .blocks
            .iter()
            .map(|b| Code {
                condition: (b.start == 0x4000).then(|| "outside()".into()),
                switch: b.switch.as_ref().map(|_| "selector()".into()),
                exit: b.edges.is_empty().then(|| "return;".into()),
                ..Code::default()
            })
            .collect();
        let source = structure(&g, &codes, &values);
        assert_eq!(source.matches("selector()").count(), 1);
        assert_eq!(source.matches("default:").count(), 1);
        assert_eq!(source.matches("(p0, p1) = (v1_0, v1_1);").count(), 1);
        assert_eq!(source.matches("(p0, p1) = (v0_0, v0_1);").count(), 1);
        assert!(source.find("case 2:").unwrap() < source.find("v1_0").unwrap());
        assert!(source.find("v1_0").unwrap() < source.find("goto L_4028;").unwrap());
    }
    #[test]
    fn sparse_labels_and_break_inside_loop_remain_distinct() {
        let mut words = WORDS;
        words[8] = 0x17fffff8; // case zero branches to the enclosing loop header
        let g = build(&words, &[0, 2, 0]);
        let sw = g.blocks[1].switch.as_ref().unwrap();
        assert_eq!(sw.cases, [(0x4020, vec![0, 2]), (0x4028, vec![1])]);
        let codes: Vec<_> = g
            .blocks
            .iter()
            .map(|b| Code {
                body: vec![format!("B{};", b.start)],
                condition: (b.start == 0x4000).then(|| "outside()".into()),
                switch: b.switch.as_ref().map(|_| "selector()".into()),
                exit: b.edges.is_empty().then(|| "return;".into()),
                ..Code::default()
            })
            .collect();
        let source = structure(&g, &codes, &vec![String::new(); g.uses.len()]);
        assert!(source.contains("while (true)"), "{source}");
        let arm = source.split_once("case 1:").unwrap().1;
        assert!(arm.trim_start().starts_with("goto L_4028;"), "{source}");
        assert!(source.contains("L_4028:"), "{source}");
    }
    #[test]
    fn private_case_bodies_keep_shared_labels_and_edge_specific_copies() {
        let mut words = WORDS[..11].to_vec();
        words[2] = 0x54000148; // b.hi join
        words[9] = 0x14000003; // case 0,2: b join
        words.extend([0x14000001, 0xd65f03c0]); // case 1: b join; join: ret

        let render = |words: &[u32], bytes: &[u8]| {
            let g = build(words, bytes);
            let join = &g.blocks[g.index[&0x4030]];
            let mut names = vec![String::new(); g.uses.len()];
            for phi in &join.phis {
                if phi.reg == 0 {
                    names[phi.id as usize] = "result".into();
                    for &(p, id) in &phi.args {
                        names[id as usize] = format!("v{:X}", g.blocks[p.unwrap()].start);
                    }
                }
            }
            let codes: Vec<_> = g
                .blocks
                .iter()
                .map(|b| Code {
                    body: vec![format!("work_{:X}();", b.start)],
                    condition: (b.start == 0x4000).then(|| "outside()".into()),
                    switch: b.switch.as_ref().map(|_| "selector()".into()),
                    exit: b.edges.is_empty().then(|| "return finish();".into()),
                    ..Code::default()
                })
                .collect();
            structure(&g, &codes, &names)
        };
        let code = render(&words, &[0, 2, 0]);
        let lines = code.split_whitespace().collect::<Vec<_>>().join(" ");
        assert!(lines.contains("case 0: case 2: work_4020(); result = v4020; break; case 1: work_4028(); result = v4028; break;"), "{code}");
        assert_eq!(code.matches("work_4030();").count(), 1);
        assert_eq!(code.matches("selector()").count(), 1);
        assert!(!code.contains("goto"), "{code}");
        let direct = render(&words, &[0, 2, 4]);
        assert!(
            direct
                .split_whitespace()
                .collect::<Vec<_>>()
                .join(" ")
                .contains("case 2: result = v400C; break;"),
            "{direct}"
        );

        // An additional entrance to case 1 must leave that case reachable.
        words[2] = WORDS[2];
        let shared = render(&words, &[0, 2, 0]);
        assert!(
            shared.contains("goto L_4028;") && shared.contains("L_4028:"),
            "{shared}"
        );
    }

    #[test]
    fn only_identical_low_word_guards_may_become_the_default() {
        let mut words = WORDS[..11].to_vec();
        words[2] = 0x54000148; // b.hi join
        words[9] = 0x14000003;
        words.extend([0x14000001, 0xd65f03c0]);
        let render = |words: &[u32], side_effect: bool| {
            let g = build(words, &[0, 2, 4]);
            let mut names = vec![String::new(); g.uses.len()];
            let join = &g.blocks[g.index[&g.blocks[0].edges[0]]];
            for phi in &join.phis {
                if phi.reg == 0 {
                    names[phi.id as usize] = "result".into();
                    for &(p, id) in &phi.args {
                        names[id as usize] = if p.is_some_and(|i| i < 2) {
                            "original".into()
                        } else {
                            format!("v{}", p.unwrap())
                        };
                    }
                }
            }
            let codes: Vec<_> = g
                .blocks
                .iter()
                .map(|b| Code {
                    body: if side_effect && b.switch.is_some() {
                        vec!["store();".into()]
                    } else {
                        vec![]
                    },
                    condition: (b.start == 0x4000).then(|| "outside()".into()),
                    switch: b.switch.as_ref().map(|_| "selector()".into()),
                    exit: b.edges.is_empty().then(|| "return finish();".into()),
                    ..Code::default()
                })
                .collect();
            structure(&g, &codes, &names)
                .split_whitespace()
                .collect::<Vec<_>>()
                .join(" ")
        };
        let code = render(&words, false);
        assert!(
            code.contains("case 2: result = original; break; default: result = original; break;"),
            "{code}"
        );
        assert!(!code.contains("outside()"));
        let side = render(&words, true);
        assert!(
            side.contains("outside()") && side.contains("store(); switch"),
            "{side}"
        );
        // MOV W3,W1 then MOV X4,X3. The two-copy dispatch still
        // selects the original low word and preserves both join copies.
        let mut copied = words.clone();
        copied[2] += 2 * 32; // move the B.HI target past both MOVs
        copied[5] = 0x3864690a; // ldrb w10,[x8,x4]
        copied.splice(4..4, [0x2a0103e3, 0xaa0303e4]);
        assert_eq!(render(&copied, false), code);
        assert_eq!(render(&copied, true), side);
        copied[1] |= 1 << 31;
        assert!(render(&copied, false).contains("outside()"));

        words[1] |= 1 << 31; // An unsigned 64-bit comparison does not test (uint)index.
        assert!(render(&words, false).contains("outside()"));
    }
    #[test]
    fn pre_branch_copy_must_be_reached_from_the_tested_value() {
        let mut v = scheduled(&[0x2a0103e3, 0xf90003e3], &[], &[]);
        v[0] = 0xaa0003e1; // incoming X1 upper half is unknown
        v[7] = 0x3863690a; // ldrb w10,[x8,x3]
        let g = build(&v, &[0, 2, 2]);
        let sw = g.blocks[1].switch.as_ref().unwrap();
        assert_eq!(sw.index, 3);
        assert_eq!(g.steps[sw.load].read(3), g.steps[2].written(3));
        assert_eq!(g.steps[sw.load].read(MEM), g.steps[3].written(MEM));
        assert!(sw.direct_guard && !sw.skip(2) && !sw.skip(3));
        for (i, word) in [
            (2, 0xaa0103e3), // X copy preserves unknown upper bits
            (2, 0x2a0203e3), // different source
            (3, 0x2a0203e3), // late write
            (3, 0x3100044a), // NZCV
            (10, 0x17fffff8),
        ] {
            // alternate entry bypasses CMP
            let mut bad = v.clone();
            bad[i] = word;
            preserved(&build(&bad, &[0, 2, 2]));
        }
    }
    #[test]
    fn conditional_link_save_and_fp_arithmetic_stay_on_the_dispatch_edge() {
        let mut v = scheduled(&[], &[0xf81f0ffe], &[0x1e2e1960, 0x1e2d1941]);
        let g = build(&v, &[0, 2, 2]);
        let sw = g.blocks[1].switch.as_ref().unwrap();
        assert!(!sw.skip(4) && !sw.skip(8) && !sw.skip(9));
        assert!(g.steps[4].written(crate::graph::SP).is_some());
        assert_eq!(g.steps[sw.load].read(MEM), g.steps[4].written(MEM));
        assert!(g.steps[8].written(32).is_some() && g.steps[9].written(33).is_some());
        for bad in [0xf81f0c3e, 0xf8010ffe, 0xf81f8ffe, 0xf81f0fe1] {
            v[4] = bad;
            preserved(&build(&v, &[0, 2, 2]));
        }
    }
}
