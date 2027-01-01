//! A W selector can be saved twice, once as W and once zero-extended
//! into a different X slot. Never infer equality just from the bounds.
use super::*;
use crate::graph::SP;

type Calls<'a> = dyn Fn(u64, Option<Reg>) -> bool + 'a;

fn borrow(steps: &[Step], end: i64, limit: i64, calls: &Calls<'_>) -> bool {
    let w = steps[0].ins.word;
    let r = (w & 31) as u8;
    let off = i64::from((w >> 10) & 4095);
    if w & 0xffc0_03e0 != 0x9100_03e0 || off < end || off >= limit || r >= 8 {
        return false;
    }
    for s in steps.iter().skip(1).take(8) {
        if let Flow::Call(t) = s.ins.flow {
            return calls(t, Some(r)) && s.written(r).is_some();
        }
        if s.ins.flow != Flow::Next || s.written(r).is_some() || s.read(r).is_some() {
            return false;
        }
    }
    false
}

fn copy(prior: &[Step], store: u32, source: i64) -> bool {
    let [.., ldr, cmp, mov] = prior else {
        return false;
    };
    let reg = ldr.ins.word & 31;
    reg != 31
        && store & 31 != 31
        && ldr.ins.word == 0xb940_03e0 | ((source as u32 / 4) << 10) | reg
        && cmp.ins.word & 0xffc0_03ff == 0x7100_001f | (reg << 5)
        && mov.ins.word == 0x2a00_03e0 | (reg << 16) | (store & 31)
}

pub(super) fn prove(
    blocks: &[Block],
    steps: &[Step],
    guard: usize,
    cmp: u64,
    store: u32,
    calls: &Calls<'_>,
) -> Option<()> {
    if steps.len() > 8192 || blocks.len() > 2048 || !blocks[0].preds.is_empty() {
        return None;
    }
    let frame = steps.first()?.ins.word;
    let limit = i64::from((frame >> 10) & 4095);
    if frame & 0xffc0_03ff != 0xd100_03ff || limit % 16 != 0 {
        return None;
    }
    let r = (store & 31) as u8;
    let g = &steps[blocks[guard].ops.clone()];
    let i = g.iter().position(|s| s.ins.pc == cmp)?;
    if g[i].ins.word & 0xffc0_03ff != 0x7100_001f | (u32::from(r) << 5) {
        return None;
    }
    let checked = g[..i].iter().rposition(|s| s.written(r).is_some())?;
    let ldr = g[checked].ins.word;
    if ldr & 0xffc0_03ff != 0xb940_03e0 | u32::from(r) {
        return None;
    }
    let source = i64::from((ldr >> 10) & 4095) * 4;
    let dest = i64::from((store >> 10) & 4095) * 8;
    let end = (source + 4).max(dest + 8);
    if end > limit || source < dest + 8 && dest < source + 4 {
        return None;
    }
    // Check every possible predecessor, including cases discovered from
    // other tables. The entire frame must stay fixed and the prefix
    // containing both slots must never be exposed through a pointer.
    let mut pending = vec![(guard, true)];
    let mut seen = std::collections::HashSet::new();
    let mut found = false;
    while let Some((n, mut need)) = pending.pop() {
        if !seen.insert((n, need)) {
            continue;
        }
        let b = &blocks[n];
        let ops = &steps[b.ops.clone()];
        for (k, s) in ops.iter().enumerate().rev() {
            let op = &s.ins;
            if n == 0 && k == 0 {
                continue;
            }
            if op.mnemonic == ".word" || s.written(SP).is_some() {
                return None;
            }
            match op.flow {
                Flow::CallIndirect => return None,
                Flow::Call(t) if need && !calls(t, None) => return None,
                _ => {}
            }
            if s.read(SP).is_none() {
                continue;
            }
            let Some(m) = &op.memory else {
                if !borrow(&ops[k..], end, limit, calls) {
                    return None;
                }
                continue;
            };
            if m.base != "sp" || m.index.is_some() || m.writeback || m.post_index {
                return None;
            }
            if !need || s.written(super::super::MEM).is_none() {
                continue;
            }
            let (width, count) = crate::stack::layout(op)?;
            let end = m.offset + width * count as i64;
            if m.offset < source + 4 && source < end {
                return None;
            }
            if m.offset < dest + 8 && dest < end {
                if n == guard && k >= checked
                    || m.offset != dest
                    || op.word & 0xffff_ffe0 != store & 0xffff_ffe0
                    || !copy(&ops[..k], op.word, source)
                {
                    return None;
                }
                need = false;
                found = true;
            }
        }
        if need && (n == 0 || b.preds.is_empty()) {
            return None;
        }
        pending.extend(b.preds.iter().map(|&pred| (pred, need)));
    }
    found.then_some(())
}
