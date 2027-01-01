//! Fold a pair of lockstep array cursor and index phis only at a
//! bounds-checked, typed call. The machine graph and its guards stay intact.
use super::*;
use crate::{
    graph::{Block, Phi, SP},
    infer::{Access, Analysis},
};
use std::collections::{HashMap, HashSet};

pub(super) type Cursors = HashMap<Id, (Id, Id)>;

fn input(p: &Phi, pred: usize) -> Option<Id> {
    p.args.iter().find(|(i, _)| *i == Some(pred)).map(|v| v.1)
}

fn definition(steps: &[Step], id: Id) -> Option<&Step> {
    steps
        .iter()
        .rev()
        .take(32)
        .find(|s| s.outputs.iter().any(|&(_, v)| v == id))
}

pub(super) fn advance(p: &Phi, latch: usize, steps: &[Step], stride: i64) -> Option<Id> {
    let next = input(p, latch)?;
    let s = definition(steps, next)?;
    // Unshifted ADD Xd, Xn, #stride. No 32-bit truncation or flag update.
    (s.ins.word & 0xffc0_0000 == 0x9100_0000
        && i64::from((s.ins.word >> 10) & 4095) == stride
        && s.read(((s.ins.word >> 5) & 31) as Reg) == Some(p.id))
    .then_some(next)
}

pub(super) fn checked_index(
    g: &Graph,
    m: &Model<'_>,
    a: &Analysis,
    b: &Block,
    base: Id,
    from_zero: bool,
) -> Option<Id> {
    let [.., load, cmp, br] = &g.steps[b.ops.clone()] else {
        return None;
    };
    if br.ins.word & 0xff00_001f != 0x5400_0002 // b.hs
        || cmp.written(FLAGS)? != br.read(FLAGS)?
        || !matches!(load.ins.mnemonic.as_str(),"ldr"|"ldur")
        || reg(load.ins.operands.first()?)? != ((cmp.ins.word>>16)&31) as Reg
    {
        return None;
    }
    let len = reg(load.ins.operands.first()?)?;
    let (bytes, 1) = crate::stack::layout(&load.ins)? else {
        return None;
    };
    if !checked_width(cmp.ins.word, bytes, from_zero)
        || load.written(len)? != cmp.read(len)?
        || !matches!(a.access(m,load,0,bytes)?,Access::Length(id) if id==base)
    {
        return None;
    }
    cmp.read(((cmp.ins.word >> 5) & 31) as Reg)
}

// A W comparison only constrains the low half. In the cursor store
// proof a zero seed and a unit increment on the successful edge keep
// the entire counter in range by induction, including the final update.
fn checked_width(word: u32, bytes: i64, from_zero: bool) -> bool {
    match word & 0xffe0_fc1f {
        0xeb00_001f => matches!(bytes, 4 | 8),
        0x6b00_001f => from_zero && bytes == 4,
        _ => false,
    }
}

#[cfg(test)]
#[test]
fn narrow_bounds_check_needs_a_bounded_counter_and_matching_length() {
    assert!(checked_width(0xeb0802df, 8, false));
    assert!(checked_width(0x6b0802df, 4, true));
    assert!(!checked_width(0x6b0802df, 4, false));
    assert!(!checked_width(0x6b0802df, 8, true));
    assert!(!checked_width(0x6b0806df, 4, true)); // shifted rhs
}

struct Proof<'a> {
    g: &'a Graph,
    m: &'a Model<'a>,
    a: &'a Analysis,
    head: usize,
    entry: usize,
    latch: usize,
}

impl Proof<'_> {
    fn cursor(&self, p: &Phi) -> Option<(Id, Id, [Id; 3])> {
        let Self {
            g,
            m,
            a,
            head,
            entry,
            latch,
        } = *self;
        if p.reg >= SP || p.args.len() != 2 || g.uses[p.id as usize] != 2 {
            return None;
        }
        let incoming = input(p, entry)?;
        let pre = &g.steps[g.blocks[entry].ops.clone()];
        let init = definition(pre, incoming)?;
        if init.ins.word & 0xffff_fc00 != 0x9100_8000 || g.uses[incoming as usize] != 1 {
            return None;
        }
        let base = a.root(init.read(((init.ins.word >> 5) & 31) as Reg)?);
        let array = m.info(a.ty(base)? as u32)?;
        if array.kind != 0x1d || array.by_ref {
            return None;
        }
        let elem = m.native.type_at(array.data)?;
        if elem.by_ref || !crate::layout::closed_element(m, elem) {
            return None;
        }
        let steps = &g.steps[g.blocks[latch].ops.clone()];
        let next = advance(p, latch, steps, crate::layout::width(m, elem)?)?;
        if g.uses[next as usize] != 1 {
            return None;
        }
        // The explicit bounds check must dominate the call on each iteration.
        let index = g.blocks[head..latch]
            .iter()
            .find_map(|b| checked_index(g, m, a, b, base, false))?;
        let counter = g.blocks[head]
            .phis
            .iter()
            .find(|c| c.id == index && c.args.len() == 2)?;
        let start = definition(pre, input(counter, entry)?)?;
        if !matches!(
            start.ins.word & !31,
            0xaa1f_03e0 | 0x2a1f_03e0 | 0x5280_0000 | 0xd280_0000
        ) {
            return None;
        }
        advance(counter, latch, steps, 1)?;
        // Only the increment and a single direct ABI argument may observe
        // this cursor. A MOV can carry the address, but no arithmetic may.
        for call in steps {
            let Flow::Call(target) = call.ins.flow else {
                continue;
            };
            for &(r, v) in &call.inputs {
                if r >= 8 || a.root(v) != p.id || g.uses[v as usize] != 1 {
                    continue;
                }
                let copy = definition(steps, v)?;
                if copy.ins.word & 0xffe0_ffe0 != 0xaa00_03e0 || copy.read(p.reg) != Some(p.id) {
                    return None;
                }
                let mid = m.unique(target)?;
                let method = m.md.methods.get(mid)?;
                let (_, name, ty) = m.params(method).into_iter().find(|arg| arg.0 == r)?;
                let formal = m.info(ty as u32)?;
                let receiver = name == "this" && formal.kind == 0x11;
                if (!receiver && !formal.by_ref)
                    || elem.kind != formal.kind
                    || elem.data != formal.data
                {
                    return None;
                }
                return Some((base, index, [incoming, next, v]));
            }
        }
        None
    }
}

pub(super) fn plan(g: &Graph, m: &Model<'_>, a: &Analysis, consumed: &mut HashSet<Id>) -> Cursors {
    let mut cursors = Cursors::new();
    for (head, b) in g.blocks.iter().enumerate() {
        if b.phis.len() < 2 || b.preds.len() != 2 {
            continue;
        }
        let entry = b.preds[0].min(b.preds[1]);
        let latch = b.preds[0].max(b.preds[1]);
        if entry >= head || latch <= head || latch - head > 8 || g.blocks[latch].ops.len() > 32 {
            continue;
        }
        // Single entry, one back edge, only the guarded fallthrough chain
        // reaches the call. Extra incoming paths could bypass a range test.
        if (head..latch).any(|i| {
            let next = &g.blocks[i + 1];
            next.preds != [i] || g.blocks[i].edges.len() != 2 || g.blocks[i].edges[1] != next.start
        }) {
            continue;
        }
        let proof = Proof {
            g,
            m,
            a,
            head,
            entry,
            latch,
        };
        for p in &b.phis {
            if let Some((base, index, private)) = proof.cursor(p) {
                cursors.insert(p.id, (base, index));
                consumed.extend(private);
            }
        }
    }
    cursors
}
