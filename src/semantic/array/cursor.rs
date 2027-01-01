//! A pointer-width cursor may include the header in units of elements.
//! A guard proves an unbiased index for a *particular* load. Unlike a
//! loop recurrence, this fact must not propagate onto sibling paths.
use crate::graph::{FLAGS, Graph, Id, Reg};
use std::collections::HashMap;

fn guard(g: &Graph, at: usize) -> Option<(Id, Id, Id)> {
    let [.., len, cmp, br] = g.steps.get(..at)? else {
        return None;
    };
    if br.ins.word & 0xff00_001f != 0x5400_0002
        || cmp.ins.word & 0xffe0_fc1f != 0xeb00_001f
        || len.ins.word & 0xffff_fc00 != 0xb940_1800
        || cmp.written(FLAGS)? != br.read(FLAGS)?
        || len.written((len.ins.word & 31) as Reg)?
            != cmp.read(((cmp.ins.word >> 16) & 31) as Reg)?
    {
        return None;
    }
    let base = len.read(((len.ins.word >> 5) & 31) as Reg)?;
    let counter = cmp.read(((cmp.ins.word >> 5) & 31) as Reg)?;
    let sub = g.steps[..at - 3]
        .iter()
        .rev()
        .take(128)
        .find(|s| s.outputs.iter().any(|&(_, id)| id == counter))?;
    // SUB Xindex,Xcursor,#4. The 64-bit comparison against the
    // zero-extended array length excludes arithmetic wraparound.
    if sub.ins.word & 0xffff_fc00 != 0xd100_1000 {
        return None;
    }
    Some((base, counter, sub.read(((sub.ins.word >> 5) & 31) as Reg)?))
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum CheckedIndex {
    Unbiased(Id),
    Last { base: Id, length: Id },
}

// In the upper half of a register, length + (-1) undergoes 32-bit
// arithmetic. ASR #30 sign-extends that result and scales it by four.
// Only the fallthrough of a zero check on this same length may use it.
fn tail(g: &Graph, pred: usize, b: usize) -> Option<(u64, CheckedIndex)> {
    let [.., len, br] = &g.steps[g.blocks[pred].ops.clone()] else {
        return None;
    };
    if br.ins.word & 0xff00_0000 != 0x3400_0000 || len.ins.word & 0xffff_fc00 != 0xf940_0c00 {
        return None;
    }
    let [minus, high, addr, load, ..] = &g.steps[g.blocks[b].ops.clone()] else {
        return None;
    };
    if minus.ins.word & 0xffff_ffe0 != 0xb260_7fe0
        || high.ins.word & 0xffe0_fc00 != 0x8b00_8000
        || addr.ins.word & 0xffe0_fc00 != 0x8b80_7800
        || load.ins.word & 0xffff_fc00 != 0xb940_2000
    {
        return None;
    }
    let dst = |s: &crate::graph::Step| s.written((s.ins.word & 31) as Reg);
    let lhs = |s: &crate::graph::Step| s.read(((s.ins.word >> 5) & 31) as Reg);
    let rhs = |s: &crate::graph::Step| s.read(((s.ins.word >> 16) & 31) as Reg);
    let (base, length) = (lhs(len)?, dst(len)?);
    if length != br.read((br.ins.word & 31) as Reg)?
        || length != rhs(high)?
        || base != lhs(addr)?
        || dst(minus)? != lhs(high)?
        || dst(high)? != rhs(addr)?
        || dst(addr)? != lhs(load)?
        || [minus, high, addr]
            .iter()
            .any(|s| dst(s).is_none_or(|id| g.uses[id as usize] != 1))
    {
        return None;
    }
    Some((load.ins.pc, CheckedIndex::Last { base, length }))
}

pub(crate) fn checked_subscripts(g: &Graph) -> HashMap<u64, CheckedIndex> {
    let mut out = HashMap::new();
    for (i, b) in g.blocks.iter().enumerate().skip(1) {
        let &[p] = b.preds.as_slice() else { continue };
        let pred = &g.blocks[p];
        if pred.ops.len() < 2
            || pred.edges.len() != 2
            || pred.edges[1] != b.start
            || pred.edges[0] == b.start
            || g.steps[pred.ops.end - 1].ins.pc + 4 != b.start
        {
            continue;
        }
        if let Some((pc, index)) = tail(g, p, i) {
            out.insert(pc, index);
            continue;
        }
        if pred.ops.len() < 3 {
            continue;
        }
        let Some((base, counter, cursor)) = guard(g, pred.ops.end) else {
            continue;
        };
        for s in &g.steps[b.ops.clone()] {
            let w = s.ins.word;
            // LDR Xt,[Xarray,Xcursor,LSL #3]. The nominal element
            // type and actual stride are still checked by array_access.
            if w & 0xffe0_fc00 == 0xf860_7800
                && s.read(((w >> 5) & 31) as Reg) == Some(base)
                && s.read(((w >> 16) & 31) as Reg) == Some(cursor)
            {
                out.insert(s.ins.pc, CheckedIndex::Unbiased(counter));
            }
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    fn checked(words: [u32; 8]) -> bool {
        let bytes = words
            .into_iter()
            .flat_map(u32::to_le_bytes)
            .collect::<Vec<_>>();
        let g = Graph::build(0x1000, &bytes, |_| 0, 1).unwrap();
        checked_subscripts(&g).get(&0x1018).copied()
            == g.steps[0].written(25).map(CheckedIndex::Unbiased)
    }
    #[test]
    fn tail_requires_same_array_nonempty_and_exact_scaled_subtraction() {
        let code = [
            0xf9400d09u32,
            0x340000a9,
            0xb2607fea,
            0x8b098149,
            0x8b897908,
            0xb9402108,
            0xd65f03c0,
        ];
        let last = |words: [u32; 7]| {
            let bytes = words
                .into_iter()
                .flat_map(u32::to_le_bytes)
                .collect::<Vec<_>>();
            let g = Graph::build(0x1000, &bytes, |_| 0, 1).unwrap();
            checked_subscripts(&g).get(&0x1014).copied()
                == Some(CheckedIndex::Last {
                    base: 8,
                    length: g.steps[0].written(9).unwrap(),
                })
        };
        assert!(last(code));
        for (k, word) in [
            (0, 0xf9400d29),
            (1, 0x350000a9),
            (1, 0x340000aa),
            (2, 0xb2607bea),
            (3, 0x8b098549),
            (3, 0x8b0b8149),
            (4, 0x8b497908),
            (4, 0x8b897d08),
            (5, 0xf9401108),
            (5, 0xb9402508),
            (5, 0xb9402148),
        ] {
            let mut bad = code;
            bad[k] = word;
            assert!(!last(bad), "accepted {word:x}");
        }
    }
    #[test]
    fn exact_wide_fallthrough_guard_proves_only_the_matching_read() {
        let code = [
            0xd1001319, 0xd503201f, 0xb9401909, 0xeb09033f, 0x54000062, 0xd503201f, 0xf8787915,
            0xd65f03c0,
        ];
        assert!(checked(code));
        for (k, word) in [
            (0, 0x51001319), // W truncation
            (0, 0xd1001719), // different bias
            (0, 0xd1001339), // wrong input
            (1, 0x91000718), // cursor changed
            (1, 0x91000739), // counter changed
            (2, 0xb9401a89), // different array
            (2, 0xb9401d09), // wrong header
            (3, 0x6b09033f), // W comparison
            (3, 0xeb0a033f), // different limit
            (4, 0x54000068), // hi
            (4, 0x54000042), // alternative edge enters at load
            (5, 0x91000508), // base changed
            (6, 0xf8786915), // unscaled
            (6, 0xf8785915), // UXTW
        ] {
            let mut bad = code;
            bad[k] = word;
            assert!(!checked(bad), "accepted {word:x}");
        }
    }
}
