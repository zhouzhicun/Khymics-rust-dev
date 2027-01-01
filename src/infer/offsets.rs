//! Prove a byte displacement and its paired element counter at the same
//! loop header. Keep the original definitions for all non-array uses.
use super::*;
use crate::graph::{Block, FLAGS, Phi};

fn step<'g>(g: &'g Graph, b: usize, p: &Phi) -> Option<&'g Step> {
    let input = p.args.iter().find(|(k, _)| *k == Some(b))?.1;
    g.steps[g.blocks[b].ops.clone()]
        .iter()
        .rev()
        .take(32)
        .find(|s| s.written(p.reg) == Some(input))
}

fn recurrence(
    g: &Graph,
    p: &Phi,
    entry: usize,
    latch: usize,
    start: u32,
    stride: u32,
) -> Option<bool> {
    if p.reg >= SP || p.args.len() != 2 {
        return None;
    }
    let init = step(g, entry, p)?.ins.word;
    if !(init & 0x7fff_ffe0 == 0x5280_0000 | start << 5
        || start == 0 && init & 0x7fff_ffe0 == 0x2a1f_03e0)
    {
        return None;
    }
    let s = step(g, latch, p)?;
    let word = s.ins.word;
    (word & 0x7fff_fc00 == 0x1100_0000 | stride << 10 && s.read(((word >> 5) & 31) as u8)? == p.id)
        .then_some(word >> 31 == 1)
}

fn checked(g: &Graph, b: &Block, idx: Id) -> bool {
    let [.., cmp, br] = &g.steps[b.ops.clone()] else {
        return false;
    };
    // Even without knowing the comparison limit, MAX_UINT32 cannot
    // follow the fallthrough of B.HS comparing unsigned W registers.
    // Consequently adding one on the latch cannot wrap the index.
    cmp.ins.word & 0xffe0_fc1f == 0x6b00_001f
        && cmp.read(((cmp.ins.word >> 5) & 31) as u8) == Some(idx)
        && cmp.written(FLAGS).is_some()
        && cmp.written(FLAGS) == br.read(FLAGS)
        && br.ins.word & 0xff00_001f == 0x5400_0002
        && b.edges.len() == 2
        && b.edges[0] != b.edges[1]
        && b.edges[1] == br.ins.pc + 4
}

impl Analysis {
    pub(super) fn track_offsets(&mut self, g: &Graph) {
        for (i, h) in g.blocks.iter().enumerate() {
            let &[a, b] = h.preds.as_slice() else {
                continue;
            };
            let (entry, latch) = (a.min(b), a.max(b));
            if entry >= i
                || latch <= i
                || latch - i > 12
                || !(2..=32).contains(&h.phis.len())
                || !(i + 1..=latch).all(|k| {
                    g.blocks[k].preds == [k - 1]
                        && g.blocks[k - 1].edges.last() == Some(&g.blocks[k].start)
                })
            {
                continue;
            }
            // An index in *elements* can include four header words.
            // Require X-wide increment and subtraction, with the latter
            // dominating every use of the cursor. The unsigned guard
            // excludes UINT_MAX at the latch, so the low W comparison
            // also bounds the computed X index on subsequent iterations.
            for cursor in &h.phis {
                if recurrence(g, cursor, entry, latch, 4, 1) != Some(true) {
                    continue;
                }
                let Some(sub) = g.steps[h.ops.clone()]
                    .iter()
                    .take(16)
                    .find(|s| s.read(cursor.reg) == Some(cursor.id))
                else {
                    continue;
                };
                let w = sub.ins.word;
                if w & 0xffff_fc00 != 0xd100_1000
                    || sub.read(((w >> 5) & 31) as u8) != Some(cursor.id)
                    || w & 31 == 31
                {
                    continue;
                }
                let Some(id) = sub.written((w & 31) as u8) else {
                    continue;
                };
                if g.blocks[i..latch].iter().any(|b| checked(g, b, id)) {
                    self.offsets.insert((cursor.id, 3), id);
                }
            }
            let mut counters = h.phis.iter().filter(|p| {
                recurrence(g, p, entry, latch, 0, 1).is_some()
                    && g.blocks[i..latch].iter().any(|b| checked(g, b, p.id))
            });
            let Some(counter) = counters.next() else {
                continue;
            };
            if counters.next().is_some() {
                continue;
            }
            for cursor in &h.phis {
                // References on AArch64 occupy eight bytes. W-register
                // pointer arithmetic could overflow independently.
                if recurrence(g, cursor, entry, latch, 32, 8) == Some(true) {
                    self.offsets.insert((cursor.id, 0), counter.id);
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    fn proves(words: [u32; 10]) -> bool {
        let bytes: Vec<_> = words.into_iter().flat_map(u32::to_le_bytes).collect();
        let g = Graph::build(0x1000, &bytes, |_| 0, 1).unwrap();
        let mut facts = Analysis::default();
        facts.track_offsets(&g);
        !facts.offsets.is_empty()
    }
    #[test]
    fn cursor_needs_exact_initial_values_steps_and_a_guard_that_prevents_wrap() {
        let code = [
            0x2a1f03e1, 0x52800402, 0x6b03003f, 0x540000c2, 0xf8626800, 0x11000421, 0x91002042,
            0x6b03003f, 0x54ffff4b, 0xd65f03c0,
        ];
        assert!(proves(code));
        for (idx, v) in [
            (0, 0x52800021),
            (1, 0x52800302),
            (2, 0xeb03003f),
            (3, 0x540000c8),
            (5, 0x11000821),
            (6, 0x11002042),
            (6, 0x91001042),
            (6, 0x91002082),
        ] {
            let mut bad = code;
            bad[idx] = v;
            assert!(!proves(bad), "{idx}");
        }
    }

    #[test]
    fn reference_cursor_requires_x_width_and_a_checked_unbiased_counter() {
        let code = [
            0x52800082, // mov w2,#4
            0xd503201f, 0xd1001041, // sub x1,x2,#4
            0x6b03003f, // cmp w1,w3
            0x540000a2, // b.hs exit
            0xf8627800, // ldr x0,[x0,x2,lsl #3]
            0x91000442, // add x2,x2,#1
            0xd503201f, 0x17fffffa, // b loop
            0xd65f03c0,
        ];
        assert!(proves(code));
        for (idx, word) in [
            (0, 0x52800062), // initial value 3
            (2, 0x51001041), // truncating subtraction
            (2, 0xd1000c41), // different adjustment
            (3, 0x6b03005f), // checks the cursor instead of index
            (4, 0x540000a8), // B.HI permits UINT_MAX
            (6, 0x11000442), // W update wraps independently
            (6, 0x91000842), // increments by two
            (1, 0xb4000080), // branch bypasses subtraction and guard
        ] {
            let mut bad = code;
            bad[idx] = word;
            assert!(!proves(bad), "{idx} {word:x}");
        }
    }
}
