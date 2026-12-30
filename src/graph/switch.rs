//! Recover bounded, relative AArch64 jump tables. The machine instructions
//! stay in SSA, including the selector read and any live address arithmetic.
use super::{Block, Id, Reg, Step, bit, reg};
use crate::arm64::{Flow, Instruction};
use std::collections::HashMap;

#[derive(Clone)]
pub struct Switch {
    pub load: usize,
    pub index: Reg,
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

pub(super) struct Candidate {
    proof: u64,
    start: u64,
    branch: u64,
    data: Switch,
}
impl Candidate {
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
    ) -> Option<(usize, Switch)> {
        let i = *index.get(&self.start)?;
        let b = &blocks[i];
        for pc in self.targets() {
            let target = &blocks[*index.get(&pc)?];
            if steps.get(target.ops.start)?.ins.mnemonic == ".word" {
                return None;
            }
        }
        let prev = blocks.get(i.checked_sub(1)?)?;
        if b.start != self.start
            || b.preds != [i - 1]
            || prev.start > self.proof
            || prev.edges.len() != 2
            || prev.edges[0] == b.start
            || prev.edges[1] != b.start
            || steps.get(b.ops.end.checked_sub(1)?)?.ins.pc != self.branch
        {
            return None;
        }
        let mut sw = self.data;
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
fn definition(ins: &[Option<Instruction>], start: usize, end: usize, r: Reg) -> Option<usize> {
    if r == 31 {
        return None;
    }
    for i in (start..end).rev() {
        let op = ins[i].as_ref()?;
        if op.flow != Flow::Next || op.mnemonic == ".word" {
            return None;
        }
        if op.register_masks().1 & bit(r) != 0 {
            return Some(i);
        }
    }
    None
}

struct Dispatch<'a> {
    ins: &'a [Option<Instruction>],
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
        let mut op = self.ins[pos].as_ref()?;
        let mut off = 0;
        if op.word & 0xff80_0000 == 0x9100_0000 {
            off = u64::from((op.word >> 10) & 0xfff) << (12 * ((op.word >> 22) & 1));
            let page = self.def(pos, rn(op.word))?;
            op = self.ins[page].as_ref()?;
        }
        if !matches!(op.mnemonic.as_str(), "adr" | "adrp") {
            return None;
        }
        u64::from_str_radix(op.operands.get(1)?.strip_prefix("#0x")?, 16)
            .ok()?
            .checked_add(off)
    }
}

pub(super) fn recognize<'a>(
    ins: &[Option<Instruction>],
    branch: usize,
    entry: u64,
    end: u64,
    table: &impl Fn(u64, usize) -> Option<&'a [u8]>,
    budget: &mut usize,
) -> Option<Candidate> {
    let br = ins[branch].as_ref()?;
    if br.word & 0xffff_fc1f != 0xd61f_0000 {
        return None;
    }
    let guard = (branch.saturating_sub(16)..branch)
        .rev()
        .find(|&p| !matches!(ins[p].as_ref().map(|i| i.flow), Some(Flow::Next)))?;
    let cmp = guard.checked_sub(1)?;
    let test = ins[cmp].as_ref()?;
    let check = ins[guard].as_ref()?;
    // CMP Wn/Xn, #limit, followed by B.HI (inclusive) or B.HS (exclusive).
    if test.word & 0x7fc0_001f != 0x7100_001f {
        return None;
    }
    let limit = ((test.word >> 10) & 0xfff) as usize;
    let count = match check.word & 0xff00_001f {
        0x5400_0008 => limit + 1,
        0x5400_0002 => limit,
        _ => return None,
    };
    if !(2..=4096).contains(&count) {
        return None;
    }
    let index = rn(test.word);
    let mut d = Dispatch {
        ins,
        start: guard + 1,
        branch,
        mask: 1,
    };
    let add = d.def(branch, rn(br.word))?;
    let sum = ins[add].as_ref()?.word;
    let shift = (sum >> 10) & 63;
    if sum & 0xffe0_0000 != 0x8b00_0000 || !matches!(shift, 0 | 2) {
        return None;
    }
    let anchor = d.address(add, rn(sum))?;
    let load = d.def(add, rm(sum))?;
    let word = ins[load].as_ref()?.word;
    // Integer LDRB/H/W or sign-extended LDRSB/H/SW into X, register
    // offset form only. Stride must match the exact element width.
    let (width, signed) = match word & 0xffe0_0c00 {
        0x3860_0800 => (1, false),
        0x7860_0800 => (2, false),
        0xb860_0800 => (4, false),
        0x38a0_0800 => (1, true),
        0x78a0_0800 => (2, true),
        0xb8a0_0800 => (4, true),
        _ => return None,
    };
    let extend = (word >> 13) & 7;
    if rm(word) != index
        || index == 31
        || !matches!(extend, 2 | 3 | 6 | 7)
        || (width > 1 && word & (1 << 12) == 0)
    {
        return None;
    }
    for (i, slot) in ins.iter().enumerate().take(branch).skip(d.start) {
        let op = slot.as_ref()?;
        if (i != load && !matches!(op.mnemonic.as_str(), "adr" | "adrp" | "add" | "mov" | "nop"))
            || (i < load && op.register_masks().1 & bit(index) != 0)
        {
            return None;
        }
    }
    // A W comparison cannot constrain the upper half used by an X offset.
    // Require a reaching zero-extending W definition in the guard block.
    let proof = if test.word >> 31 == 0 && matches!(extend, 3 | 7) {
        let pos = definition(ins, cmp.saturating_sub(16), cmp, index)?;
        let op = ins[pos].as_ref()?;
        let dst = op.operands.first()?;
        if !dst.starts_with('w') || reg(dst) != Some(index) {
            return None;
        }
        op.pc
    } else {
        test.pc
    };
    let base = d.address(load, rn(word))?;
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
        proof,
        start: check.pc + 4,
        branch: br.pc,
        data: Switch {
            index,
            load,
            branch,
            suppressed: d.mask,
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
}
