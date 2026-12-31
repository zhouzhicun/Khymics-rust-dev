//! A register spill can carry a managed type across register-only calls.
//! Do not substitute the saved value for the physical load. Accept only a
//! fixed frame before its address is taken, and a store on every path.
use super::*;
use crate::arm64::{Flow, Op};
use crate::graph::Id;
use crate::model::Model;

pub(crate) fn reference_spills(
    g: &Graph,
    m: &Model<'_>,
    bound: impl Fn(&Step) -> bool,
) -> HashMap<Id, Id> {
    analyze(
        g,
        |t| m.helpers.contains_key(&t) || m.outgoing_stack(t) == Some(0),
        bound,
    )
}
fn analyze(
    g: &Graph,
    register_only: impl Fn(u64) -> bool,
    bound: impl Fn(&Step) -> bool,
) -> HashMap<Id, Id> {
    let mut result = HashMap::new();
    let Some(first) = g.steps.first() else {
        return result;
    };
    let word = first.ins.word;
    if word & 0xffc0_03ff != 0xd100_03ff || !g.blocks[0].preds.is_empty() {
        return result;
    }
    let frame = i64::from((word >> 10) & 4095);
    if frame == 0 || frame % 16 != 0 {
        return result;
    }
    // A missing exit is a barrier, including at back edges and joins
    // reached via an unexamined block. Limit both paths and live slots.
    let mut exits: Vec<Option<Vec<(i64, Id)>>> = vec![None; g.blocks.len().min(128)];
    'block: for (b, block) in g.blocks.iter().take(exits.len()).enumerate() {
        if block.ops.end > 1024 {
            break;
        }
        let mut known = Vec::new();
        if b != 0 {
            let Some((&head, rest)) = block.preds.split_first() else {
                continue;
            };
            let Some(Some(input)) = exits.get(head) else {
                continue;
            };
            known.clone_from(input);
            for &p in rest {
                let Some(Some(input)) = exits.get(p) else {
                    continue 'block;
                };
                known.retain(|pair| input.contains(pair));
            }
        }
        for i in block.ops.clone() {
            if i == 0 {
                continue;
            }
            let s = &g.steps[i];
            let ins = &s.ins;
            if s.written(SP).is_some()
                || matches!(ins.op, Op::Opaque | Op::Atomic)
                || ins.mnemonic == ".word"
            {
                continue 'block;
            }
            if s.read(SP).is_none() {
                match ins.flow {
                    Flow::Call(t) if !known.is_empty() && !register_only(t) => known.clear(),
                    Flow::CallIndirect if !known.is_empty() && !bound(s) => known.clear(),
                    _ => {}
                }
                continue;
            }
            let Some(mem) = ins.memory.as_ref() else {
                continue 'block;
            };
            if mem.base != "sp"
                || mem.index.is_some()
                || mem.writeback
                || mem.post_index
                || mem.offset < 0
            {
                continue 'block;
            }
            let Some((width, n)) = layout(ins) else {
                continue 'block;
            };
            for lane in 0..n {
                let off = mem.offset + width * lane as i64;
                if off + width > frame {
                    continue 'block;
                }
                let full = width == 8 && off % 8 == 0;
                let r = gpr64(&ins.operands[lane]).filter(|&r| r < SP);
                if ins.op == Op::Load {
                    if full
                        && let Some(out) = r.and_then(|r| s.written(r))
                        && let Some(&(_, src)) = known.iter().find(|&&(p, _)| p == off)
                    {
                        result.insert(out, src);
                    }
                } else if ins.op == Op::Store {
                    known.retain(|&(p, _)| p + 8 <= off || p >= off + width);
                    if full
                        && known.len() < 32
                        && let Some(src) = r.and_then(|r| s.read(r))
                    {
                        known.push((off, src))
                    }
                } else {
                    continue 'block;
                }
            }
        }
        exits[b] = Some(known);
    }
    result
}

#[cfg(test)]
mod tests {
    use super::*;
    const STORE: u32 = 0xf90007e1; // str x1,[sp,#8]
    const LOAD: u32 = 0xf94007e2; // ldr x2,[sp,#8]
    fn check(body: &[u32], source: Option<Id>) {
        probe(body, source, |_| false);
    }
    fn probe(body: &[u32], source: Option<Id>, bound: impl Fn(&Step) -> bool) {
        let bytes = [0xd10083ffu32]
            .into_iter()
            .chain(body.iter().copied())
            .chain([LOAD, 0xd65f03c0])
            .flat_map(u32::to_le_bytes)
            .collect::<Vec<_>>();
        let g = Graph::build(0x1000, &bytes, |_| 0, 0).unwrap();
        let out = g.steps[g.steps.len() - 2].written(2).unwrap();
        assert_eq!(
            analyze(&g, |t| t == 0x1100, bound).get(&out).copied(),
            source,
            "{}",
            g.dump()
        );
    }
    #[test]
    fn preserves_spill_type_only_before_escape_and_across_register_calls() {
        check(&[STORE, 0x9400003e], Some(1));
        check(&[STORE, 0x9400003f], None);
        check(&[STORE, 0xd63f0100], None); // blr x8
        check(&[STORE, 0x910023e3], None); // add x3,sp,#8
        check(&[STORE, 0xb9000fe3], None); // str w3,[sp,#12]
        check(&[STORE, 0xb90013e3], Some(1)); // disjoint str
        check(&[STORE, 0xd10043ff], None);
        check(&[STORE, 0xf90007e4], Some(4));
    }
    #[test]
    fn join_requires_same_full_word_definition_on_every_edge() {
        check(&[0xb4000040, STORE], None);
        check(&[STORE, 0xb4000040, 0xf90007e4], None);
        check(&[STORE, 0xb4000040, 0x910023e3], None);
        check(&[STORE, 0xb4000040, 0xb90013e3], Some(1));
        check(&[STORE, 0xb5000000], None);
    }

    #[test]
    fn individual_indirect_sites_require_a_proven_register_abi() {
        const BLR: u32 = 0xd63f0100;
        let first = |s: &Step| s.ins.pc == 0x1008;
        probe(&[STORE, BLR], Some(1), first);
        probe(&[STORE, BLR, BLR], None, first);
        probe(&[STORE, BLR, 0x910023e3], None, first); // address taken
        probe(&[STORE, BLR, 0xb9000fe3], None, first); // high word overwritten
        probe(&[STORE, BLR, 0xb90013e3], Some(1), first);
        probe(&[STORE, BLR, 0xf90007f3], Some(19), first); // callee-saved x19 overwrites x1
    }
}
