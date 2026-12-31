//! Interface calls whose final references and hidden MethodInfo spill
//! past X7. Keep the dispatch loads and physical stack writes observable.
use super::*;
use crate::graph::MEM;

type Frame = (i64, [Option<i64>; 9]);

pub(crate) struct Outgoing {
    pub sp: i64,
    pub sources: Vec<Option<Id>>,
}

// Trace exact memory versions backwards from BLR to the pair load. Permit
// interleaved register setup, never a second writer, a partial store or a
// read that could observe one of the intermediate stack states.
fn stores(g: &Graph, at: usize, count: usize) -> Option<Vec<Option<Id>>> {
    let call = &g.steps[at];
    let target = op_id(call, 0)?;
    let mut mem = call.read(MEM)?;
    let mut sp = None;
    let mut slots = vec![None; count + 1];
    let block = &g.blocks[g.blocks.partition_point(|b| b.ops.end <= at)];
    for s in g.steps[block.ops.start..at].iter().rev().take(32) {
        if s.ins.flow != Flow::Next || s.written(SP).is_some() {
            return None;
        }
        match s.ins.mnemonic.as_str() {
            "str" | "stp" => {
                let a = s.ins.memory.as_ref()?;
                let (width, n) = stack::layout(&s.ins)?;
                let first = usize::try_from(a.offset).ok()?;
                let base = s.read(SP)?;
                if a.base != "sp"
                    || a.writeback
                    || a.index.is_some()
                    || first % 8 != 0
                    || width != 8
                    || sp.replace(base).is_some_and(|id| id != base)
                    || s.written(MEM)? != mem
                {
                    return None;
                }
                mem = s.read(MEM)?;
                for i in 0..n {
                    let slot = slots.get_mut(first / 8 + i)?;
                    let operand = s.ins.operands.get(i)?;
                    if slot.is_some() || !operand.starts_with('x') {
                        return None;
                    }
                    *slot = Some(if operand == "xzr" {
                        None
                    } else {
                        Some(op_id(s, i)?)
                    });
                }
            }
            "mov" | "movz" | "movn" | "movk" if s.ins.memory.is_none() && s.read(SP).is_none() => {}
            "ldp" => {
                let hidden = slots.pop()?.flatten()?;
                let sources: Vec<_> = slots.into_iter().collect::<Option<_>>()?;
                // LDP Xt, Xt2, [Xn] without writeback. Both values must
                // reach their respective uses directly, including metadata.
                if s.ins.word & 0xffff8000 != 0xa9400000
                    || s.read(MEM)? != mem
                    || s.written(reg(&s.ins.operands[0])?)? != target
                    || s.written(reg(&s.ins.operands[1])?)? != hidden
                    || target == hidden
                    || (0..8).any(|r| call.read(r).is_some_and(|id| id == target || id == hidden))
                    || sources
                        .iter()
                        .flatten()
                        .any(|&v| v == target || v == hidden)
                {
                    return None;
                }
                return Some(sources);
            }
            _ => return None,
        }
    }
    None
}

impl Analysis {
    pub(super) fn stack_dispatch(
        &mut self,
        g: &Graph,
        m: &Model<'_>,
        at: usize,
        interfaces: &HashMap<Id, Interface>,
        frames: &std::cell::OnceCell<HashMap<u64, Frame>>,
    ) -> Option<usize> {
        let call = &g.steps[at];
        let pc = call.ins.pc;
        let load = self.loads.get(&op_id(call, 0)?)?;
        let lookup = interfaces.get(&load.root)?;
        if load.offset != 0
            || load.index.is_some()
            || self.context_classes.contains_key(&lookup.class)
            || self.root(call.read(0)?) != lookup.object
            || reg(&call.ins.operands[0])? < 8
            || (0..8).any(|r| call.read(r).is_none())
        {
            return None;
        }
        let method = &m.md.methods[lookup.method];
        let owner = m.typedef(method.declaring_type);
        let result = m.info(method.return_type as u32)?;
        let n = method.parameters.len();
        if !(7..=23).contains(&n)
            || owner.flags & 0x20 == 0
            || owner.generic_container != -1
            || owner.declaring_type != -1
            || method.generic_container != -1
            || method.flags & 0x17 != 6
            || m.info(lookup.ty as u32)?.definition != Some(method.declaring_type)
            || result.kind != 1
            || result.by_ref
        {
            return None;
        }
        let mut exact = true;
        let mask = m.layout(method, |i, r| {
            exact &= r == if i < 7 { i as u8 + 1 } else { u8::MAX }
        });
        if !exact || mask != 255 {
            return None;
        }
        for (i, p) in method.parameters.iter().enumerate() {
            let t = m.info(p.type_index as u32)?;
            if t.by_ref
                || !crate::layout::closed_element(m, t)
                || !(reference(m, t)
                    || i < 7
                        && (matches!(t.kind, 4..=11) || enum_storage(m, p.type_index).is_some()))
            {
                return None;
            }
        }
        let sources = stores(g, at, n - 7)?;
        let &(sp, addrs) = frames.get_or_init(|| stack::indirect_frames(g)).get(&pc)?;
        if sp % 16 != 0 || sp > -((n as i64 - 6) * 8) || addrs[..8].iter().any(Option::is_some) {
            return None;
        }
        self.stack_interfaces.insert(pc, Outgoing { sp, sources });
        self.checked_receivers.insert(pc, lookup.ty);
        Some(lookup.method)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const SETUP: [u32; 7] = [
        0xa9402408, // ldp x8,x9,[x0]
        0xaa1403e0, // mov x0,x20
        0xa901a7ff, // stp xzr,x9,[sp,#24]
        0xa900d7f8, // stp x24,x21,[sp,#8]
        0xf90003fa, // str x26,[sp]
        0xd63f0100, // blr x8
        0xd65f03c0, // ret
    ];

    fn graph(words: &[u32]) -> Graph {
        let bytes = words
            .iter()
            .flat_map(|v| v.to_le_bytes())
            .collect::<Vec<_>>();
        Graph::build(0x1000, &bytes, |_| 0, 0).unwrap()
    }

    #[test]
    fn resolves_slots_by_address_including_xzr_and_hidden_argument() {
        let g = graph(&SETUP);
        let s = &g.steps;
        assert_eq!(
            stores(&g, 5, 4).unwrap(),
            [s[4].read(26), s[3].read(24), s[3].read(21), None]
        );
        assert!(stores(&g, 5, 3).is_none());
        assert!(stores(&g, 5, 5).is_none());
        // An instance call with seven parameters spills only MethodInfo.
        let g = graph(&[SETUP[0], SETUP[1], 0xf90003e9, SETUP[5], SETUP[6]]);
        assert_eq!(stores(&g, 3, 0).unwrap(), []);
    }

    #[test]
    fn requires_single_frame_unbroken_memory_and_matching_dispatch_pair() {
        for (i, word) in [
            (0, 0xa940a408), // pair at +8
            (1, 0x910043ff), // add sp,sp,#16
            (1, 0xf90003fa), // duplicate write
            (1, 0xf94003fa), // intervening load
            (1, 0xaa1f03e9), // overwrite metadata
            (1, 0x14000001), // branch
            (2, 0xa901abff), // unrelated metadata
            (3, 0xa900d7e8), // target in a reference slot
            (4, 0xb90003fa), // 32-bit store
            (4, 0xf90003da), // wrong base
            (5, 0xd63f0140), // blr x10
        ] {
            let mut words = SETUP;
            words[i] = word;
            assert!(stores(&graph(&words), 5, 4).is_none(), "{word:x}");
        }
        for r in [SP, MEM] {
            let mut g = graph(&SETUP);
            g.steps[3].inputs.iter_mut().find(|x| x.0 == r).unwrap().1 = Id::MAX;
            assert!(stores(&g, 5, 4).is_none());
        }
    }
}
