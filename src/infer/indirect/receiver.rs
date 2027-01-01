//! A successful concrete generic struct call leaves its mutable receiver
//! on the stack. Keep the physical read. Use its type only if the exact
//! stack word is subsequently the receiver of a paired virtual dispatch.
use super::*;
use crate::graph::{Block, MEM};
use std::collections::HashSet;

struct Readback {
    call: usize,
    base: i64,
    offset: i64,
    lanes: [Option<Id>; 2],
    bytes: i64,
}

fn readback(g: &Graph, b: &Block, sp: Id) -> Option<Readback> {
    let i = b.ops.end.checked_sub(2)?;
    if i < b.ops.start {
        return None;
    }
    let call = &g.steps[i];
    let test = &g.steps[i + 1];
    let [exit, pass] = b.edges[..] else {
        return None;
    };
    let bi = *g.index.get(&b.start)?;
    let body = g.blocks.get(*g.index.get(&pass)?)?;
    if test.ins.word & 0xfff8_001f != 0x3600_0000
        || test.read(0)? != call.written(0)?
        || exit == pass
        || body.preds != [bi]
    {
        return None;
    }
    let before = &g.steps[b.ops.start..i];
    let add = before
        .iter()
        .rev()
        .take(8)
        .find(|p| p.written(0).is_some())?;
    if add.ins.word & 0xffc0_03ff != 0x9100_03e0
        || add.read(SP)? != sp
        || call.read(0)? != add.written(0)?
    {
        return None;
    }
    let base = i64::from(add.ins.word >> 10 & 4095);
    let mem = call.written(MEM)?;
    let mut current = *g.index.get(&pass)?;
    for _ in 0..3 {
        let block = &g.blocks[current];
        for j in block.ops.clone().take(8) {
            let s = &g.steps[j];
            if s.read(SP).is_some() {
                if s.read(SP)? != sp || s.read(MEM)? != mem {
                    return None;
                }
                let w = s.ins.word;
                let rt = (w & 31) as u8;
                let rt2 = (w >> 10 & 31) as u8;
                let (bytes, second) = match w & 0xffc0_03e0 {
                    0xf940_03e0 => (8, None),
                    // LDP reads two distinct X values. Keep the original
                    // memory operation and type each lane independently.
                    0xa940_03e0 if rt != rt2 => (16, s.written(rt2)),
                    _ => return None,
                };
                let offset = s.ins.memory.as_ref()?.offset - base;
                return (offset >= 0).then_some(Readback {
                    call: i,
                    base,
                    offset,
                    lanes: [s.written(rt), second],
                    bytes,
                });
            }
            if s.written(MEM).is_some() || s.written(SP).is_some() || s.ins.op == Op::Opaque {
                return None;
            }
        }
        if block.ops.len() > 8 {
            return None;
        }
        let [_, no] = block.edges[..] else {
            return None;
        };
        let next = *g.index.get(&no)?;
        if next <= current || g.blocks[next].preds != [current] {
            return None;
        }
        current = next;
    }
    None
}

impl Analysis {
    pub(super) fn receiver_types(&mut self, g: &Graph, m: &Model<'_>, facts: &Facts) -> bool {
        if facts.fixed_specs.is_empty() {
            return false;
        }
        let Some(first) = g.steps.first() else {
            return false;
        };
        if first.ins.word & 0xffc0_03ff != 0xd100_03ff {
            return false;
        }
        let Some(sp) = first.written(SP) else {
            return false;
        };
        let frame = i64::from(first.ins.word >> 10 & 4095);
        let mut candidates = HashSet::new();
        for call in &g.steps {
            if call.ins.flow != Flow::CallIndirect || self.calls.contains_key(&call.ins.pc) {
                continue;
            }
            let Some(rx) = call.read(0).map(|id| self.root(id)) else {
                continue;
            };
            if self.ty(rx).is_none() && self.loads.get(&rx).is_some_and(|a| a.root == sp) {
                candidates.insert(rx);
            }
        }
        if candidates.is_empty() {
            return false;
        }
        let mut changed = false;
        for b in &g.blocks {
            let Some(read) = readback(g, b, sp) else {
                continue;
            };
            if !read
                .lanes
                .iter()
                .flatten()
                .any(|id| candidates.contains(id))
            {
                continue;
            }
            let i = read.call;
            let s = &g.steps[i];
            let Flow::Call(t) = s.ins.flow else { continue };
            let Some(mid) = m.unique(t) else { continue };
            let f = &m.md.methods[mid];
            if !f.parameters.is_empty()
                || f.flags & 16 != 0
                || !m
                    .info(f.return_type as u32)
                    .is_some_and(|t| !t.by_ref && t.kind == 2)
            {
                continue;
            }
            let Some(hidden) = Self::local_definition(&g.steps[b.ops.start..i], 1) else {
                continue;
            };
            let Some(&spec) = facts.specs.get(&hidden) else {
                continue;
            };
            if !facts.fixed_specs.contains(&hidden) {
                continue;
            }
            for (n, lane) in read.lanes.into_iter().enumerate() {
                let Some(id) = lane else { continue };
                let offset = read.offset + n as i64 * 8;
                if !candidates.contains(&id)
                    || self.returned_references.contains_key(&id)
                    || self.loads[&id].offset != read.base + offset
                {
                    continue;
                }
                let Some((size, ty)) = crate::layout::receiver_reference(m, mid, spec, offset)
                else {
                    continue;
                };
                if read.base + size <= frame && read.offset + read.bytes <= size {
                    self.returned_references.insert(id, ty);
                    changed = true;
                }
            }
        }
        changed
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn only_read_the_unmodified_result_on_the_success_path() {
        for (test, mid, load, valid) in [
            (0x36000080, 0xd503201f, 0xf9400fe2, true),
            (0x36000081, 0xd503201f, 0xf9400fe2, false),
            (0x36080080, 0xd503201f, 0xf9400fe2, false),
            (0x37000080, 0xd503201f, 0xf9400fe2, false),
            (0x36000080, 0xd503201f, 0xb9400fe2, false),
            (0x36000080, 0xf9000fe0, 0xf9400fe2, false),
            (0x36000080, 0xf9000040, 0xf9400fe2, false),
        ] {
            let code = [
                0xd10083ffu32,
                0x910023e0,
                0x94000080,
                test,
                mid,
                load,
                0xd65f03c0,
                0xd65f03c0,
            ]
            .into_iter()
            .flat_map(u32::to_le_bytes)
            .collect::<Vec<_>>();
            let g = Graph::build(0x1000, &code, |_| 3, 1).unwrap();
            let sp = g.steps[0].written(SP).unwrap();
            assert_eq!(
                readback(&g, &g.blocks[0], sp).map(|r| (r.call, r.lanes[0].unwrap(), r.offset)),
                valid.then(|| (2, g.steps[5].written(2).unwrap(), 16)),
                "{test:x} {mid:x} {load:x}"
            );
        }
    }

    #[test]
    fn pair_lanes_require_full_width_unmodified_sp_and_distinct_destinations() {
        for (load, valid) in [
            (0xa9410fe2, true),  // ldp x2,x3,[sp,#16]
            (0xa9410be2, false), // duplicate destination
            (0x29410fe2, false), // W pair
            (0xa9c10fe2, false), // pre-index
            (0xa8c10fe2, false), // post-index
            (0xa97f8fe2, false), // negative displacement
            (0xa9410c02, false),
        ] {
            // different base
            let bytes = [
                0xd10083ffu32,
                0x910023e0,
                0x94000080,
                0x36000060,
                load,
                0xd65f03c0,
                0xd65f03c0,
            ]
            .into_iter()
            .flat_map(u32::to_le_bytes)
            .collect::<Vec<_>>();
            let g = Graph::build(0x1000, &bytes, |_| 3, 1).unwrap();
            let result = readback(&g, &g.blocks[0], g.steps[0].written(SP).unwrap());
            assert_eq!(result.is_some(), valid, "{load:x}");
            if let Some(r) = result {
                assert_eq!((r.offset, r.bytes, r.base), (8, 16, 8));
                assert_eq!(r.lanes, [g.steps[4].written(2), g.steps[4].written(3)]);
            }
        }
    }
}
