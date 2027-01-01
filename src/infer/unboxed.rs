//! An unbox helper returns an interior pointer, never the managed value.
//! The element_class equality test identifies the boxed record on its
//! successful edge. Keep both the check and the individual native loads.
use super::*;
use crate::graph::MEM;

pub(crate) fn guard(ops: &[Step], object: Id, mem: Id) -> Option<Id> {
    let [.., klass, expected, a, b, cmp, br] = ops else {
        return None;
    };
    let load = |s: &Step, word: u32| {
        if s.ins.word & 0xffff_fc00 != word || s.read(MEM)? != mem {
            return None;
        }
        let base = s.read(reg(&s.ins.memory.as_ref()?.base)?)?;
        Some((base, s.written(reg(s.ins.operands.first()?)?)?))
    };
    let (obj, actual) = load(klass, 0xf9400000)?;
    let (_, ty) = load(expected, 0xf9400000)?;
    let x = load(a, 0xf9402000)?;
    let y = load(b, 0xf9402000)?;
    let left = op_id(cmp, 0)?;
    let right = op_id(cmp, 1)?;
    (obj == object
        && actual != ty
        && x.0 == actual
        && y.0 == ty
        && cmp.ins.word & 0xffe0_fc1f == 0xeb00_001f
        && left == x.1
        && right == y.1
        && br.ins.mnemonic == "b.ne")
        .then_some(ty)
}

impl Analysis {
    fn record_unbox(&self, g: &Graph, m: &Model<'_>, b: usize) -> Option<(Id, Id, i32)> {
        let block = &g.blocks[b];
        let call = g.steps.get(block.ops.start)?;
        let Flow::Call(pc) = call.ins.flow else {
            return None;
        };
        let [pred] = block.preds[..] else { return None };
        if b == 0
            || !matches!(m.md.version, 24 | 27 | 29 | 31 | 39)
            || m.helpers.get(&pc)?.name != "il2cpp_object_unbox"
        {
            return None;
        }
        let pre = &g.blocks[pred];
        let [bad, good] = pre.edges[..] else {
            return None;
        };
        if bad == good || good != block.start {
            return None;
        }
        let object = call.read(0)?;
        let checked = guard(&g.steps[pre.ops.clone()], object, call.read(MEM)?)?;
        let fail = &g.blocks[*g.index.get(&bad)?];
        let raise = g.steps.get(fail.ops.clone())?.last()?;
        let Flow::Call(pc) = raise.ins.flow else {
            return None;
        };
        let h = m.helpers.get(&pc)?;
        if !fail.edges.is_empty()
            || !h.noreturn()
            || h.name != "il2cpp_codegen_raise_invalid_cast_exception"
            || raise.read(0)? != object
            || raise.read(1)? != checked
        {
            return None;
        }
        let ty = self.class(checked)?;
        let info = m.info(ty as u32)?;
        let d = m.md.types.get(info.definition? as usize)?;
        // Enum and primitive element classes may coincide. Explicit layouts
        // can overlap even when just one field starts at a given offset.
        if info.by_ref
            || info.kind != 0x11
            || d.bitfield & 3 != 1
            || d.generic_container >= 0
            || d.flags & 0x10 != 0
        {
            return None;
        }
        Some((call.written(0)?, call.written(MEM)?, ty))
    }

    pub(super) fn unboxed_references(&mut self, g: &Graph, m: &Model<'_>) -> bool {
        let before = self.returned_references.len();
        for (b, block) in g.blocks.iter().enumerate() {
            let Some((pointer, memory, ty)) = self.record_unbox(g, m, b) else {
                continue;
            };
            // A split key/value read can straddle a null guard. The SSA
            // memory input must still be the one produced by the unbox.
            for s in g.steps.iter().skip(block.ops.start + 1).take(12) {
                if s.written(MEM).is_some() {
                    break;
                }
                if s.ins.op != Op::Load || s.read(MEM) != Some(memory) {
                    continue;
                }
                let Some((8, n)) = stack::layout(&s.ins) else {
                    continue;
                };
                for lane in 0..n {
                    if let Some(a) = self.memory(s, lane, 8)
                        && a.root == pointer
                        && a.index.is_none()
                        && let Some(f) = field(m, ty, a.offset, 8, false)
                        && m.info(f.ty as u32).is_some_and(|t| reference(m, t))
                        && let Some(r) = s.ins.operands.get(lane).and_then(|arg| reg(arg))
                        && r < SP
                        && let Some(id) = s.written(r)
                        && self.tags[id as usize] == Tag::Unknown
                    {
                        self.returned_references.insert(id, f.ty);
                    }
                }
            }
        }
        self.returned_references.len() != before
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn element_equality_uses_exact_receiver_and_memory_version() {
        let check = |word, object, bump| {
            let data = [
                0xf9400008u32,
                0xf9400321,
                0xf9402108,
                word,
                0xeb09011f,
                0x54000041,
                0xd65f03c0,
                0xd65f03c0,
            ]
            .into_iter()
            .flat_map(u32::to_le_bytes)
            .collect::<Vec<_>>();
            let g = Graph::build(0x1000, &data, |_| 0, 0).unwrap();
            let ops = &g.steps[..6];
            guard(ops, object, ops[0].read(MEM)? + bump)
        };
        assert!(check(0xf9402029, 0, 0).is_some());
        assert!(check(0xf9402029, 1, 0).is_none());
        assert!(check(0xf9402029, 0, 1).is_none());
        assert!(check(0xf9402429, 0, 0).is_none());
        assert!(check(0xf9402009, 0, 0).is_none());
    }
}
