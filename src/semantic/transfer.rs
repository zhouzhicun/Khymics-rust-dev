//! A private frame receives a complete record from one array element.
//! Preserve the original read point, including its exception ordering.
use super::memory::Place;
use crate::{
    graph::{Graph, Id, MEM, reg},
    infer::Analysis,
    model::Model,
};
struct Read {
    at: usize,
    array: Id,
    offset: i64,
}
pub(crate) struct Capture {
    pub(crate) at: usize,
    pub(crate) array: Id,
    pub(crate) index: i64,
}

fn read(g: &Graph, block: std::ops::Range<usize>, stores: &[(usize, Place)]) -> Option<Read> {
    let &(first, range) = stores.first()?;
    if !block.contains(&first) || stores.is_empty() || stores.len() > 4 {
        return None;
    }
    let s = &g.steps[first];
    let r = reg(s.ins.operands.first()?)?;
    let source = s.read(r)?;
    let at = (block.start..first)
        .rev()
        .take(64)
        .find(|&i| g.steps[i].written(r) == Some(source))?;
    let load = &g.steps[at];
    let mem = load.ins.memory.as_ref()?;
    let array = load.read(reg(&mem.base)?)?;
    let version = load.read(MEM)?;
    let mut next = range.address.offset;
    for (lane, &(pos, part)) in stores.iter().enumerate() {
        if !block.contains(&pos) || pos < at + stores.len() || part.address.offset != next {
            return None;
        }
        let src = &g.steps[at + lane];
        let dst = &g.steps[pos];
        let op = src.ins.operands.first()?;
        let rd = reg(op)?;
        let v = src.written(rd)?;
        let mm = src.ins.memory.as_ref()?;
        let width = part.end.checked_sub(next)?;
        if !matches!(src.ins.mnemonic.as_str(), "ldr" | "ldur")
            || !matches!(dst.ins.mnemonic.as_str(), "str" | "stur")
            || !op.starts_with(['q', 'd', 's'])
            || dst.ins.operands.first()? != op
            || dst.read(rd) != Some(v)
            || g.uses[v as usize] != 1
            || crate::stack::layout(&src.ins)? != (width, 1)
            || crate::stack::layout(&dst.ins)? != (width, 1)
            || mm.writeback
            || mm.post_index
            || mm.index.is_some()
            || !mm.base.starts_with('x')
            || src.read(reg(&mm.base)?)? != array
            || src.read(MEM)? != version
            || mm.offset
                != mem
                    .offset
                    .checked_add(next.checked_sub(range.address.offset)?)?
        {
            return None;
        }
        next = part.end;
    }
    Some(Read {
        at,
        array,
        offset: mem.offset,
    })
}

pub(crate) fn capture(
    m: &Model<'_>,
    g: &Graph,
    a: &Analysis,
    block: usize,
    ty: i32,
    stores: &[(usize, Place)],
) -> Option<Capture> {
    let Read { at, array, offset } = read(g, g.blocks.get(block)?.ops.clone(), stores)?;
    let t = m.info(ty as u32)?;
    let size = stores
        .last()?
        .1
        .end
        .checked_sub(stores.first()?.1.address.offset)?;
    let at_byte = offset.checked_sub(32)?;
    if size <= 0 {
        return None;
    }
    let addr = a.array_element_address(m, array).or_else(|| {
        a.dimensions
            .column(g.steps[at].ins.pc, array, at_byte / size)
            .map(|x| x.1)
    })?;
    let element = m.native.type_at(addr)?;
    if t.kind != 0x11
        || t.by_ref
        || element.kind != t.kind
        || element.data != t.data
        || element.by_ref
        || at_byte < 0
        || at_byte % size != 0
        || !crate::layout::complete_value(m, t, size)
        || a.spilled_values.contains(&array)
    {
        return None;
    }
    Some(Capture {
        at,
        array,
        index: at_byte / size,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn snapshot_requires_one_contiguous_version_and_exclusive_uses() {
        let run = |tail, extra, store| {
            let words = [0xfd401d00, tail, extra, 0xfd0003e0, store, 0xd65f03c0];
            let bytes = words
                .into_iter()
                .flat_map(u32::to_le_bytes)
                .collect::<Vec<_>>();
            let g = Graph::build(0x1000, &bytes, |_| 0, 0).unwrap();
            let p = super::super::memory::Address::frame(-16);
            let stores = [(3, p.lane(8, 0)?), (4, p.lane(4, 2)?)];
            let r = read(&g, 0..5, &stores)?;
            Some((r.at, r.array, r.offset))
        };
        let tail = 0xbd404101; // ldr s1,[x8,#64]
        let store = 0xbd000be1;
        let nop = 0xd503201f;
        assert_eq!(run(tail, nop, store), Some((0, 8, 56)));
        assert_eq!(run(0xbd404121, nop, store), None); // different array
        assert_eq!(run(0xbd404501, nop, store), None); // gap
        assert_eq!(run(tail, 0xbd0013e1, store), None); // escaping lane
        assert_eq!(run(tail, nop, 0xbd000be0), None); // low lane twice
        assert_eq!(run(0xb9404101, nop, store), None); // GPR
    }
}
