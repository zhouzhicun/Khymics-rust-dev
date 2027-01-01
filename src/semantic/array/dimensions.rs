//! IL2CPP rectangular array lengths are in a separate bounds table.
//! A byte offset in the payload is not a column until *both* guards
//! on that same array have been proved on all paths to the access.
use crate::{
    graph::{FLAGS, Graph, Id, MEM, Reg, Step},
    infer::Analysis,
    model::Model,
};
use std::collections::HashMap;

struct Guard {
    array: Id,
    shape: Id,
    limit: i64,
    first: usize,
    pc: [u64; 3],
}

fn fallthrough(g: &Graph, b: usize) -> Option<usize> {
    let block = g.blocks.get(b)?;
    let &[a, c] = block.edges.as_slice() else {
        return None;
    };
    let pc = g.steps[block.ops.end.checked_sub(1)?]
        .ins
        .pc
        .checked_add(4)?;
    let next = *g.index.get(&pc)?;
    (a != c && c == pc && next != 0 && g.blocks[next].preds == [b]).then_some(next)
}

fn checked(g: &Graph, b: usize) -> Option<Guard> {
    let [.., header, rows, empty] = &g.steps[g.blocks[b].ops.clone()] else {
        return None;
    };
    let dst = |s: &Step| s.written((s.ins.word & 31) as Reg);
    let src = |s: &Step| s.read(((s.ins.word >> 5) & 31) as Reg);
    if header.ins.word & 0xffff_fc00 != 0xf940_0800
        || rows.ins.word & 0xffff_fc00 != 0xb940_0000
        || empty.ins.word & 0xff00_0000 != 0x3400_0000
        || empty.read((empty.ins.word & 31) as Reg)? != dst(rows)?
    {
        return None;
    }
    let shape = dst(header)?;
    if g.uses[shape as usize] != 2 || src(rows)? != shape {
        return None;
    }
    let second = fallthrough(g, b)?;
    let [columns, cmp, br] = &g.steps[g.blocks[second].ops.clone()] else {
        return None;
    };
    if columns.ins.word & 0xffff_fc00 != 0xb940_1000
        || src(columns)? != shape
        || rows.read(MEM)? != columns.read(MEM)?
        || header.read(MEM)? != rows.read(MEM)?
        || cmp.ins.word & 0xffc0_001f != 0x7100_001f
        || src(cmp)? != dst(columns)?
        || br.ins.word & 0xff00_001f != 0x5400_0009
        || br.read(FLAGS)? != cmp.written(FLAGS)?
    {
        return None;
    }
    Some(Guard {
        array: src(header)?,
        shape,
        limit: i64::from((cmp.ins.word >> 10) & 4095),
        first: fallthrough(g, second)?,
        pc: [header.ins.pc, rows.ins.pc, columns.ins.pc],
    })
}

#[derive(Clone, Copy)]
pub(crate) enum Dimension {
    Bounds { array: Id, shape: Id, ty: i32 },
    Length { shape: Id, axis: u8 },
}

#[derive(Default)]
pub(crate) struct Dimensions {
    pub(crate) ops: HashMap<u64, Dimension>,
    first_row: HashMap<(u64, Id), (Id, i64, u64)>,
}
impl Dimensions {
    pub(crate) fn column(&self, pc: u64, base: Id, column: i64) -> Option<(Id, u64)> {
        let &(shape, max, element) = self.first_row.get(&(pc, base))?;
        (0..=max).contains(&column).then_some((shape, element))
    }
    pub(crate) fn build(g: &Graph, m: &Model<'_>, a: &Analysis) -> Self {
        let mut out = Self::default();
        for b in 0..g.blocks.len() {
            let Some(guard) = checked(g, b) else { continue };
            out.bind(g, m, a, guard);
        }
        out
    }
    fn bind(&mut self, g: &Graph, m: &Model<'_>, a: &Analysis, guard: Guard) -> Option<()> {
        let Guard {
            array,
            shape,
            limit,
            first,
            pc,
        } = guard;
        let t = m.info(a.ty(array)? as u32)?;
        if t.kind != 0x14
            || t.by_ref
            || m.native.bytes_at(t.data.checked_add(8)?, 1)? != [2]
            || a.spilled_values.contains(&array)
        {
            return None;
        }
        let element = m.native.pointer(t.data)?;
        let value = m.native.type_at(element)?;
        if value.kind != 0x11 || value.by_ref {
            return None;
        }
        let ty = m.md.types.get(value.definition? as usize)?.byval_type;
        let exact = m.info(ty as u32)?;
        if exact.kind != value.kind
            || exact.data != value.data
            || exact.by_ref
            || !crate::layout::complete_value(m, value, crate::layout::width(m, value)?)
        {
            return None;
        }
        m.closed_type(ty)?;
        self.ops
            .insert(pc[0], Dimension::Bounds { array, shape, ty });
        self.ops.insert(pc[1], Dimension::Length { shape, axis: 0 });
        self.ops.insert(pc[2], Dimension::Length { shape, axis: 1 });
        // No general fact about the register escapes the fallthrough
        // region. A new predecessor, including a loop edge, ends it.
        let mut b = first;
        for _ in 0..8 {
            for s in &g.steps[g.blocks[b].ops.clone()] {
                if let Some(mem) = &s.ins.memory
                    && mem.offset >= 32
                    && mem.index.is_none()
                    && !mem.writeback
                    && crate::graph::reg(&mem.base).and_then(|r| s.read(r)) == Some(array)
                {
                    self.first_row
                        .insert((s.ins.pc, array), (shape, limit, element));
                }
            }
            let Some(next) = fallthrough(g, b) else { break };
            b = next;
        }
        Some(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn first_row_requires_both_unshared_fallthrough_guards() {
        // bounds=[x0+16]; cbz rows,fail; cmp columns,2; b.ls fail
        let code = [
            0xf9400808, 0xb9400109, 0x340000c9, 0xb9401108, 0x7100091f, 0x54000069, 0xbd404002,
            0xd65f03c0, 0xd65f03c0,
        ];
        let prove = |words: [u32; 9]| {
            let bytes = words
                .into_iter()
                .flat_map(u32::to_le_bytes)
                .collect::<Vec<_>>();
            let g = Graph::build(0x1000, &bytes, |_| 0, 0).unwrap();
            let r = checked(&g, 0)?;
            Some((r.array, r.limit, r.first))
        };
        assert_eq!(prove(code), Some((0, 2, 2)));
        for (i, w) in [
            (0, 0xf9400c08),
            (1, 0xb9400129),
            (2, 0x350000c9),
            (2, 0x34000089),
            (3, 0xb9401508),
            (4, 0x7100093f),
            (5, 0x54000063),
            (5, 0x54000029),
        ] {
            let mut bad = code;
            bad[i] = w;
            assert_eq!(prove(bad), None, "{i} {w:x}");
        }
    }
}
