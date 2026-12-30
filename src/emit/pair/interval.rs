//! Recover a checked array slice returned as two words. Only the private
//! address phi changes representation: carry the element index to the
//! join instead. The array, length, guards and exception calls stay put.
use super::*;
use crate::graph::{Block, Phi};

fn core<'a>(m: &'a Model<'_>, owner: u32) -> Option<&'a str> {
    let d = m.md.types.get(owner as usize)?;
    let image = m.md.images.get(*m.image_of_type.get(owner as usize)?)?;
    (d.namespace == "System"
        && matches!(
            image.name.as_str(),
            "mscorlib.dll" | "System.Private.CoreLib.dll"
        ))
    .then_some(d.name.as_str())
}

struct Element {
    ty: i32,
    shift: u32,
    readonly: bool,
}
fn element(m: &Model<'_>, index: i32) -> Option<Element> {
    let t = m.info(index as u32)?;
    if t.kind != 0x15 || t.by_ref {
        return None;
    }
    let owner = t.definition?;
    let readonly = match core(m, owner)? {
        "Span`1" => false,
        "ReadOnlySpan`1" => true,
        _ => return None,
    };
    let args = crate::layout::arguments(m, t, m.typedef(owner))?;
    let &[ty] = args.as_slice() else {
        return None;
    };
    let v = m.info(ty as u32)?;
    // Avoid covariance, enum conversions and reference-containing elements.
    if v.by_ref || !matches!(v.kind, 2..=13) || m.pair_size(index) != Some(16) {
        return None;
    }
    // The unboxed length is I4 in the low half of word 1. The layout
    // engine reports boxed offsets and may omit the opaque byref member.
    if !crate::layout::fields(m, index)?.iter().any(|f| {
        !f.is_static
            && f.offset == 24
            && f.width == 4
            && m.info(f.ty as u32)
                .is_some_and(|t| !t.by_ref && t.kind == 8)
    }) {
        return None;
    }
    let shift = crate::layout::width(m, v)?.trailing_zeros();
    Some(Element {
        ty,
        shift,
        readonly,
    })
}

fn steps(g: &Graph, b: usize) -> &[Step] {
    &g.steps[g.blocks[b].ops.clone()]
}

fn branch(g: &Graph, s: &Step) -> Option<(usize, usize)> {
    let Flow::Conditional(t) = s.ins.flow else {
        return None;
    };
    Some((*g.index.get(&t)?, *g.index.get(&s.ins.pc.checked_add(4)?)?))
}

// No other edge can bypass a test on its way to the join.
fn private(b: &Block, preds: &[usize]) -> bool {
    b.preds.len() == preds.len()
        && preds.iter().all(|p| b.preds.contains(p))
        && b.phis.iter().all(|p| p.reg == MEM)
}
fn join(g: &Graph, b: usize) -> Option<usize> {
    let &[target] = g.blocks[b].edges.as_slice() else {
        return None;
    };
    g.index.get(&target).copied()
}
fn zero(s: &Step) -> Option<Id> {
    matches!(
        s.ins.word & !31,
        0xaa1f03e0 | 0x2a1f03e0 | 0xd2800000 | 0x52800000
    )
    .then(|| out(s))
    .flatten()
}
fn out(s: &Step) -> Option<Id> {
    s.written((s.ins.word & 31) as Reg)
}
fn source(s: &Step, shift: u32) -> Option<Id> {
    s.read(((s.ins.word >> shift) & 31) as Reg)
}
fn arm(phi: &Phi, pred: usize) -> Option<Id> {
    phi.args.iter().find(|(p, _)| *p == Some(pred)).map(|x| x.1)
}
fn failure(g: &Graph, m: &Model<'_>, b: usize, next: usize) -> Option<u64> {
    let [arg, call] = steps(g, b) else {
        return None;
    };
    let Flow::Call(target) = call.ins.flow else {
        return None;
    };
    let f = m.md.methods.get(m.unique(target)?)?;
    (zero(arg)? == arg.written(0)?
        && join(g, b)? == next
        && core(m, f.declaring_type)? == "ThrowHelper"
        && f.name == "ThrowArgumentOutOfRangeException"
        && f.flags & 16 != 0
        && f.parameters.is_empty()
        && f.generic_container == -1
        && m.info(f.return_type as u32)
            .is_some_and(|t| !t.by_ref && t.kind == 1))
    .then_some(target)
}

struct Slice {
    exit: usize,
    address: Id,
    offset: Id,
    array: Id,
    low: Id,
    high: Id,
}

impl Writer<'_> {
    fn checked_slice(&self, head: usize, element: &Element) -> Option<Slice> {
        let g = self.g;
        let [.., extend, test] = steps(g, head) else {
            return None;
        };
        if test.ins.word & 0xff000000 != 0xb4000000 || extend.ins.word & 0xfffffc00 != 0x93407c00 {
            return None;
        }
        let array = source(test, 0)?;
        let offset = out(extend)?;
        let m = self.model;
        let info = |id| {
            let ty = self
                .analysis
                .ty(id)
                .or_else(|| *self.argument_types.get(self.analysis.root(id) as usize)?)?;
            m.info(ty as u32)
        };
        let t = info(array).filter(|t| !t.by_ref && t.kind == 0x1d)?;
        let elem = m.info(element.ty as u32)?;
        let actual = m.native.type_at(t.data)?;
        if actual.by_ref || actual.kind != elem.kind || actual.data != elem.data {
            return None;
        }
        // First compare array.Length and start as unsigned values, then
        // compare the non-wrapping remainder to the very same count.
        let (null, non_null) = branch(g, test)?;
        let [load, sub, lo] = steps(g, non_null) else {
            return None;
        };
        if !private(&g.blocks[non_null], &[head])
            || load.ins.word & 0xfffffc00 != 0xb9401800
            || source(load, 5)? != array
            || sub.ins.word & 0xffe0fc00 != 0x6b000000
            || source(sub, 5)? != out(load)?
            || source(sub, 16)? != offset
            || lo.ins.word & 0xff00001f != 0x54000003
            || lo.read(FLAGS)? != sub.written(FLAGS)?
        {
            return None;
        }
        let (bad, remaining) = branch(g, lo)?;
        let [cmp, hs] = steps(g, remaining) else {
            return None;
        };
        if !private(&g.blocks[remaining], &[non_null])
            || cmp.ins.word & 0xffe0fc1f != 0x6b00001f
            || source(cmp, 5)? != out(sub)?
            || hs.ins.word & 0xff00001f != 0x54000002
            || hs.read(FLAGS)? != cmp.written(FLAGS)?
        {
            return None;
        }
        let count = source(cmp, 16)?;
        let (valid, also_bad) = branch(g, hs)?;
        if bad != also_bad
            || !private(&g.blocks[bad], &[non_null, remaining])
            || !private(&g.blocks[valid], &[remaining, bad])
        {
            return None;
        }
        let raise = failure(g, m, bad, valid)?;
        // Guarded 64-bit address: array + (sign-extended start << log2(size)) + header.
        let valid_steps = steps(g, valid);
        let valid_steps = match valid_steps {
            [rest @ .., last] if matches!(last.ins.flow, Flow::Jump(_)) => rest,
            _ => valid_steps,
        };
        let [scaled, header] = valid_steps else {
            return None;
        };
        if scaled.ins.word & 0xffe0fc00 != (0x8b000000 | (element.shift << 10))
            || source(scaled, 5)? != array
            || source(scaled, 16)? != offset
            || header.ins.word & 0xfffffc00 != 0x91008000
            || source(header, 5)? != out(scaled)?
        {
            return None;
        }
        let address = out(header)?;
        // The null path requires both start and count to be zero.
        let [or, cbz] = steps(g, null) else {
            return None;
        };
        if !private(&g.blocks[null], &[head])
            || or.ins.word & 0xffe0fc00 != 0x2a000000
            || ![(count, offset), (offset, count)].contains(&(source(or, 5)?, source(or, 16)?))
            || cbz.ins.word & 0xff000000 != 0x34000000
            || source(cbz, 0)? != out(or)?
        {
            return None;
        }
        let (empty, invalid) = branch(g, cbz)?;
        if !private(&g.blocks[invalid], &[null])
            || !private(&g.blocks[empty], &[null, invalid])
            || failure(g, m, invalid, empty)? != raise
        {
            return None;
        }
        let [zero_a, zero_b] = steps(g, empty) else {
            return None;
        };
        let exit = join(g, valid)?;
        let b = &g.blocks[exit];
        let ret = steps(g, exit).last()?;
        if exit != join(g, empty)? || b.preds.len() != 2 || ret.ins.word != 0xd65f03c0 {
            return None;
        }
        let phi = |id| b.phis.iter().find(|p| p.id == id && p.args.len() == 2);
        let low = phi(ret.read(0)?)?;
        let high = phi(self.analysis.root(ret.read(1)?))?;
        if arm(low, valid)? != address
            || arm(high, valid)? != count
            || arm(low, empty)? != zero(zero_a)?
            || arm(high, empty)? != zero(zero_b)?
            || [out(scaled)?, address, low.id, high.id]
                .iter()
                .any(|&id| g.uses[id as usize] != 1)
            || [source(extend, 5)?, count]
                .iter()
                .any(|&id| !info(id).is_some_and(|v| !v.by_ref && v.kind == 8))
        {
            return None;
        }
        Some(Slice {
            exit,
            address,
            offset,
            array,
            low: low.id,
            high: high.id,
        })
    }

    pub(in crate::emit) fn array_interval(&mut self, codes: &mut [Code]) {
        let Some(element) = element(self.model, self.model.md.methods[self.id].return_type) else {
            return;
        };
        for head in 0..self.g.blocks.len() {
            let Some(s) = self.checked_slice(head, &element) else {
                continue;
            };
            let b = &self.g.blocks[s.exit];
            if !codes[s.exit].body.is_empty()
                || codes[s.exit].exit.is_none()
                || b.preds.iter().any(|&p| !codes[p].body.is_empty())
                || [s.array, s.offset, s.low, s.high]
                    .iter()
                    .any(|&id| self.values[id as usize].is_empty())
            {
                continue;
            }
            // Preserve array identity even for a non-null, zero-length
            // slice. All arguments must be static so a ref struct never
            // crosses a dynamic call site.
            let name = if element.readonly {
                "ReadOnlySpan"
            } else {
                "Span"
            };
            let ty = self.model.ty(element.ty);
            let get = |id: Id| &self.values[id as usize];
            codes[s.exit].exit = Some(format!(
                "return new System.{name}<{ty}>(({ty}[]){}, (int){}, (int){});",
                get(s.array),
                get(s.low),
                get(s.high)
            ));
            self.values[s.address as usize] = self.values[s.offset as usize].clone();
        }
    }
}

#[cfg(test)]
mod tests;
