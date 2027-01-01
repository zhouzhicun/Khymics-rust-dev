//! Keep the nominal element, stride and subscript extension tied to SSA
//! definitions. Both scalar field accesses and calls on mutable array
//! elements consume the same proof of an exact product.
pub(crate) mod cursor;
pub(crate) mod dimensions;
use crate::{
    arm64::Flow,
    graph::{Graph, Id, Reg, Step, reg},
    infer::Analysis,
    model::Model,
};

pub(crate) struct Product {
    pub(crate) base: Id,
    pub(crate) index: Id,
    pub(crate) signed: bool,
    pub(crate) stride: i64,
}
impl Product {
    pub(crate) fn prove(
        m: &Model<'_>,
        g: &Graph,
        a: &Analysis,
        args: &[Option<i32>],
        at: usize,
    ) -> Option<Self> {
        let op = g.steps.get(at)?;
        let base = a.root(op.read(reg(op.ins.operands.get(3)?)?)?);
        let stride = crate::layout::width(m, m.native.type_at(a.array_element_address(m, base)?)?)?;
        let (index, signed) = subscript(g, at, stride)?;
        // Register width alone cannot justify casting a managed reference,
        // floating value or boolean to an array subscript.
        let src = a.root(index);
        if let Some(ty) = args
            .get(src as usize)
            .copied()
            .flatten()
            .or_else(|| a.ty(src))
        {
            let t = m.info(ty as u32)?;
            if t.by_ref || !matches!(t.kind, 3..=11) {
                return None;
            }
        }
        Some(Self {
            base,
            index,
            signed,
            stride,
        })
    }
}

fn subscript(g: &Graph, at: usize, stride: i64) -> Option<(Id, bool)> {
    let op = g.steps.get(at)?;
    let narrow = match op.ins.word & 0xffe08000 {
        0x9b200000 => Some(true),
        0x9ba00000 => Some(false),
        0x9b000000 => None,
        _ => return None,
    };
    let source = |n: usize| op.read(reg(op.ins.operands.get(n)?)?);
    let definition = |id| {
        g.steps[..at]
            .iter()
            .rev()
            .take(128)
            .find(|s| s.outputs.iter().any(|&(_, out)| out == id))
    };
    let constant = |id| {
        definition(id).is_some_and(|s| {
            s.ins.word & 0x7fe00000 == 0x52800000 && i64::from((s.ins.word >> 5) & 65535) == stride
        })
    };
    let (x, y) = (source(1)?, source(2)?);
    let idx = if constant(y) {
        x
    } else if constant(x) {
        y
    } else {
        return None;
    };
    // A full MADD X consumes the high word as well.
    match narrow {
        Some(sign) => Some((idx, sign)),
        None => extended_index(definition(idx)?, idx),
    }
}

/// An address consumed by a direct instance getter. Indexing the array
/// itself preserves any mutations made by a struct getter.
pub(crate) struct Receiver {
    pub(crate) base: Id,
    pub(crate) index: Option<(Id, bool)>,
}
impl Receiver {
    pub(crate) fn prove(
        m: &Model<'_>,
        g: &Graph,
        a: &Analysis,
        args: &[Option<i32>],
        at: usize,
        owner: u32,
    ) -> Option<Self> {
        let (add, src) = payload_base(g, at)?;
        let (base, index) = if a.array_element_address(m, a.root(src)).is_some() {
            (a.root(src), None)
        } else {
            let i = add.checked_sub(1)?;
            let step = g.steps.get(i)?;
            if step.written((step.ins.word & 31) as Reg)? != src || g.uses[src as usize] != 1 {
                return None;
            }
            let p = Product::prove(m, g, a, args, i)?;
            (p.base, Some((p.index, p.signed)))
        };
        let elem = m.native.type_at(a.array_element_address(m, base)?)?;
        let d = m.md.types.get(owner as usize)?;
        if elem.by_ref
            || elem.kind != 0x11
            || elem.definition != Some(owner)
            || d.bitfield & 3 != 1
            || d.generic_container != -1
        {
            return None;
        }
        Some(Self { base, index })
    }
}
fn payload_base(g: &Graph, at: usize) -> Option<(usize, Id)> {
    let call = g.steps.get(at)?;
    if !matches!(call.ins.flow, Flow::Call(_)) {
        return None;
    }
    let receiver = call.read(0)?;
    if g.uses[receiver as usize] != 1 {
        return None;
    }
    // A compiler can reuse an element address across calls. Follow
    // only the exact 64-bit copy of that SSA value, never a register
    // number, a truncation, or a join over potentially distinct arrays.
    let definition = |id| {
        g.steps[..at]
            .iter()
            .enumerate()
            .rev()
            .take(256)
            .find(|(_, step)| step.outputs.iter().any(|&(_, out)| out == id))
    };
    let (i, step) = definition(receiver)?;
    let (i, step) = if step.ins.word & 0xffe0ffff == 0xaa0003e0 {
        definition(step.read(((step.ins.word >> 16) & 31) as Reg)?)?
    } else {
        (i, step)
    };
    // ADD Xd,Xn,#32. Reject the length header, partial elements,
    // shifted immediates, and arithmetic producing another value.
    if step.ins.word & 0xfffffc00 != 0x91008000 {
        return None;
    }
    Some((i, step.read(((step.ins.word >> 5) & 31) as Reg)?))
}

// SXTW and MOV Wd,Wn are the signed and zero-extended variants of a
// 32-bit subscript. A shift, a 64-bit move, or another definition fails.
fn extended_index(def: &Step, dst: Id) -> Option<(Id, bool)> {
    let w = def.ins.word;
    let r = (w & 31) as Reg;
    if r == 31 || def.written(r)? != dst {
        return None;
    }
    let (src, signed) = if w & 0xffff_fc00 == 0x9340_7c00 {
        ((w >> 5) & 31, true)
    } else if w & 0xffe0_ffe0 == 0x2a00_03e0 {
        ((w >> 16) & 31, false)
    } else {
        return None;
    };
    if src == 31 {
        return None;
    }
    Some((def.read(src as Reg)?, signed))
}

#[cfg(test)]
mod tests {
    use super::*;
    fn address_graph(product: u32, add: u32) -> Graph {
        let bytes = [
            0x52800595u32,
            product,
            add,
            0xaa1f03e1,
            0x94000010,
            0xd65f03c0,
        ]
        .into_iter()
        .flat_map(u32::to_le_bytes)
        .collect::<Vec<_>>();
        Graph::build(0x1000, &bytes, |_| 1, 1).unwrap()
    }
    #[test]
    fn array_receiver_requires_payload_start_and_scaled_index() {
        let g = address_graph(0x9bb54e88, 0x91008100);
        assert_eq!(
            payload_base(&g, 4),
            Some((2, g.steps[1].written(8).unwrap()))
        );
        assert_eq!(subscript(&g, 1, 44), Some((20, false)));
        assert_eq!(subscript(&g, 1, 40), None);
        let g = address_graph(0x9b354e88, 0x91006100); // SMADDL, header
        assert_eq!(subscript(&g, 1, 44), Some((20, true)));
        assert_eq!(payload_base(&g, 4), None);
        let g = address_graph(0x9b154e88, 0x91008101); // full-width unknown, wrong destination
        assert_eq!(subscript(&g, 1, 44), None);
        assert_eq!(payload_base(&g, 4), None);
    }
    #[test]
    fn reused_address_requires_an_exact_pointer_copy() {
        for (mov, expected) in [
            (0xaa1503e0, Some((0, 20))),
            (0x2a1503e0, None),
            (0xaa1603e0, None),
            (0xaa1507e0, None),
        ] {
            let bytes = [
                0x91008295u32,
                0x94000010,
                mov,
                0xaa1f03e1,
                0x94000010,
                0xd65f03c0,
            ]
            .into_iter()
            .flat_map(u32::to_le_bytes)
            .collect::<Vec<_>>();
            let g = Graph::build(0x1000, &bytes, |_| 1, 1).unwrap();
            assert_eq!(payload_base(&g, 4), expected);
        }
    }
    #[test]
    fn full_register_index_needs_exact_extension_and_ssa_definition() {
        for (word, expected) in [
            (0x93407d4au32, Some((10, true))),
            (0x2a1403e8, Some((20, false))),
            (0xaa1403e8, None), // unproven upper word
            (0x2a1407e8, None), // shifted
            (0x9340794a, None), // 31-bit extraction
            (0x2a1f03e8, None),
        ] {
            let bytes = [word, 0xd65f03c0]
                .into_iter()
                .flat_map(u32::to_le_bytes)
                .collect::<Vec<_>>();
            let g = Graph::build(0x1000, &bytes, |_| 0, 0).unwrap();
            let d = &g.steps[0];
            let id = d.written((word & 31) as Reg).unwrap();
            assert_eq!(extended_index(d, id), expected);
            assert_eq!(extended_index(d, id + 1), None);
        }
    }
}
