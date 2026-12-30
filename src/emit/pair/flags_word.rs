//! Project a low Boolean from a small record returned in X0. Automatic
//! layout is not a promise of declaration order. For such a record we
//! require an independent witness in the producing method.
use super::*;
use crate::graph::SP;

// The reload must consume the exact stack address passed to the constructor
// on every incoming edge. No store or call can intervene. Only inspect one
// bounded body, with no nested recovery or traversal of its callees.
fn returned_storage(g: &Graph) -> Option<u64> {
    let mut ctor = None;
    for b in &g.blocks {
        let (end, prior) = g.steps[b.ops.clone()].split_last()?;
        match end.ins.flow {
            Flow::Jump(pc) | Flow::Conditional(pc) => {
                if !g.blocks.iter().any(|block| block.start == pc)
                    || (matches!(end.ins.flow, Flow::Conditional(_)) && b.edges.len() != 2)
                {
                    return None;
                }
                continue;
            }
            Flow::Return if end.ins.mnemonic == "ret" => (),
            _ if !b.edges.is_empty() => continue,
            _ => return None,
        }
        let i = prior
            .iter()
            .rposition(|s| matches!(s.ins.flow, Flow::Call(_)))?;
        let call = &prior[i];
        let Flow::Call(addr) = call.ins.flow else {
            return None;
        };
        if ctor.replace(addr).is_some_and(|previous| previous != addr) {
            return None;
        }
        let epilogue = &prior[i + 1..];
        if epilogue
            .iter()
            .any(|s| s.ins.op != Op::Load || s.written(MEM).is_some())
        {
            return None;
        }
        let result = end.read(0)?;
        let load = epilogue.iter().find(|s| s.written(0) == Some(result))?;
        if load.ins.word & 0xffc003ff != 0xf94003e0 || load.read(MEM) != call.written(MEM) {
            return None;
        }
        let sp = load.read(SP)?;
        let offset = ((load.ins.word >> 10) & 4095) * 8;
        if offset > 4095 {
            return None;
        }
        let points_to = |id| {
            g.steps.iter().any(|s| {
                s.written(0) == Some(id)
                    && s.read(SP) == Some(sp)
                    && s.ins.word == 0x910003e0 | (offset << 10)
            })
        };
        let dst = call.read(0)?;
        if !points_to(dst) {
            let phi = b.phis.iter().find(|p| p.id == dst)?;
            if phi.args.is_empty()
                || phi
                    .args
                    .iter()
                    .any(|&(p, id)| p.is_none() || !points_to(id))
            {
                return None;
            }
        }
    }
    ctor
}

fn constructor(m: &Model<'_>, ty: i32, entry: u64, members: &[Field]) -> Option<()> {
    let id = m.unique(entry)?;
    let f = crate::specialize::class_signature(m, ty, id)?;
    if f.name != ".ctor"
        || f.flags & 0x450 != 0
        || f.parameters.len() != members.len()
        || m.info(f.return_type as u32)?.kind != 1
    {
        return None;
    }
    let code = m.native.bytes_at(entry, 4 * (members.len() + 1))?;
    if !code.ends_with(&0xd65f03c0u32.to_le_bytes()) {
        return None;
    }
    for (i, (field, param)) in members.iter().zip(f.parameters).enumerate() {
        let a = m.info(param.type_index as u32)?;
        let b = m.info(field.ty as u32)?;
        if a.by_ref
            || b.by_ref
            || a.kind != b.kind
            || a.data != b.data
            || (i > 0 && field.width == 1)
            || !(matches!(a.kind, 2..=11) || crate::infer::enum_storage(m, field.ty).is_some())
        {
            return None;
        }
        let word = u32::from_le_bytes(code.get(i * 4..i * 4 + 4)?.try_into().ok()?);
        if word & 0x3fc003ff != 0x39000000 | (i as u32 + 1)
            || (1i64 << (word >> 30)) != field.width
            || i64::from((word >> 10) & 4095) * field.width != field.offset - 16
        {
            return None;
        }
    }
    Some(())
}

impl Writer<'_> {
    pub(in crate::emit) fn returned_flag(&self, id: Id) -> Option<String> {
        let root = self.analysis.root(id);
        let prior = self.g.steps[..self.at]
            .iter()
            .rev()
            .take(24)
            .find(|s| s.written(0) == Some(root))?;
        let Flow::Call(addr) = prior.ins.flow else {
            return None;
        };
        let m = self.model;
        let producer = m.unique(addr)?;
        let ty = m.md.methods.get(producer)?.return_type;
        let t = m.info(ty as u32)?;
        if t.by_ref || t.kind != 0x15 {
            return None;
        }
        let d = m.md.types.get(t.definition? as usize)?;
        if d.bitfield & 3 != 1
            || d.flags & 0x10 != 0
            || !(2..=7).contains(&d.field_count)
            || !crate::layout::closed_element(m, t)
            || crate::layout::width(m, t)? != 8
        {
            return None;
        }
        let fields = crate::layout::fields(m, ty)?;
        let first = fields.first()?;
        if first.width != 1
            || first.offset != 16
            || m.info(first.ty as u32)?.kind != 2
            || fields.len() != d.field_count as usize
        {
            return None;
        }
        if d.flags & 0x18 == 8 {
            crate::layout::single_gpr_fields(m, t)?;
        } else {
            let (pc, bytes) = m.body(producer, 96).ok()?;
            if pc != addr {
                return None;
            }
            let g = Graph::build(pc, bytes, |_| 1, 1).ok()?;
            constructor(m, ty, returned_storage(&g)?, fields)?;
        }
        member(m, self.id, ty, self.values.get(root as usize)?, first)
    }
}

#[test]
fn stack_result_proof_needs_the_same_slot_on_every_path() {
    let graph = |w: &[u32]| {
        Graph::build(
            0x1000,
            &w.iter().flat_map(|v| v.to_le_bytes()).collect::<Vec<_>>(),
            |_| 1,
            1,
        )
        .unwrap()
    };
    let w = [
        0xb4000061, 0x910023e0, 0x14000002, 0x910023e0, 0x94000040, 0xa9414ff4, 0xf94007e0,
        0xd65f03c0,
    ];
    assert_eq!(returned_storage(&graph(&w)), Some(0x1110));
    for (i, bad) in [
        (1, 0x910043e0),
        (3, 0x910043e0),
        (5, 0xf90007e1),
        (6, 0xf9400be0),
        (4, 0xd63f0100),
        (0, 0xb40000c1),
    ] {
        let mut other = w;
        other[i] = bad;
        assert_eq!(returned_storage(&graph(&other)), None);
    }
}
