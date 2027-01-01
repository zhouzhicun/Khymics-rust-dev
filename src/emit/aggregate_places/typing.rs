//! Use the induction proof for scalar declarations too. A physical X
//! register can hold an array, its length, an index or a scaled pointer.
//! Never propagate an index type backwards through a pointer expression.
use super::*;
use crate::infer::{Access, ScalarPath};
use std::collections::HashSet;

fn incoming(p: &Phi) -> impl Iterator<Item = Id> + '_ {
    p.args.iter().map(|&(_, v)| v)
}
fn number_use(s: &Step) -> bool {
    matches!(s.ins.mnemonic.as_str(),"cmp"|"cbz"|"cbnz")
        || s.ins.word&0xffff_fc00 == 0x9240_7c00 // low 32 bits of X
        || s.ins.word&0x7fff_fc00 == 0x5100_0400 // length - 1
}
fn source(w: &Writer<'_>, s: &Step, r: Reg) -> Option<i32> {
    let m = w.model;
    if let Flow::Call(pc) = s.ins.flow {
        if r != 0 {
            return None;
        }
        if let Some(c) = w.metadata.call(s, pc) {
            return matches!(c.op, crate::semantic::ClassOp::NewArray { .. }).then_some(c.ty);
        }
        let id = m.unique(pc)?;
        let f = m.md.methods.get(id)?;
        return (m.return_mask(id) == 1
            && !m.helpers.contains_key(&pc)
            && f.generic_container < 0
            && !w.analysis.specialized.contains_key(&s.ins.pc))
        .then_some(f.return_type);
    }
    if s.ins.op == Op::Load
        && crate::stack::layout(&s.ins) == Some((8, 1))
        && let Access::Member(_, f) = w.analysis.access(m, s, 0, 8)?
    {
        return Some(f.ty);
    }
    None
}
fn array(w: &Writer<'_>, ty: i32) -> Option<String> {
    let m = w.model;
    let t = m.info(ty as u32)?;
    if t.kind != 0x1d || t.by_ref {
        return None;
    }
    let elem = m.native.type_at(t.data)?;
    if elem.by_ref || !matches!(elem.kind, 0x11 | 0x12) {
        return None;
    }
    let name = exact::public_type(m.typedef(elem.definition?))?;
    Some(format!("{name}[]"))
}

// Only numeric comparisons prove a managed Int32 bound. Check the flags,
// the exit target and that no path from the header reaches the update
// without passing through the unsigned array check.
fn bounded(l: &Loop<'_>, counter: Id, add: usize, bounds: &HashSet<Id>) -> bool {
    let g = l.g;
    let Some(&head) = g.index.get(&l.header.start) else {
        return false;
    };
    let mut reachable = 1u32;
    for b in head..=l.latch {
        let block = &g.blocks[b];
        if b != head
            && !block
                .preds
                .iter()
                .any(|&pred| reachable & (1 << (pred - head)) != 0)
        {
            continue;
        }
        if block.preds.iter().any(|&pred| b != head && pred >= b) || block.ops.contains(&add) {
            return false;
        }
        let Some((br, ops)) = g.steps[block.ops.clone()].split_last() else {
            return false;
        };
        if let Some(cmp) = ops.last()
            && matches!(
                cmp.ins.word & 0xffe0_fc1f,
                0xeb00_001f | 0xeb20_401f | 0x6b00_001f | 0xeb20_c01f
            )
            && read(cmp, 5) == Some(counter)
            && read(cmp, 16).is_some_and(|v| bounds.contains(&v))
            && cmp.written(FLAGS).is_some()
            && cmp.written(FLAGS) == br.read(FLAGS)
            && br.ins.word & 0xff00_001f == 0x5400_0002
            && matches!(br.ins.flow,Flow::Conditional(target) if g.index.get(&target).is_some_and(|id|!(head..=l.latch).contains(id)))
        {
            reachable &= !(1 << (b - head));
            continue;
        }
        reachable |= 1 << (b - head);
    }
    true
}

fn array_read(w: &Writer<'_>, s: &Step, r: Reg) -> bool {
    if s.ins.op != Op::Load
        || !s
            .ins
            .memory
            .as_ref()
            .is_some_and(|mem| !mem.writeback && reg(&mem.base) == Some(r))
    {
        return false;
    }
    let Some((width, n)) = crate::stack::layout(&s.ins) else {
        return false;
    };
    (0..n).all(|i| {
        matches!(
            w.analysis.access(w.model, s, i, width),
            Some(Access::Length(_) | Access::Index { .. } | Access::VectorField(..))
        ) || matches!(
            w.analysis.scalar_path(w.model, s, i, width, None),
            Some(ScalarPath::Array { .. })
        )
    })
}
impl Plan {
    pub(super) fn declarations(&self, w: &mut Writer<'_>) {
        let g = w.g;
        let a = &w.analysis;
        let mut arrays = HashMap::new();
        let mut lengths = HashMap::new();
        let mut lanes = HashSet::new();
        let mut indices = HashMap::new();
        for (i, s) in g.steps.iter().enumerate() {
            if let Some((dst, src)) = crate::semantic::vector_copy(s)
                && lanes.contains(&src)
            {
                lanes.insert(dst);
            }
            let r = if matches!(s.ins.flow, Flow::Call(_)) {
                0
            } else if let Some(r) = s.ins.operands.first().and_then(|op| reg(op)) {
                r
            } else {
                continue;
            };
            let Some(dst) = s.written(r) else {
                continue;
            };
            if let Some(name) = source(w, s, r).and_then(|t| array(w, t))
                && a.ty(dst).and_then(|t| array(w, t)).as_ref() == Some(&name)
            {
                arrays.insert(dst, name);
            }
            if s.ins.op == Op::Load
                && let Some((bytes, n)) = crate::stack::layout(&s.ins)
            {
                if r < SP
                    && n == 1
                    && matches!(bytes, 4 | 8)
                    && matches!(a.access(w.model, s, 0, bytes), Some(Access::Length(_)))
                {
                    lengths.insert(dst, if bytes == 4 { "int" } else { "long" });
                }
                if bytes == 4 && n <= s.ins.operands.len() {
                    for (j, op) in s.ins.operands[..n].iter().enumerate() {
                        if op.starts_with('s')
                            && let Some(out) = reg(op).and_then(|r| s.written(r))
                            && (matches!(self.actions.get(&i), Some(Action::Lanes { .. }))
                                || matches!(a.scalar_path(w.model,s,j,bytes,None),Some(ScalarPath::Array{field,..}) if w.model.info(field.ty as u32).is_some_and(|t|t.kind==0xc && !t.by_ref)))
                        {
                            lanes.insert(out);
                        }
                    }
                }
            }
        }
        let mut phi_sources = HashMap::new();
        for s in &g.steps {
            if s.ins.word & 0xffff_fc00 == 0x9240_7c00
                && let Some(src) = read(s, 5)
                && lengths.contains_key(&src)
                && let Some(out) = s.written((s.ins.word & 31) as Reg)
            {
                lengths.insert(out, "long");
                phi_sources.insert(out, src);
            }
        }
        let mut bounds: HashSet<_> = lengths.keys().copied().collect();
        for p in g.blocks.iter().flat_map(|b| &b.phis) {
            if !p.args.is_empty()
                && p.args
                    .iter()
                    .all(|&(pred, v)| pred.is_some() && lengths.contains_key(&v))
            {
                bounds.insert(p.id);
            }
        }
        for (b, block) in g.blocks.iter().enumerate() {
            for p in &block.phis {
                if p.args.is_empty() || p.args.iter().any(|(pred, _)| pred.is_none()) {
                    continue;
                }
                if p.reg >= V0 && p.reg < FLAGS && incoming(p).all(|v| lanes.contains(&a.root(v))) {
                    lanes.insert(p.id);
                }
                if p.reg >= SP {
                    continue;
                }
                if let Some(name) = a.ty(p.id).and_then(|ty| array(w, ty))
                    && incoming(p).all(|v| arrays.get(&a.root(v)) == Some(&name))
                {
                    arrays.insert(p.id, name);
                }
                let Some(l) = Loop::new(g, b) else {
                    continue;
                };
                let Some((start, add)) = l.defs(p) else {
                    continue;
                };
                let init = &g.steps[start];
                let step = &g.steps[add];
                if self
                    .actions
                    .values()
                    .any(|ac| matches!(ac,Action::Lanes{counter,..} if *counter==p.id))
                    && seed(init.ins.word).is_some_and(|n| n <= 1)
                    && delta(step, p.id) == Some(1)
                {
                    let ty = if bounded(&l, p.id, add, &bounds) {
                        "int"
                    } else {
                        "long"
                    };
                    indices.insert(p.id, (ty, input(p, l.latch).unwrap()));
                }
                // A high-word accumulator must be seeded and advanced in
                // 64-bit registers, without an intermediate W truncation.
                if init.ins.word & !31 == 0xd2c00020
                    && step.ins.word & 0xffe0_fc00 == 0x8b00_0000
                    && read(step, 5) == Some(p.id)
                    && read(step, 16)
                        .and_then(|id| at(g, 0..add, id))
                        .is_some_and(|i| g.steps[i].ins.word & !31 == 0xd2c00020)
                {
                    indices.insert(p.id, ("long", input(p, l.latch).unwrap()));
                }
            }
        }
        for (i, s) in g.steps.iter().enumerate() {
            if self.actions.contains_key(&i) {
                continue;
            }
            for &(r, v) in &s.inputs {
                let id = a.root(v);
                if arrays.contains_key(&id)
                    && !(s.ins.word & 0xffe0_ffe0 == 0xaa00_03e0
                        || matches!(s.ins.mnemonic.as_str(), "cbz" | "cbnz")
                        || s.ins.flow == Flow::Return
                            && r == 0
                            && array(w, w.model.md.methods[w.id].return_type).as_ref()
                                == arrays.get(&id)
                        || array_read(w, s, r)
                        || s.ins.word & 0xffe0_fc00 == 0x8b00_0c00
                            && read(s, 5) == Some(v)
                            && w.indexed_address(s, &g.steps[i + 1..]).is_some())
                {
                    arrays.remove(&id);
                }
                if lengths.contains_key(&id)
                    && !number_use(s)
                    && !matches!(s.ins.flow,Flow::Call(pc)if r==1 && w.metadata.call(s,pc).is_some_and(|c|matches!(c.op,crate::semantic::ClassOp::NewArray{..})))
                {
                    lengths.remove(&id);
                }
                indices.retain(|&counter, (name, next)| {
                    if v != counter && v != *next {
                        return true;
                    }
                    if *name == "long"
                        && !self
                            .actions
                            .values()
                            .any(|ac| matches!(ac,Action::Lanes{counter:id,..} if counter==*id))
                    {
                        return s.ins.word & 0xffff_fc00 == 0x9360_fc00
                            || s.written(r) == Some(*next);
                    }
                    number_use(s)
                        || delta(s, counter) == Some(1)
                        || s.ins.word & 0xffe0_ffe0 == 0x2a00_03e0
                        || s.ins.word & 0xffe0_fc00 == 0x8b00_0c00 && read(s, 16) == Some(v)
                });
            }
        }
        for p in g.blocks.iter().flat_map(|b| &b.phis) {
            if !p.args.is_empty()
                && incoming(p).all(|v| lengths.contains_key(&v))
                && p.args.iter().all(|(pred, _)| pred.is_some())
                && g.steps
                    .iter()
                    .all(|s| s.read(p.reg) != Some(p.id) || number_use(s))
            {
                lengths.insert(p.id, "long");
            }
        }
        for (id, name) in arrays {
            if !self.retired.contains(&id) {
                w.array_types.entry(id).or_insert(name);
            }
        }
        for (id, ty) in lengths
            .into_iter()
            .chain(indices.into_iter().map(|(id, (ty, _))| (id, ty)))
            .chain(lanes.into_iter().map(|v| (v, "float")))
        {
            if !phi_sources.contains_key(&id) {
                w.place_types.entry(id).or_insert_with(|| ty.into());
            }
        }
    }
}
