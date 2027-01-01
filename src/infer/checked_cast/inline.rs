//! Inline class tests on an already evaluated managed reference. A null
//! check dominates the header load. A depth guard must protect the exact
//! hierarchy slot whose comparison selects the result.
use super::*;
use crate::guard::class::pointer;

// A fixed TypeInfo slot address can have been hoisted into a callee-saved
// register. If it was calculated locally, account for the entire prefix.
// Object and metadata reads may be scheduled in either order.
pub(super) fn header(
    a: &Analysis,
    facts: &Facts,
    setup: &[&Step],
    expected: Id,
    class: Id,
    receiver: Id,
    memory: Id,
) -> Option<()> {
    let object = *setup.iter().find(|op| output(op) == Some(class))?;
    let target = *setup.iter().find(|op| output(op) == Some(expected))?;
    let prefix = setup
        .iter()
        .copied()
        .filter(|op| !std::ptr::eq(*op, object) && !std::ptr::eq(*op, target))
        .collect::<Vec<_>>();
    let (loaded, obj, 0) = pointer(object)? else {
        return None;
    };
    let (ty, ptr, off) = pointer(target)?;
    if class != loaded
        || expected != ty
        || expected == class
        || a.root(obj) != receiver
        || !facts.class_slots.contains_key(&expected)
        || [object, target].iter().any(|s| s.read(MEM) != Some(memory))
    {
        return None;
    }
    match prefix.as_slice() {
        [] => Some(()),
        [page]
            if matches!(page.ins.mnemonic.as_str(), "adrp" | "adr")
                && output(page) == Some(ptr) =>
        {
            Some(())
        }
        [page, slot] => {
            let (dst, base, _) = pointer(slot)?;
            (matches!(page.ins.mnemonic.as_str(), "adrp" | "adr")
                && dst == ptr
                && base == output(page)?
                && slot.read(MEM) == Some(memory)
                && off == 0
                && facts.fixed_slot_addresses.contains(&ptr))
            .then_some(())
        }
        _ => None,
    }
}

// Verify the full definition/use boundary. The single resulting phi is
// replaced by the assignment at the null check; no other SSA edge changes.
pub(super) fn private(g: &Graph, skip: &[usize], join: usize, head: usize) -> Option<()> {
    let mut uses = HashMap::new();
    for &b in skip {
        if b == 0 || b == join || b == head || !g.blocks[b].phis.is_empty() {
            return None;
        }
        for op in &g.steps[g.blocks[b].ops.clone()] {
            for &(_, id) in &op.inputs {
                *uses.entry(id).or_insert(0) += 1;
            }
        }
    }
    for p in &g.blocks[join].phis {
        for &(_, id) in &p.args {
            *uses.entry(id).or_insert(0) += 1;
        }
    }
    for &b in skip {
        for op in &g.steps[g.blocks[b].ops.clone()] {
            if op
                .outputs
                .iter()
                .any(|&(_, id)| g.uses[id as usize] != uses.get(&id).copied().unwrap_or(0))
            {
                return None;
            }
        }
    }
    Some(())
}

pub(super) fn zero_arm(g: &Graph, b: usize, to: u64) -> Option<Id> {
    let block = &g.blocks[b];
    if block.edges != [to] {
        return None;
    }
    let op = match &g.steps[block.ops.clone()] {
        [v] => v,
        [v, jump] if matches!(jump.ins.flow,Flow::Jump(t) if t==to) => v,
        _ => return None,
    };
    matches!(
        op.ins.word & 0xffff_ffe0,
        0xaa1f_03e0 | 0x2a1f_03e0 | 0x5280_0000 | 0xd280_0000
    )
    .then(|| output(op))?
}

pub(super) struct Depth<'a> {
    pub class: Id,
    pub prefix: Vec<&'a Step>,
    pub fail: usize,
    pub memory: Id,
}

pub(super) fn hierarchy_depth<'a>(
    g: &'a Graph,
    m: &Model<'_>,
    prev: usize,
    b: usize,
    ops: &[Step],
) -> Option<Depth<'a>> {
    let tail = &g.blocks[b];
    let depth = &g.blocks[prev];
    let early = &g.steps[depth.ops.clone()];
    let mem = ops[0].read(MEM)?;
    let [setup @ .., compare, branch] = early else {
        return None;
    };
    if !(4..=6).contains(&setup.len()) {
        return None;
    }
    // A scheduler may load the object's depth before it finishes
    // materializing TypeInfo. Follow the comparison's SSA inputs.
    let a = op_id(compare, 0)?;
    let b = op_id(compare, 1)?;
    if a == b {
        return None;
    }
    let actual = setup.iter().find(|s| output(s) == Some(a))?;
    let required = setup.iter().find(|s| output(s) == Some(b))?;
    let class = hierarchy_reads(m.md.version, [actual, required, compare, branch], ops, mem)?;
    let prefix = setup
        .iter()
        .filter(|s| output(s) != Some(a) && output(s) != Some(b))
        .collect::<Vec<_>>();
    let [a, z] = depth.edges[..] else { return None };
    let failed = match early.last()?.ins.mnemonic.as_str() {
        "b.hs" if a == tail.start => z,
        "b.lo" if z == tail.start => a,
        _ => return None,
    };
    Some(Depth {
        class,
        prefix,
        fail: *g.index.get(&failed)?,
        memory: mem,
    })
}

impl Analysis {
    pub(super) fn inline_test(
        &self,
        g: &Graph,
        m: &Model<'_>,
        facts: &Facts,
        b: usize,
        method: usize,
    ) -> Option<Projection> {
        let tail = &g.blocks[b];
        let [to] = tail.edges[..] else { return None };
        if !(4..=6).contains(&tail.ops.len()) {
            return None;
        }
        let ops = &g.steps[tail.ops.clone()];
        let [.., cmp, select] = ops else { return None };
        let boolean = match select.ins.word {
            w if w & 0xffff_ffe0 == 0x1a9f_17e0 => true, // CSET Wd,EQ
            w if w & 0xffff_fc00 == 0x9a9f_0000 => false, // CSEL Xd,Xn,XZR,EQ
            _ => return None,
        };
        if cmp.ins.word & 0xffe0_fc1f != 0xeb00_001f {
            return None;
        }
        let expected = op_id(cmp, 1)?;
        let ty = *facts.classes.get(&expected)?;
        let info = m.info(ty as u32)?;
        let d = m.md.types.get(info.definition? as usize)?;
        if self.class(expected) != Some(ty)
            || info.by_ref
            || info.kind != 0x12
            || d.flags & 0x20 != 0
            || d.bitfield & 1 != 0
            || d.generic_container != -1
            || d.declaring_type != -1
        {
            return None;
        }
        let mut skip = vec![b];
        let [prev] = tail.preds[..] else { return None };
        let (start, class, prefix, fail, mem) =
            if ops.len() == 5 && ops[1].ins.word & 0xffe0_fc00 == 0x8b00_0c00 {
                let depth = hierarchy_depth(g, m, prev, b, ops)?;
                skip.push(prev);
                (
                    prev,
                    depth.class,
                    depth.prefix,
                    Some(depth.fail),
                    depth.memory,
                )
            } else {
                // A class-pointer comparison represents 'is'/'as' only for
                // a sealed reference type with no generic variance.
                if d.flags & 0x100 == 0 {
                    return None;
                }
                (
                    b,
                    op_id(cmp, 0)?,
                    ops[..ops.len() - 2].iter().collect::<Vec<_>>(),
                    None,
                    ops[0].read(MEM)?,
                )
            };
        let [head] = g.blocks[start].preds[..] else {
            return None;
        };
        let pre = &g.blocks[head];
        let step = pre.ops.end.checked_sub(1)?;
        let guard = &g.steps[step];
        let [null, nonnull] = pre.edges[..] else {
            return None;
        };
        if guard.ins.word >> 24 != 0xb4 || nonnull != g.blocks[start].start || null == nonnull {
            return None;
        }
        let value = op_id(guard, 0)?;
        let root = self.root(value);
        if !reference(m, m.info(self.ty(value)? as u32)?)
            || !boolean && self.root(op_id(select, 1)?) != root
        {
            return None;
        }
        header(self, facts, &prefix, expected, class, root, mem)?;
        let success = *g.index.get(&to)?;
        let join = &g.blocks[success];
        let [phi] = join.phis.as_slice() else {
            return None;
        };
        let arg = |from| phi.args.iter().find(|x| x.0 == Some(from)).map(|x| x.1);
        if success == 0 || success == head || phi.reg >= 31 || arg(b)? != output(select)? {
            return None;
        }
        if let Some(f) = fail {
            let zero = &g.blocks[f];
            let mut preds = vec![start];
            if null == zero.start {
                preds.push(head)
            }
            if zero.preds.len() != preds.len()
                || !preds.iter().all(|q| zero.preds.contains(q))
                || arg(f)? != zero_arm(g, f, to)?
            {
                return None;
            }
            skip.push(f);
        }
        if null == to {
            if boolean || arg(head)? != value {
                return None;
            }
        } else if Some(*g.index.get(&null)?) != fail {
            return None;
        }
        let count = 1 + usize::from(fail.is_some()) + usize::from(null == to);
        if join.preds.len() != count || phi.args.len() != count {
            return None;
        }
        if boolean {
            // Keep Boolean and integer consumers distinct.
            let result = m.info(m.md.methods[method].return_type as u32)?;
            let end = g.steps.get(join.ops.end.checked_sub(1)?)?;
            if result.kind != 2
                || result.by_ref
                || g.uses[phi.id as usize] != 1
                || end.ins.word != 0xd65f03c0
                || end.read(0) != Some(phi.id)
            {
                return None;
            }
        }
        private(g, &skip, success, head)?;
        let destination = if boolean {
            Destination::Is(phi.id)
        } else {
            Destination::As(phi.id)
        };
        Some(Projection {
            head,
            step,
            success,
            skip,
            checked: Checked {
                value,
                ty,
                destination,
            },
        })
    }
}

// Equal class pointers prove exact runtime type, including for unsealed
// classes. Keep both original control-flow edges; a null receiver must still
// throw at the header read. Never treat this test as assignability.
impl Analysis {
    pub(crate) fn exact_test(
        &self,
        g: &Graph,
        m: &Model<'_>,
        facts: &Facts,
        ops: &[Step],
    ) -> Option<(Id, i32)> {
        use crate::graph::FLAGS;
        let [left, right, cmp, use_flags] = ops else {
            return None;
        };
        if cmp.ins.word & 0xffe0_fc1f != 0xeb00_001f {
            return None;
        }
        let (first, base, offset) = pointer(left)?;
        let (last, other, shift) = pointer(right)?;
        let (actual, obj, off, expected) = if facts.class_slots.contains_key(&last) {
            (first, base, offset, last)
        } else if facts.class_slots.contains_key(&first) {
            (last, other, shift, first)
        } else {
            return None;
        };
        let a = op_id(cmp, 0)?;
        let b = op_id(cmp, 1)?;
        let flags = cmp.written(FLAGS)?;
        if off != 0
            || !((a == actual && b == expected) || (a == expected && b == actual))
            || use_flags.read(FLAGS) != Some(flags)
            || [actual, expected, flags]
                .iter()
                .any(|&id| g.uses[id as usize] != 1)
            || left.read(MEM)? != right.read(MEM)?
            || !reference(m, m.info(self.ty(obj)? as u32)?)
        {
            return None;
        }
        match use_flags.ins.word {
            w if w & 0xff00_001e == 0x5400_0000 => (), // B.EQ/NE
            w if w & 0xffff_efe0 == 0x1a9f_07e0 => (), // CSET Wd,EQ/NE
            w if w & 0xffff_fc00 == 0x9a9f_0000 && op_id(use_flags, 1)? == obj => (),
            _ => return None,
        }
        let ty = *facts.classes.get(&expected)?;
        let info = m.info(ty as u32)?;
        let d = m.md.types.get(info.definition? as usize)?;
        (self.class(expected) == Some(ty)
            && info.kind == 0x12
            && !info.by_ref
            && d.flags & 0x20 == 0
            && d.bitfield & 1 == 0
            && d.generic_container == -1)
            .then_some((obj, ty))
    }

    // Do not narrow a merge with an unrelated, untyped incoming value.
    pub(crate) fn exact_merge(
        &mut self,
        phi: &crate::graph::Phi,
        select: Id,
        ty: i32,
        zero: impl Fn(usize, Id) -> bool,
    ) -> bool {
        if !phi.args.iter().all(|&(from, v)| {
            from.is_some_and(|p| v == select || self.ty(v) == Some(ty) || zero(p, v))
        }) {
            return false;
        }
        match self.tags[phi.id as usize] {
            Tag::Unknown => self.tags[phi.id as usize] = Tag::Value(ty),
            Tag::Value(t) if t == ty => {}
            _ => return false,
        }
        true
    }
}
