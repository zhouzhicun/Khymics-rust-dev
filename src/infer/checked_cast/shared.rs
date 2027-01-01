//! A failure block can be shared with other expressions. Redirecting the
//! whole check would erase their incoming values. Keep the original branch
//! out of the depth block, including its failure arm and the result phi.
use super::*;

struct Shared {
    guard: usize,
    depth: usize,
    table: usize,
    fail: usize,
    success: usize,
    value: Id,
    ty: i32,
    selected: Option<Id>,
}

impl Analysis {
    pub(crate) fn project_shared_tests(
        &self,
        g: &Graph,
        m: &Model<'_>,
        facts: &Facts,
        plan: &mut lookup::LookupPlan,
        method: usize,
        checks: &mut HashMap<usize, Checked>,
    ) {
        if facts.class_slots.is_empty() {
            return;
        }
        for b in 1..g.blocks.len() {
            if let Some(test) = self.shared_test(g, m, facts, b, method) {
                test.project(g, plan, checks);
            }
        }
    }

    fn shared_test(
        &self,
        g: &Graph,
        m: &Model<'_>,
        facts: &Facts,
        b: usize,
        method: usize,
    ) -> Option<Shared> {
        let table = &g.blocks[b];
        if !(5..=6).contains(&table.ops.len()) {
            return None;
        }
        let ops = &g.steps[table.ops.clone()];
        let [_, add, _, cmp, last, rest @ ..] = ops else {
            return None;
        };
        if add.ins.word & 0xffe0_fc00 != 0x8b00_0c00 || cmp.ins.word & 0xffe0_fc1f != 0xeb00_001f {
            return None;
        }
        let [prev] = table.preds[..] else {
            return None;
        };
        let depth = &g.blocks[prev];
        let [head] = depth.preds[..] else {
            return None;
        };
        let pre = &g.blocks[head];
        let guard = &g.steps[pre.ops.end.checked_sub(1)?];
        let [null, non_null] = pre.edges[..] else {
            return None;
        };
        if guard.ins.word >> 24 != 0xb4 || null == non_null || non_null != depth.start {
            return None;
        }
        let test = inline::hierarchy_depth(g, m, prev, b, ops)?;
        let fail = &g.blocks[test.fail];
        if fail.start != null || !fail.phis.is_empty() || [head, prev, b].contains(&test.fail) {
            return None;
        }
        let expected = op_id(cmp, 1)?;
        let ty = *facts.classes.get(&expected)?;
        let info = m.info(ty as u32)?;
        let target = info.definition? as usize;
        let d = m.md.types.get(target)?;
        if self.class(expected) != Some(ty)
            || info.by_ref
            || info.kind != 0x12
            || d.flags & 0x20 != 0
            || d.bitfield & 1 != 0
            || d.generic_container != -1
            || d.declaring_type != -1
            || d.flags & 7 > 1
            || d.flags & 7 == 0
                && m.image_of_type.get(target)?
                    != m.image_of_type
                        .get(m.md.methods[method].declaring_type as usize)?
        {
            return None;
        }
        let value = op_id(guard, 0)?;
        let root = self.root(value);
        if !reference(m, m.info(self.ty(value)? as u32)?) {
            return None;
        }
        inline::header(
            self,
            facts,
            &test.prefix,
            expected,
            test.class,
            root,
            test.memory,
        )?;
        let (success, selected) = match table.edges.as_slice() {
            [to] if last.ins.word & 0xffff_fc00 == 0x9a9f_0000
                && self.root(op_id(last, 1)?) == root
                && (rest.is_empty()
                    || matches!(rest,[x] if matches!(x.ins.flow,Flow::Jump(t) if t==*to))) =>
            {
                let success = *g.index.get(to)?;
                let join = &g.blocks[success];
                let [phi] = join.phis.as_slice() else {
                    return None;
                };
                let result = m.info(m.md.methods[method].return_type as u32)?;
                let id = output(last)?;
                let zero = inline::zero_arm(g, test.fail, *to)?;
                if phi.reg != 0
                    || join.preds.len() != 2
                    || phi.args.len() != 2
                    || !phi.args.contains(&(Some(b), id))
                    || !phi.args.contains(&(Some(test.fail), zero))
                    || g.uses[id as usize] != 1
                    || g.uses[phi.id as usize] != 1
                    || !matches!(g.steps.get(join.ops.end.checked_sub(1)?),Some(ret) if ret.ins.word==0xd65f03c0 && ret.read(0)==Some(phi.id))
                    || result.by_ref
                    || result.kind != 0x12
                    || result.definition != info.definition
                {
                    return None;
                }
                (success, Some(id))
            }
            [failed, to] if *failed == null && last.ins.mnemonic == "b.ne" && rest.is_empty() => {
                let success = *g.index.get(to)?;
                if !g.blocks[success].phis.is_empty() {
                    return None;
                }
                (success, None)
            }
            _ => return None,
        };
        if [head, prev, b, test.fail].contains(&success) {
            return None;
        }
        inline::private(g, &[prev, b], success, head)?;
        Some(Shared {
            guard: head,
            depth: prev,
            table: b,
            fail: test.fail,
            success,
            value,
            ty,
            selected,
        })
    }
}

impl Shared {
    fn project(
        self,
        g: &Graph,
        plan: &mut lookup::LookupPlan,
        checks: &mut HashMap<usize, Checked>,
    ) {
        let Self {
            guard,
            depth,
            table,
            fail,
            success,
            value,
            ty,
            selected,
        } = self;
        if [guard, depth, table, fail, success].iter().any(|&i| {
            plan.skip.get(i) == Some(&true)
                || plan.fallthrough.get(i) == Some(&true)
                || plan.redirect.contains_key(&i)
                || g.blocks[i].ops.clone().any(|k| checks.contains_key(&k))
        }) {
            return;
        }
        let positive = g.blocks[depth].edges[0] == g.blocks[table].start;
        plan.skip.resize(g.blocks.len(), false);
        plan.fallthrough.resize(g.blocks.len(), false);
        // Both null and depth mismatch enter exactly the same block.
        // The 'is' or 'as' in the depth block now performs both tests.
        // A B.NE on the table result can only fall through on success.
        // No other predecessor or phi input is redirected.
        plan.fallthrough[guard] = true;
        if selected.is_none() {
            plan.fallthrough[table] = true;
        }
        for (i, destination) in [
            (g.blocks[guard].ops.end - 1, Destination::HierarchySkip),
            (
                g.blocks[depth].ops.start,
                Destination::Hierarchy { positive, selected },
            ),
            (g.blocks[table].ops.start, Destination::HierarchySkip),
        ] {
            checks.insert(
                i,
                Checked {
                    value,
                    ty,
                    destination,
                },
            );
        }
    }
}
