//! A checked class cast narrows virtual receivers only on the success edge.
//! A separate rendering pass replaces private checks with managed casts.
mod inline;
mod instance;
mod shared;
use super::*;
use crate::graph::MEM;

struct Cast {
    receiver: Id,
    class: Id,
    expected: Id,
    ty: i32,
    memory: Id,
    exact: bool,
    success: usize,
}

fn output(s: &Step) -> Option<Id> {
    s.written(reg(s.ins.operands.first()?)?)
}

// Both depth reads must name the same field. The class layout varies
// across Unity releases even within a single metadata version.
fn hierarchy(version: u32, first: &[Step], second: &[Step], mem: Id) -> Option<Id> {
    let [.., actual, required, compare, branch] = first else {
        return None;
    };
    hierarchy_reads(version, [actual, required, compare, branch], second, mem)
}

fn hierarchy_reads(
    version: u32,
    [actual, required, compare, branch]: [&Step; 4],
    second: &[Step],
    mem: Id,
) -> Option<Id> {
    let [table, add, entry, check, ..] = second else {
        return None;
    };
    let depth = actual.ins.memory.as_ref()?.offset;
    // Offsets from the arm64 Il2CppClass profiles. Accept either known
    // layout for versions 29 and 31 only when both actual loads agree.
    let known = matches!(
        (version, depth),
        (24, 296) | (27, 300) | (29 | 31, 300 | 304) | (39, 304)
    );
    if !known
        || actual.ins.word >> 22 != 0x3940_0000 >> 22
        || required.ins.word >> 22 != 0x3940_0000 >> 22
        || required.ins.memory.as_ref()?.offset != depth
        || compare.ins.word & 0xffe0_fc1f != 0x6b00_001f
        || op_id(compare, 0)? != output(actual)?
        || op_id(compare, 1)? != output(required)?
        || !matches!(branch.ins.mnemonic.as_str(),"b.lo"|"b.hs")
        || table.ins.word & 0xffff_fc00 != 0xf940_6400 // typeHierarchy, +200
        || add.ins.word & 0xffe0_fc00 != 0x8b00_0c00 // LSL #3
        || op_id(add, 1)? != output(table)?
        || op_id(add, 2)? != output(required)?
        || entry.ins.word & 0xffff_fc00 != 0xf85f_8000 // LDUR X, [base, #-8]
        || entry.read(reg(&entry.ins.memory.as_ref()?.base)?)? != output(add)?
        || op_id(check, 0)? != output(entry)?
        || [actual, required, table, entry].iter().any(|s| s.read(MEM) != Some(mem))
    {
        return None;
    }
    let base = |s: &Step| s.read(reg(&s.ins.memory.as_ref()?.base)?);
    let class = base(actual)?;
    (base(required)? == op_id(check, 1)? && base(table)? == class).then_some(class)
}

impl Analysis {
    // A positive hierarchy test proves the receiver type even when its
    // failure path returns normally. Only a proven throw permits replacing
    // the test itself by a managed cast in the projection pass.
    fn cast_fact(&self, g: &Graph, m: &Model<'_>, b: usize, require_throw: bool) -> Option<Cast> {
        let block = &g.blocks[b];
        let [fail, yes] = block.edges[..] else {
            return None;
        };
        let ops = &g.steps[block.ops.clone()];
        let [.., cmp, br] = ops else { return None };
        if br.ins.mnemonic != "b.ne" || cmp.ins.word & 0xffe0_fc1f != 0xeb00_001f {
            return None;
        }
        let success = *g.index.get(&yes)?;
        let bad = &g.blocks[*g.index.get(&fail)?];
        if fail == yes || success == 0 {
            return None;
        }
        let expected = op_id(cmp, 1)?;
        let throwing = g.steps.get(bad.ops.clone())?.last().and_then(|raise| {
            let Flow::Call(pc) = raise.ins.flow else {
                return None;
            };
            let h = m.helpers.get(&pc)?;
            (h.name == "il2cpp_codegen_raise_invalid_cast_exception"
                && h.args == 2
                && h.noreturn()
                && bad.edges.is_empty()
                && raise.read(1)? == expected)
                .then(|| raise.read(0).map(|v| self.root(v)))?
        });
        if require_throw && throwing.is_none() {
            return None;
        }
        let ty = self.class(expected)?;
        let info = m.info(ty as u32)?;
        let d = m.md.types.get(info.definition? as usize)?;
        if info.kind != 0x12
            || info.by_ref
            || d.generic_container != -1
            || d.declaring_type != -1 && (!require_throw || m.closed_type(ty).is_none())
            || d.flags & 0x20 != 0
            || d.bitfield & 1 != 0
        {
            return None;
        }

        let exact = self
            .loads
            .get(&op_id(cmp, 0)?)
            .is_some_and(|a| Some(a.root) == throwing && a.index.is_none() && a.offset == 0);
        let (prior, class) = if exact {
            (ops, op_id(cmp, 0)?)
        } else {
            let [head] = block.preds[..] else { return None };
            let pre = &g.blocks[head];
            if pre.edges != [fail, block.start]
                || ops.len() != 5
                || b == 0
                || g.steps.get(pre.ops.end.checked_sub(1)?)?.ins.mnemonic != "b.lo"
            {
                return None;
            }
            let prior = &g.steps[pre.ops.clone()];
            let class = hierarchy(m.md.version, prior, ops, ops[0].read(MEM)?)?;
            (prior, class)
        };
        let load = prior
            .iter()
            .rev()
            .take(12)
            .find(|s| output(s) == Some(class))?;
        let memory = load.read(MEM)?;
        let receiver = self.root(load.read(reg(&load.ins.memory.as_ref()?.base)?)?);
        if load.ins.word & 0xffff_fc00 != 0xf940_0000
            || match throwing {
                Some(object) => object != receiver,
                None => !reference(m, m.info(self.ty(receiver)? as u32)?),
            }
            || (!exact && ops[0].read(MEM)? != memory)
        {
            return None;
        }
        Some(Cast {
            receiver,
            class,
            expected,
            ty,
            memory,
            exact,
            success,
        })
    }
}

// Reject the fact if the entry can still reach the call without taking
// the unique success edge. The graph only contains reachable blocks.
fn bypass(g: &Graph, success: usize) -> Vec<bool> {
    let mut seen = vec![false; g.blocks.len()];
    let mut todo = vec![0];
    seen[0] = true;
    while let Some(b) = todo.pop() {
        for pc in &g.blocks[b].edges {
            if let Some(&next) = g.index.get(pc)
                && next != success
                && !seen[next]
            {
                seen[next] = true;
                todo.push(next);
            }
        }
    }
    seen
}

// A checked cast can be skipped when its receiver is null. Its success
// block then has exactly two incoming edges. The additional edge proves
// only nullability, so require a separate non-null proof at the call.
fn null_bypass(g: &Graph, checked: usize, join: usize, rx: Id, root: impl Fn(Id) -> Id) -> bool {
    let b = &g.blocks[join];
    let [left, right] = b.preds[..] else {
        return false;
    };
    let p = if left == checked {
        right
    } else if right == checked {
        left
    } else {
        return false;
    };
    let pre = &g.blocks[p];
    let [taken, fall] = pre.edges[..] else {
        return false;
    };
    let Some(branch) = g.steps[pre.ops.clone()].last() else {
        return false;
    };
    let w = branch.ins.word;
    p != checked
        && p != join
        && taken != fall
        && matches!(
            (w >> 24, taken == b.start, fall == b.start),
            (0xb4, true, false) | (0xb5, false, true)
        )
        && w & 31 != 31
        && branch.read((w & 31) as u8).is_some_and(|x| root(x) == rx)
}

impl Analysis {
    // Only the immediate, single-entry success block can consume this
    // proof. Never narrow the original SSA reference on the failure edge.
    pub(super) fn checked_tail(
        &mut self,
        g: &Graph,
        m: &Model<'_>,
        s: &Step,
        b: usize,
    ) -> Option<usize> {
        let block = g.blocks.get(b)?;
        let [pred] = block.preds[..] else {
            return None;
        };
        if s.ins.flow != Flow::JumpIndirect || !block.edges.is_empty() {
            return None;
        }
        let cast = self.cast_fact(g, m, pred, true)?;
        let class =
            m.md.types
                .get(m.info(cast.ty as u32)?.definition? as usize)?;
        if cast.success != b
            || class.declaring_type >= 0
            || class.flags & 7 != 1
            || self.root(s.read(0)?) != cast.receiver
            || s.read(MEM)? != cast.memory
        {
            return None;
        }
        let target = *self.loads.get(&op_id(s, 0)?)?;
        if target.root != cast.class || target.index.is_some() {
            return None;
        }
        let offset = target.offset.checked_sub(layout(m.md.version)?.vtable)?;
        if offset < 0 || offset % 16 != 0 {
            return None;
        }
        let mid = abstract_slots::declaration(m, cast.ty, u32::try_from(offset / 16).ok()?)?;
        let f = m.md.methods.get(mid)?;
        let hidden = (m.param_mask(f) & 255).count_ones() as u8;
        if f.flags & 0x457 != 0x46 || !self.confirm_pair(s, target, hidden) {
            return None;
        }
        self.checked_receivers.insert(s.ins.pc, cast.ty);
        Some(mid)
    }

    pub(super) fn bind_checked_virtuals(&mut self, g: &Graph, m: &Model<'_>) {
        let Some(layout) = layout(m.md.version) else {
            return;
        };
        if !g
            .steps
            .iter()
            .any(|s| s.ins.flow == Flow::CallIndirect && !self.calls.contains_key(&s.ins.pc))
        {
            return;
        }
        let mut guards = HashMap::new();
        for i in 0..g.blocks.len() {
            if let Some(cast) = self.cast_fact(g, m, i, false)
                && (g.blocks[cast.success].preds == [i]
                    || null_bypass(g, i, cast.success, cast.receiver, |x| self.root(x)))
            {
                // A second cast of this receiver could describe a different
                // type. Avoid choosing a type by block or iteration order.
                guards
                    .entry(cast.receiver)
                    .and_modify(|v| *v = None)
                    .or_insert(Some((cast, std::cell::OnceCell::new())));
            }
        }
        if guards.is_empty() {
            return;
        }
        // Build at most 16 reachability bitmaps per method, lazily and
        // only for matching slot pairs. Further casts stay unbound.
        let mut budget = 16;
        for (b, block) in g.blocks.iter().enumerate() {
            for i in block.ops.clone() {
                let s = &g.steps[i];
                if s.ins.flow != Flow::CallIndirect
                    || s.ins.mnemonic != "blr"
                    || self.calls.contains_key(&s.ins.pc)
                {
                    continue;
                }
                let Some((cast, excluded)) = s
                    .read(0)
                    .and_then(|id| guards.get(&self.root(id)))
                    .and_then(Option::as_ref)
                else {
                    continue;
                };
                let Some(target) = op_id(s, 0) else { continue };
                let Some(&a) = self.loads.get(&target) else {
                    continue;
                };
                let Some(off) = a.offset.checked_sub(layout.vtable) else {
                    continue;
                };
                let Ok(slot) = u32::try_from(off / 16) else {
                    continue;
                };
                if a.index.is_some() || off < 0 || off % 16 != 0 {
                    continue;
                }
                let Some(mid) = abstract_slots::declaration(m, cast.ty, slot) else {
                    continue;
                };
                let method = &m.md.methods[mid];
                let mask = m.param_mask(method);
                let hidden = (mask & 255).count_ones() as u8;
                if method.flags & 0x57 != 0x46
                    || hidden >= 8
                    || (mask & 255) != (1u128 << hidden) - 1
                    || s.inputs
                        .iter()
                        .fold(0u128, |bits, &(r, _)| bits | crate::graph::bit(r))
                        & mask
                        != mask
                    || m.return_mask(mid) & 1 == 0
                        && s.written(0).is_some_and(|id| g.uses[id as usize] != 0)
                {
                    continue;
                }
                let Some(info) = s.read(hidden) else { continue };
                let prior = &g.steps[block.ops.start.max(i.saturating_sub(24))..i];
                let private = |id| abstract_slots::private_read(prior, s, id, || None);
                let same = a.root == cast.class || (cast.exact && a.root == cast.expected);
                let reload = self.loads.get(&a.root).is_some_and(|base| {
                    base.offset == 0
                        && base.index.is_none()
                        && base.root == cast.receiver
                        && private(a.root)
                });
                if !(reload || same && s.read(MEM) == Some(cast.memory))
                    || !private(target)
                    || !private(info)
                {
                    continue;
                }
                if excluded.get().is_none() {
                    if budget == 0 {
                        continue;
                    }
                    budget -= 1;
                }
                if !excluded.get_or_init(|| bypass(g, cast.success))[b]
                    && (g.blocks[cast.success].preds.len() == 1
                        || self.checked_receiver(g, b, cast.receiver))
                    && self.confirm_pair(s, a, hidden)
                {
                    self.calls.insert(s.ins.pc, mid);
                    self.checked_receivers.insert(s.ins.pc, cast.ty);
                }
            }
        }
    }
}

// A successful null test followed by a private class check can be
// expressed by a managed checked cast. The tested object was evaluated
// before the null split. An explicit object conversion prevents dynamic
// binding or a user-defined conversion from changing the test.
pub(crate) struct Checked {
    pub value: Id,
    pub ty: i32,
    pub destination: Destination,
}

pub(crate) enum Destination {
    Return,
    Discard,
    TailReceiver,
    Merge(Id),
    Guard,
    Hierarchy {
        positive: bool,
        selected: Option<Id>,
    },
    HierarchySkip,
    As(Id),
    Is(Id),
}

struct Projection {
    head: usize,
    step: usize,
    checked: Checked,
    skip: Vec<usize>,
    success: usize,
}

impl Analysis {
    // A complete nullable type test proves the result of its own join.
    // Downstream joins still need every incoming value to agree, and an
    // unchecked source value must never inherit the narrowed type.
    pub(super) fn bind_nullable_casts(
        &mut self,
        g: &Graph,
        m: &Model<'_>,
        facts: &Facts,
        method: usize,
    ) -> bool {
        if facts.class_slots.is_empty() || !g.steps.iter().any(|s| s.ins.flow == Flow::CallIndirect)
        {
            return false;
        }
        for b in 1..g.blocks.len() {
            if let Some(p) = self.inline_test(g, m, facts, b, method)
                && let Destination::As(id) = p.checked.destination
                && self.tags[id as usize] == Tag::Unknown
            {
                self.nullable_casts.insert(id, p.checked.ty);
            }
        }
        !self.nullable_casts.is_empty()
    }
    pub(crate) fn project_casts(
        &mut self,
        g: &Graph,
        m: &Model<'_>,
        facts: &Facts,
        stack: &stack::Plan,
        plan: &mut lookup::LookupPlan,
        method: usize,
    ) -> HashMap<usize, Checked> {
        let mut result = HashMap::new();
        if facts.class_slots.is_empty() {
            return result;
        }
        for b in 1..g.blocks.len() {
            let Some(Projection {
                head,
                step,
                checked,
                skip,
                success,
            }) = self
                .cast_fact(g, m, b, true)
                .and_then(|cast| self.private_cast(g, m, facts, stack, b, &cast))
                .or_else(|| self.instance_cast(g, m, facts, b))
                .or_else(|| self.inline_test(g, m, facts, b, method))
            else {
                continue;
            };
            let blocked =
                |j: usize| plan.skip.get(j) == Some(&true) || plan.redirect.contains_key(&j);
            if blocked(head) || blocked(success) || skip.iter().any(|&j| blocked(j)) {
                continue;
            }
            if plan.skip.is_empty() {
                plan.skip.resize(g.blocks.len(), false)
            }
            for idx in skip {
                plan.skip[idx] = true;
            }
            plan.redirect.insert(head, success);
            if !matches!(
                checked.destination,
                Destination::Discard | Destination::TailReceiver
            ) {
                plan.silent.insert(g.blocks[head].ops.end - 1);
            } else {
                plan.silent.extend(g.blocks[head].ops.clone());
            }
            // The null edge and both successful/failed tests supply
            // exactly one nullable reference. Preserve its managed type
            // at the join so CBZ compares to null, never boxed zero.
            if let Destination::As(id) = checked.destination {
                self.tags[id as usize] = Tag::Value(checked.ty);
            }
            if !matches!(checked.destination, Destination::TailReceiver) {
                result.insert(step, checked);
            }
        }
        result
    }

    fn private_cast(
        &self,
        g: &Graph,
        m: &Model<'_>,
        facts: &Facts,
        stack: &stack::Plan,
        b: usize,
        c: &Cast,
    ) -> Option<Projection> {
        let tail = &g.blocks[b];
        let start = if c.exact { b } else { *tail.preds.first()? };
        let head = &g.blocks[start];
        let fail = *g.index.get(&tail.edges[0])?;
        let bad = &g.blocks[fail];
        let join = &g.blocks[c.success];
        let [before] = head.preds[..] else {
            return None;
        };
        let pre = &g.blocks[before];
        let branch = g.steps.get(pre.ops.end.checked_sub(1)?)?;
        let value = op_id(branch, 0)?;
        if start == 0
            || fail == 0
            || c.success == start
            || !head.phis.is_empty()
            || !tail.phis.is_empty()
            || !bad.phis.is_empty()
            || !join.phis.is_empty()
            || branch.ins.word >> 24 != 0xb4
            || pre.edges.len() != 2
            || pre.edges[1] != head.start
            || pre.edges[0] == head.start
            || self.root(value) != c.receiver
            || facts.classes.get(&c.expected) != Some(&c.ty)
            || !facts.class_slots.contains_key(&c.expected)
            || (c.exact && m.typedef(m.info(c.ty as u32)?.definition?).flags & 0x100 == 0)
            || bad.preds.len() != if c.exact { 1 } else { 2 }
            || !bad.preds.iter().all(|&p| p == start || p == b)
            || !matches!(&g.steps[bad.ops.clone()], [_] | [_, _])
        {
            return None;
        }
        if bad.ops.len() == 2 {
            let mov = &g.steps[bad.ops.start];
            if mov.ins.word & 0xffe0_ffff != 0xaa00_03e0
                || mov.written(0) != g.steps[bad.ops.end - 1].read(0)
            {
                return None;
            }
        }
        // Require a fixed address for the class slot and no unrelated
        // operations. All register definitions in the check must be private.
        let ops = &g.steps[head.ops.clone()];
        let suffix = if c.exact { 2 } else { 4 };
        if ops.len() > suffix + 4 {
            return None;
        }
        inline::header(
            self,
            facts,
            &ops.get(..ops.len().checked_sub(suffix)?)?
                .iter()
                .collect::<Vec<_>>(),
            c.expected,
            c.class,
            c.receiver,
            c.memory,
        )?;
        let mut skipped = vec![start, fail];
        if !c.exact {
            skipped.push(b)
        }
        let mut uses = HashMap::new();
        for op in skipped
            .iter()
            .flat_map(|&k| &g.steps[g.blocks[k].ops.clone()])
        {
            for &(_, id) in &op.inputs {
                *uses.entry(id).or_insert(0) += 1;
            }
        }
        // A checked receiver is already cast at the tail call. Account
        // for the two private vtable reads that will disappear with it.
        // No other use of the class, or observable work before dispatch,
        // can be moved past a potentially throwing cast.
        let mut receiver = false;
        if join.preds == [b]
            && let [prior @ .., call] = &g.steps[join.ops.clone()]
            && call.ins.flow == Flow::JumpIndirect
            && self.checked_receivers.get(&call.ins.pc) == Some(&c.ty)
            && call.read(0).is_some_and(|id| self.root(id) == c.receiver)
            && let Some(&(target, info)) = self.dispatch_reads.get(&call.ins.pc)
            && let Some((first, second)) = prior.first().zip(prior.get(1))
            && [first, second]
                .into_iter()
                .zip([target, info])
                .all(|(s, id)| {
                    s.ins.word & 0xffc00000 == 0xf9400000
                        && output(s) == Some(id)
                        && s.read(((s.ins.word >> 5) & 31) as u8) == Some(c.class)
                })
            && g.uses[target as usize] == 1
            && g.uses[info as usize] == 0
            && prior[2..].iter().all(|s| {
                s.ins.word & 0xffe0_ffe0 == 0xaa00_03e0 || self.tail_restores.contains(&s.ins.pc)
            })
        {
            *uses.entry(c.class).or_insert(0) += 2;
            receiver = true;
        }
        for op in skipped
            .iter()
            .flat_map(|&k| &g.steps[g.blocks[k].ops.clone()])
        {
            if op
                .outputs
                .iter()
                .any(|&(_, id)| g.uses[id as usize] != uses.get(&id).copied().unwrap_or(0))
            {
                return None;
            }
        }
        // A shared return may also be reached directly on null. Both
        // paths return the tested object. Only frame restores may follow.
        if pre.edges[0] == join.start
            && join.preds.len() == 2
            && join.preds.contains(&before)
            && join.preds.contains(&b)
            && let [rest @ .., ret] = &g.steps[join.ops.clone()]
            && ret.ins.word == 0xd65f03c0
            && ret.read(0) == Some(value)
            && rest.iter().all(|s| {
                s.ins.op == Op::Load
                    && stack::layout(&s.ins).is_some_and(|(_, n)| {
                        (0..n).all(|i| matches!(stack.action(s.ins.pc, i), stack::Action::Drop))
                    })
            })
        {
            return Some(Projection {
                head: before,
                step: join.ops.end - 1,
                checked: Checked {
                    value,
                    ty: c.ty,
                    destination: Destination::Return,
                },
                skip: skipped,
                success: c.success,
            });
        }
        // Null and checked non-null reach the very same continuation.
        // Keep the value in its original SSA register, even if it is
        // reused (e.g. as the next compare-exchange argument).
        if pre.edges[0] == join.start
            && join.preds.len() == 2
            && join.preds.contains(&before)
            && join.preds.contains(&b)
            && before != c.success
            && c.success != 0
            && !skipped.contains(&before)
            && reference(m, m.info(self.ty(value)? as u32)?)
        {
            return Some(Projection {
                head: before,
                step: pre.ops.end - 1,
                checked: Checked {
                    value,
                    ty: c.ty,
                    destination: Destination::Guard,
                },
                skip: skipped,
                success: c.success,
            });
        }
        if join.preds != [b] {
            return None;
        }
        skipped.retain(|&i| i != start);
        Some(Projection {
            head: start,
            step: head.ops.end - 1,
            checked: Checked {
                value,
                ty: c.ty,
                destination: if receiver {
                    Destination::TailReceiver
                } else {
                    Destination::Discard
                },
            },
            skip: skipped,
            success: c.success,
        })
    }
}

#[test]
fn nullable_cast_must_only_merge_the_full_null_receiver() {
    for (test, valid) in [
        (0xb4000040, true),
        (0xb4000041, false),
        (0x34000040, false),
        (0xb5000040, false),
    ] {
        let code = [test, 0xd503201fu32, 0xd65f03c0]
            .into_iter()
            .flat_map(u32::to_le_bytes)
            .collect::<Vec<_>>();
        let g = Graph::build(0x1000, &code, |_| 0, 1).unwrap();
        assert_eq!(null_bypass(&g, 1, 2, 0, |x| x), valid, "{test:x}");
    }
}
