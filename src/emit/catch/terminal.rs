//! A protected delegate call may have an unprotected receiver load or
//! metadata preamble. Keep those statements outside the try, and accept
//! only handlers whose exit returns directly through the normal frame.
use super::{
    Clause, assigned_on_entry, frame_slots,
    whole::{Exit, finish},
    wrap,
};
use crate::{
    arm64::{Flow, Op},
    emit::Writer,
    graph::{Graph, SP, Step, exception::ExceptionGraph},
    infer::Analysis,
    structure::Code,
};

fn terminal_frame(g: &Graph) -> Option<Exit> {
    frame_prefix(g, g.steps.len())
}

fn frame_prefix(g: &Graph, len: usize) -> Option<Exit> {
    let ops = &g.steps[..len];
    let (n, mask, fp) = frame_slots(ops)?;
    let end = ops.len().checked_sub(n + 1)?;
    let join = ops.get(end)?.ins.pc;
    let start = ops.get(n)?.ins.pc;
    if start >= join {
        return None;
    }
    for (i, step) in ops.iter().enumerate() {
        if i > 0 && step.ins.pc != ops[i - 1].ins.pc + 4 {
            // Clang can place the detached handler between the call
            // and a normal default-return block. The normal edge must
            // skip the gap and that block, entering the full restore.
            if i + 1 != end
                || !matches!(ops[i-1].ins.flow, Flow::Jump(t) if t==join)
                || step.ins.pc.checked_add(4) != Some(join)
                || step.ins.pc <= ops[i - 1].ins.pc
            {
                return None;
            }
        }
        if !(n..end).contains(&i) {
            continue;
        }
        // No branch can enter a restore mid-way or replay the prologue.
        match step.ins.flow {
            Flow::Jump(t) | Flow::Conditional(t)
                if (start..=join).contains(&t)
                    || (len < g.steps.len() && g.steps[len..].iter().any(|s| s.ins.pc == t)) => {}
            Flow::Next | Flow::Call(_) | Flow::CallIndirect => {}
            _ => return None,
        }
        if step.written(SP).is_some()
            || step.read(SP).is_some()
            || step.outputs.iter().any(|&(r, _)| {
                ((19..=29).contains(&r) && mask & (1 << r) == 0)
                    || (40..=47).contains(&r) && Some(r) != fp
            })
        {
            return None;
        }
    }
    Some(Exit {
        mask,
        join,
        restore: ops[end..end + n].iter().map(|s| s.ins.word).collect(),
    })
}

// A delegate binding proves the invoke_impl, method and method_code
// loads. The guarded path must read only this receiver, never an extra
// argument or a field from a second object.
fn guarded_invoke(ops: &[Step], rx: u32, invoke: u64, cold: u64) -> bool {
    let [test, setup @ .., call] = ops else {
        return false;
    };
    let r = (test.ins.word & 31) as u8;
    if cold <= invoke
        || test.ins.word >> 24 != 0xb4
        || test.ins.flow != Flow::Conditional(cold)
        || test.read(r) != Some(rx)
        || call.ins.pc != invoke
        || call.ins.flow != Flow::CallIndirect
    {
        return false;
    }
    let mut loads = 0;
    for s in setup {
        let w = s.ins.word;
        if w & 0xffc0_0000 == 0xf940_0000 && s.read(((w >> 5) & 31) as u8) == Some(rx) {
            loads += 1;
        } else if w & 0x7fe0_ffe0 != 0x2a00_03e0 {
            return false;
        }
    }
    loads == 3
}

// A local try may start only at a delegate null check. The same guard
// must be the unique predecessor of both the invoke block and the
// nonreturning null helper. Never fold an edge carrying an SSA copy.
fn private_null_guard(g: &Graph, i: usize, call: u64, cold: u64) -> Option<(usize, usize, u32)> {
    let invoke = &g.blocks[i];
    let &[guard] = invoke.preds.as_slice() else {
        return None;
    };
    let head = &g.blocks[guard];
    let j = *g.index.get(&cold)?;
    let throw = &g.blocks[j];
    let test = g.steps.get(head.ops.start)?;
    let rx = test.read((test.ins.word & 31) as u8)?;
    if head.ops.len() != 1
        || head.ops.end != invoke.ops.start
        || head.edges != [cold, invoke.start]
        || !invoke.phis.is_empty()
        || throw.preds != [guard]
        || !throw.phis.is_empty()
        || !throw.edges.is_empty()
        || throw.ops.len() != 1
        || throw.ops.end != g.steps.len()
        || !guarded_invoke(&g.steps[head.ops.start..invoke.ops.end], rx, call, cold)
    {
        return None;
    }
    Some((guard, j, rx))
}

// Dispatch through this: read the class pointer and the two adjacent
// virtual entry words. Scratch registers cannot alias arguments. The
// normal continuation may replace the return with a boolean constant.
fn virtual_slot(ops: &[Step], invoke: u64) -> Option<(i64, u32)> {
    let [class, target, info, call, rest @ ..] = ops else {
        return None;
    };
    let reg = class.ins.word & 31;
    let ptr = target.ins.word & 31;
    let hidden = info.ins.word & 31;
    let slot = target.ins.word >> 10 & 4095;
    if !(8..=17).contains(&reg)
        || !(8..=17).contains(&ptr)
        || reg == ptr
        || !(1..=7).contains(&hidden)
        || class.ins.word != 0xf9400000 | reg
        || target.ins.word != 0xf9400000 | slot << 10 | reg << 5 | ptr
        || slot == 4095
        || info.ins.word != 0xf9400000 | (slot + 1) << 10 | reg << 5 | hidden
        || call.ins.word != 0xd63f0000 | ptr << 5
        || call.ins.pc != invoke
        || rest.len() > 1
        || rest
            .first()
            .is_some_and(|s| !matches!(s.ins.word, 0x52800020 | 0x52800000 | 0x2a1f03e0))
    {
        return None;
    }
    Some((i64::from(slot) * 8, hidden))
}

// Only claim the private fallthrough of a null guard. The class and
// adjacent method/MethodInfo pair must be loaded on that very edge.
fn paired_virtual(guard: &Step, ops: &[Step]) -> Option<(u32, i64, u32)> {
    let [class, pair, call, ..] = ops else {
        return None;
    };
    let scratch = class.ins.word & 31;
    let target = pair.ins.word & 31;
    let hidden = (pair.ins.word >> 10) & 31;
    let slot = (pair.ins.word >> 15) & 63;
    let rx = guard.read(0)?;
    if guard.ins.word & 0xff00001f != 0xb4000000
        || guard.ins.pc + 4 != class.ins.pc
        || !matches!(guard.ins.flow,Flow::Conditional(t) if t>call.ins.pc)
        || !(8..=17).contains(&scratch)
        || !(8..=17).contains(&target)
        || !(1..=7).contains(&hidden)
        || class.ins.word != 0xf9400000 | scratch
        || class.read(0) != Some(rx)
        || pair.ins.word != 0xa9400000 | slot << 15 | hidden << 10 | scratch << 5 | target
        || call.ins.word != 0xd63f0000 | target << 5
        || call.read(0) != Some(rx)
    {
        return None;
    }
    Some((rx, i64::from(slot) * 8, hidden))
}

// A pre-indexed STR may put a managed member's address directly
// in X0. Keep both the original base and the value sent to X1.
fn guarded_assignment(guard: &Step, ops: &[Step]) -> Option<(u32, u32)> {
    let [copy, store, value, mark, ..] = ops else {
        return None;
    };
    let rx = guard.read((guard.ins.word & 31) as u8)?;
    let src = (copy.ins.word >> 16) & 31;
    let data = store.ins.word & 31;
    if guard.ins.word >> 24 != 0xb4
        || guard.ins.pc + 4 != copy.ins.pc
        || !matches!(guard.ins.flow,Flow::Conditional(t) if t>mark.ins.pc)
        || copy.ins.word != 0xaa0003e0 | src << 16
        || store.ins.word & 0xffe00fe0 != 0xf8000c00
        || data == 0
        || value.ins.word != 0xaa0003e1 | data << 16
        || !matches!(mark.ins.flow, Flow::Call(_))
    {
        return None;
    }
    Some((rx, copy.read(src as u8)?))
}

impl Writer<'_> {
    // An indirect call can be protected with just its receiver guard
    // or vtable lookup. For larger regions, require a proven metadata
    // publication diamond with no managed operation before the try.
    pub(in crate::emit) fn published_catch(
        &self,
        bytes: &[u8],
        eh: &ExceptionGraph,
        codes: &[Code],
    ) -> Option<Clause> {
        let d = eh.shared_dispatch()?;
        let method = &self.model.md.methods[self.id];
        if self.model.info(method.return_type as u32)?.by_ref
            || method.name.starts_with('.')
            || method
                .parameters
                .iter()
                .any(|p| !assigned_on_entry(self.model.info(p.type_index as u32)))
        {
            return None;
        }
        let g = self.g;
        // A cold throw may follow RET in address order. Accept only
        // individually protected, nonreturning null helpers there.
        let len = g.steps.iter().rposition(|s| s.ins.flow == Flow::Return)? + 1;
        for step in &g.steps[len..] {
            let Flow::Call(t) = step.ins.flow else {
                return None;
            };
            if self.model.helpers.get(&t)?.name != "il2cpp_codegen_throw_null_reference_exception" {
                return None;
            }
        }
        let exit = frame_prefix(g, len)?;
        let n = exit.restore.len();
        let ops = g.steps.get(n..len - n - 1)?;
        if let [invoke] = eh.edges()
            && len == g.steps.len()
            && method.flags & 16 == 0
            && let Some((offset, hidden)) = virtual_slot(ops, invoke.call)
        {
            let ty = self.model.typedef(method.declaring_type).byval_type;
            let mid = Analysis::virtual_at_offset(self.model, ty, offset)?;
            let callee = self.model.md.methods.get(mid)?;
            if self.analysis.calls.get(&invoke.call) != Some(&mid)
                || callee.flags & 16 != 0
                || self.model.param_mask(callee) != (1u128 << hidden) - 1
                || method
                    .parameters
                    .iter()
                    .map(|p| p.type_index)
                    .ne(callee.parameters.iter().map(|p| p.type_index))
            {
                return None;
            }
            return finish(self.model, self.id, g, bytes, eh, &d, exit);
        }
        if let [invoke, cold] = eh.edges()
            && let Some(&rx) = self.analysis.delegate_receivers.get(&invoke.call)
        {
            let [throw] = &g.steps[len..] else {
                return None;
            };
            if throw.ins.pc != cold.call || !guarded_invoke(ops, rx, invoke.call, cold.call) {
                return None;
            }
            return finish(self.model, self.id, g, bytes, eh, &d, exit);
        }
        // For an isolated delegate call prefer terminal_catch, which
        // leaves receiver evaluation and argument setup outside the try.
        if let [invoke] = eh.edges()
            && self.analysis.delegate_receivers.contains_key(&invoke.call)
        {
            return None;
        }
        let [head, init, ..] = codes else { return None };
        if !head.metadata_guard || head.body.len() != 1 || !init.body.is_empty() {
            return None;
        }
        let mut calls = eh.edges().iter();
        for (i, b) in g.blocks.iter().enumerate() {
            let mut remaining = &g.steps[b.ops.clone()];
            if i >= 2
                && let [pred] = b.preds.as_slice()
                && let Some((rx, offset, hidden)) =
                    paired_virtual(&g.steps[g.blocks[*pred].ops.end - 1], remaining)
            {
                let call = remaining[2].ins.pc;
                let ty = self.analysis.ty(rx)?;
                let mid = Analysis::virtual_at_offset(self.model, ty, offset)?;
                let callee = self.model.md.methods.get(mid)?;
                if self.analysis.calls.get(&call) != Some(&mid)
                    || callee.flags & 16 != 0
                    || self.model.param_mask(callee) != (1u128 << hidden) - 1
                    || calls.next()?.call != call
                    || remaining[..2]
                        .iter()
                        .flat_map(|s| &s.outputs)
                        .any(|(_, id)| !self.consumed.contains(id))
                {
                    return None;
                }
                remaining = &remaining[3..];
            } else if i >= 2
                && let [pred] = b.preds.as_slice()
                && let Some(k) = remaining
                    .iter()
                    .position(|s| s.ins.flow == Flow::CallIndirect)
                && let Some(&rx) = self.analysis.delegate_receivers.get(&remaining[k].ins.pc)
            {
                // Only the non-null edge may evaluate the delegate slots.
                // A skipped call can return a normal default or throw on
                // a separate protected edge. Neither path is folded here.
                let pc = remaining[k].ins.pc;
                let start = g.blocks[*pred].ops.end - 1;
                let Flow::Conditional(skip) = g.steps[start].ins.flow else {
                    return None;
                };
                if start + 1 != b.ops.start
                    || !guarded_invoke(&g.steps[start..=b.ops.start + k], rx, pc, skip)
                    || calls.next()?.call != pc
                {
                    return None;
                }
                remaining = &remaining[k + 1..];
            } else if i >= 2
                && let [pred] = b.preds.as_slice()
                && let Some((checked, base)) =
                    guarded_assignment(&g.steps[g.blocks[*pred].ops.end - 1], remaining)
            {
                // The null arm and the helper keep their individual
                // LSDA sites. Only a previously proven managed write
                // can account for the protected barrier call here.
                if self.analysis.root(checked) != self.analysis.root(base)
                    || !matches!(
                        self.analysis.access(self.model, &remaining[1], 0, 8),
                        Some(crate::infer::Access::Member(..))
                    )
                    || !self.paired_barrier(b, b.ops.start + 3, &mut Code::default())
                    || calls.next()?.call != remaining[3].ins.pc
                {
                    return None;
                }
                remaining = &remaining[4..];
            }
            for step in remaining {
                let ins = &step.ins;
                if ins.pc >= exit.join {
                    if ins.pc > g.steps[len - 1].ins.pc && calls.next()?.call != ins.pc {
                        return None;
                    }
                    continue;
                }
                match ins.flow {
                    Flow::Jump(t) | Flow::Conditional(t) if t > ins.pc => {}
                    Flow::Call(_) if i == 1 => {} // already proven publication
                    Flow::Call(t) if i >= 2 && calls.next()?.call == ins.pc => {
                        if self.model.unique(t).is_none()
                            && !self.analysis.calls.contains_key(&ins.pc)
                            && !matches!(
                                self.model.helpers.get(&t)?.name,
                                "il2cpp_runtime_class_init"
                                    | "il2cpp_codegen_array_new_specific_u32"
                                    | "il2cpp_array_new_specific"
                            )
                        {
                            return None;
                        }
                    }
                    Flow::Next if i < 2 => {}
                    Flow::Next
                        if matches!(ins.op, Op::Address | Op::Copy | Op::Logical | Op::Nop) => {}
                    // Scalar selection, quiet comparison with zero and
                    // zeroing a D register carry no managed call or memory
                    // effect. Keep each operation at its original site.
                    Flow::Next
                        if ins.word & !31 == 0x2f00e400
                            || ins.word & !0x004003e0 == 0x1e202008
                            || ins.word & 0xffa00c00 == 0x1e200c00 => {}
                    Flow::Next if ins.op == Op::Load && self.private_read(i, step, &codes[i]) => {}
                    _ => return None,
                }
            }
        }
        if calls.next().is_some() {
            return None;
        }
        finish(self.model, self.id, g, bytes, eh, &d, exit)
    }

    // Ordinary managed fields are safe only on this or on a pointer
    // proved non-null by the sole incoming CBZ. No indexed accesses,
    // mutable stores, or unproved pointer arithmetic are accepted.
    fn private_read(&self, i: usize, s: &crate::graph::Step, c: &Code) -> bool {
        let [(r, out)] = s.outputs.as_slice() else {
            return false;
        };
        if self.facts.slots.contains_key(out) || self.facts.derefs.contains_key(out) {
            return true;
        }
        let (Some(m), Some((size, 1))) = (&s.ins.memory, crate::stack::layout(&s.ins)) else {
            return false;
        };
        if m.writeback || m.post_index || m.index.is_some() {
            return false;
        }
        let Some(base) = crate::graph::reg(&m.base).and_then(|r| s.read(r)) else {
            return false;
        };
        let g = self.g;
        let b = &g.blocks[i];
        if c.class_guard
            && size == 4
            && Some(m.offset) == self.model.class_init_offset
            && g.steps[b.ops.end - 1].read(*r) == Some(*out)
        {
            return true;
        }
        let access = self.analysis.access(self.model, s, 0, size);
        if size == 8 {
            // Resolve only a class's own static area or an exact field
            // in that area. A type initializer could be observable before
            // the first protected call, so reject any such class.
            let owner = self
                .model
                .typedef(self.model.md.methods[self.id].declaring_type);
            let ty = owner.byval_type;
            if self.facts.classes.get(&base) == Some(&ty)
                && crate::infer::statics_offset(self.model.md.version) == Some(m.offset)
                || matches!(access,Some(crate::infer::Access::Static(t,_))if t==ty)
            {
                let start = owner.method_start as usize;
                return owner.generic_container == -1
                    && self
                        .model
                        .md
                        .methods
                        .get(start..start.saturating_add(owner.method_count as usize))
                        .is_some_and(|members| !members.iter().any(|m| m.name == ".cctor"));
            }
        }
        if !matches!(access, Some(crate::infer::Access::Member(_, _))) {
            return false;
        }
        if self.analysis.root(base) == 0 && self.model.md.methods[self.id].flags & 16 == 0 {
            return true;
        }
        let [p] = b.preds.as_slice() else {
            return false;
        };
        let pred = &g.blocks[*p];
        let t = &g.steps[pred.ops.end - 1];
        t.ins.word >> 24 == 0xb4
            && t.ins.pc + 4 == b.start
            && t.read((t.ins.word & 31) as u8) == Some(base)
            && matches!(t.ins.flow,Flow::Conditional(other) if other!=b.start)
    }

    pub(in crate::emit) fn terminal_catch(
        &mut self,
        bytes: &[u8],
        eh: &ExceptionGraph,
        codes: &mut [Code],
    ) -> Option<()> {
        let (edge, cold) = match eh.edges() {
            [edge] => (edge, None),
            [edge, cold]
                if self.lookup.redirect.is_empty()
                    && self.lookup.fallthrough.is_empty()
                    && self.fixed_arrays.is_empty() =>
            {
                (edge, Some(cold.call))
            }
            _ => return None,
        };
        let rx = *self.analysis.delegate_receivers.get(&edge.call)?;
        let method = &self.model.md.methods[self.id];
        let ret = self.model.info(method.return_type as u32)?;
        let action = &self.model.md.methods[*self.analysis.calls.get(&edge.call)?];
        if ret.by_ref
            || method.name.starts_with('.')
            || action.name != "Invoke"
            || method
                .parameters
                .iter()
                .any(|p| !assigned_on_entry(self.model.info(p.type_index as u32)))
        {
            return None;
        }
        let g = self.g;
        let (i, call) = g.blocks.iter().enumerate().find_map(|(i, b)| {
            let op = g.steps[b.ops.clone()]
                .iter()
                .find(|s| s.ins.pc == edge.call && s.ins.flow == Flow::CallIndirect)?;
            Some((i, op))
        })?;
        let c = &codes[i];
        let [statement] = c.body.as_slice() else {
            return None;
        };
        // A returned value may be used on the normal edge only. The
        // protected assignment remains in place, the catch returns early.
        let invoke = if let Some((dst, expr)) = statement.split_once(" = ") {
            if dst != "_" && self.values[call.written(0)? as usize] != dst {
                return None;
            }
            expr
        } else {
            statement
        };
        let receiver = &self.values[rx as usize];
        if !plain_invocation(receiver, invoke)
            || c.class_guard
            || c.metadata_guard
            || c.switch.is_some()
        {
            return None;
        }
        let mut body = String::new();
        let mut fold = None;
        let exit = if let Some(pc) = cold {
            let (guard, j, checked) = private_null_guard(g, i, edge.call, pc)?;
            // Delegate binding names the original receiver. Guard and
            // slot loads may share a nonvolatile X-register copy.
            if self.analysis.root(checked) != rx {
                return None;
            }
            let Flow::Call(t) = g.steps.last()?.ins.flow else {
                return None;
            };
            let test = &codes[guard];
            let throw = &codes[j];
            let condition = test.condition.as_deref()?;
            let failure = throw.exit.as_deref()?;
            if self.model.helpers.get(&t)?.name != "il2cpp_codegen_throw_null_reference_exception"
                || !test.body.is_empty()
                || test.exit.is_some()
                || test.metadata_guard
                || test.class_guard
                || test.switch.is_some()
                || !throw.body.is_empty()
                || condition != format!("{receiver} is null")
                || failure != "throw new System.NullReferenceException();"
            {
                return None;
            }
            body.push_str(&format!("    if ({condition}) {failure}\n"));
            fold = Some((guard, j));
            frame_prefix(g, g.steps.len() - 1)?
        } else {
            terminal_frame(g)?
        };
        body.push_str(&format!("    {statement}"));
        let d = eh.shared_dispatch()?;
        let clause = finish(self.model, self.id, g, bytes, eh, &d, exit)?;
        // Move the check and its throw together into the protected body
        // only after validating the common handler. The machine graph is
        // untouched, including both original exception edges.
        if let Some((guard, j)) = fold {
            self.lookup.skip.resize(codes.len(), false);
            self.lookup.fallthrough.resize(codes.len(), false);
            self.lookup.skip[j] = true;
            self.lookup.fallthrough[guard] = true;
            codes[guard].condition = None;
        }
        codes[i].body = wrap(&body, &clause)
            .lines()
            .map(|line| line[4..].to_owned())
            .collect();
        Some(())
    }
}

// Do not move receiver evaluation, argument loads or conversions across
// an exception edge even if the expression printer later inlines them.
fn plain_invocation(receiver: &str, expression: &str) -> bool {
    fn simple(s: &str) -> bool {
        !s.is_empty() && s.bytes().all(|c| c.is_ascii_alphanumeric() || c == b'_')
    }
    let Some(args) = expression
        .strip_prefix(receiver)
        .and_then(|s| s.strip_prefix(".Invoke("))
        .and_then(|s| s.strip_suffix(");"))
    else {
        return false;
    };
    simple(receiver) && (args.is_empty() || args.split(", ").all(simple))
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn only_unchanged_frames_can_use_a_terminal_handler() {
        for (word, ok) in [
            (0xd503201f, true),
            (0x910043ff, false),
            (0x14000003, false),
            (0x17fffffe, false),
            (0xf94007e8, false),
            (0xaa0003f7, false),
            (0xaa0003f4, true),
        ] {
            let ops = [
                0xf81e0ffe,
                0xa9014ff4,
                word,
                0xd63f0120,
                0xa9414ff4,
                0xf84207fe,
                0xd65f03c0u32,
            ];
            let bytes = ops
                .into_iter()
                .flat_map(u32::to_le_bytes)
                .collect::<Vec<_>>();
            let g = Graph::build(0x1000, &bytes, |_| 0, 1).unwrap();
            assert_eq!(terminal_frame(&g).is_some(), ok, "{word:x}");
        }
    }
    #[test]
    fn catch_does_not_expand_to_argument_or_receiver_evaluation() {
        for (expr, expected) in [
            ("cb.Invoke();", true),
            ("cb.Invoke(this, __x0_1, 42);", true),
            ("cb.Invoke(o.field);", false),
            ("cb.Invoke(o());", false),
            ("cb.Invoke(a[1]);", false),
            ("cb.Invoke(); g();", false),
            ("cb2.Invoke();", false),
        ] {
            assert_eq!(plain_invocation("cb", expr), expected);
        }
        assert!(!plain_invocation("o.cb", "o.cb.Invoke();"));
    }
}
#[test]
fn exception_only_gap_must_be_skipped_by_a_branch_to_the_epilogue() {
    for (jump, ok) in [
        (0x14000003u32, true),
        (0x14000002, false),
        (0x14000004, false),
    ] {
        let words = [
            0xa9bf4ffe, 0xb4000080, 0xd63f0120, jump, 0xd503201f, 0x2a1f03e0, 0xa8c14ffe,
            0xd65f03c0,
        ];
        let data = words
            .into_iter()
            .flat_map(u32::to_le_bytes)
            .collect::<Vec<_>>();
        let g = Graph::build(0x1000, &data, |_| 0, 1).unwrap();
        assert_eq!(terminal_frame(&g).is_some(), ok, "{}", g.dump());
    }
}
#[test]
fn protected_delegate_includes_exact_receiver_and_cold_throw() {
    for (index, word, valid) in [
        (0, 0xb4000100, true),
        (0, 0x34000100, false),
        (0, 0xb5000100, false),
        (0, 0xb4000101, false),
        (0, 0xb40000e0, false),
        (1, 0xf9401421, false),
        (3, 0xf9002008, false),
        (4, 0x94001000, false),
        (5, 0x94001000, false),
    ] {
        let mut ops = [
            0xb4000100,
            0xf9401401,
            0xf9400c09,
            0xf9402008,
            0xaa0803e0,
            0xd63f0120,
            0xd503201f,
            0xd65f03c0,
            0x94001000,
            0xd65f03c0u32,
        ];
        ops[index] = word;
        let bytes = ops
            .into_iter()
            .flat_map(u32::to_le_bytes)
            .collect::<Vec<_>>();
        let g = Graph::build(0x1000, &bytes, |_| 0, 1).unwrap();
        assert_eq!(
            guarded_invoke(&g.steps[..6], 0, 0x1014, 0x1020),
            valid,
            "{index} {word:x}"
        );
    }
}
#[test]
fn virtual_dispatch_requires_matching_class_slot_and_hidden_method() {
    for (index, word, valid) in [
        (0, 0xf9400008, true),
        (0, 0xf9400028, false),
        (0, 0xf9400408, false),
        (1, 0xf9413d29, false),
        (2, 0xf9414502, false),
        (2, 0xf9414100, false),
        (3, 0xd63f0100, false),
        (4, 0x94001000, false),
    ] {
        let mut ops = [
            0xf9400008,
            0xf9413d09,
            0xf9414102,
            0xd63f0120,
            0x52800020,
            0xd65f03c0u32,
        ];
        ops[index] = word;
        let bytes = ops
            .into_iter()
            .flat_map(u32::to_le_bytes)
            .collect::<Vec<_>>();
        let g = Graph::build(0x1000, &bytes, |_| 0, 1).unwrap();
        assert_eq!(
            virtual_slot(&g.steps[..5], 0x100c),
            valid.then_some((0x278, 2))
        );
        assert_eq!(virtual_slot(&g.steps[..5], 0x1008), None);
    }
}

#[test]
fn saved_double_is_distinct_from_integer_and_requires_link_register() {
    for (n, w, ok) in [
        (0, 0xfc1d0fe8, true),
        (1, 0xa90157f8, false), // LR never saved
        (3, 0xfd402289, false), // D9 wasn't saved
        (7, 0xfc4307e9, false), // D9 instead of D8
        (7, 0xfc4207e8, false), // wrong frame size
        (4, 0x910043ff, false), // stack escapes
    ] {
        let mut ops = [
            0xfc1d0fe8u32,
            0xa90157fe,
            0xa9024ff4,
            0xfd402288,
            0x94000100,
            0xa9424ff4,
            0xa94157fe,
            0xfc4307e8,
            0xd65f03c0,
        ];
        ops[n] = w;
        if n == 1 {
            ops[6] = w | 0x400000;
        }
        let bytes = ops
            .into_iter()
            .flat_map(u32::to_le_bytes)
            .collect::<Vec<_>>();
        let g = Graph::build(0x1000, &bytes, |_| 0, 0).unwrap();
        assert_eq!(terminal_frame(&g).is_some(), ok, "{w:x}");
    }
}

#[test]
fn paired_virtual_call_keeps_the_guard_and_the_exact_hidden_slot() {
    for (index, word, ok) in [
        (0, 0xb40000a0, true),
        (0, 0xb40000a1, false), // tests another receiver
        (0, 0x340000a0, false), // low half only
        (0, 0xb50000a0, false), // non-null branch
        (1, 0xf9400408, false), // class read at wrong offset
        (2, 0xa956850a, false), // target differs
        (2, 0xa9568909, false), // hidden argument differs
        (2, 0xa9568529, false), // other base
        (3, 0xd63f0100, false), // clobbered target
    ] {
        let mut ops = [
            0xb40000a0u32,
            0xf9400008,
            0xa9568509,
            0xd63f0120,
            0xd65f03c0,
            0xd65f03c0,
        ];
        ops[index] = word;
        let bytes = ops
            .into_iter()
            .flat_map(u32::to_le_bytes)
            .collect::<Vec<_>>();
        let g = Graph::build(0x1000, &bytes, |_| 0, 0).unwrap();
        assert_eq!(
            paired_virtual(&g.steps[0], &g.steps[1..]) == Some((0, 360, 1)),
            ok,
            "{word:x}"
        );
    }
}

#[test]
fn guarded_assignment_must_keep_the_checked_base_and_written_value() {
    for (index, word, ok) in [
        (0, 0xb40000c0, true),
        (0, 0x340000c0, false),
        (0, 0xb50000c0, false),
        (0, 0xb4000020, false),
        (1, 0xaa1403e1, false),
        (2, 0xf8020c14, false),
        (2, 0xf8020413, false),
        (2, 0xf8020c33, false),
        (3, 0xaa1403e1, false),
        (4, 0xd63f0100, false),
    ] {
        let mut words = [
            0xb40000c0u32,
            0xaa1403e0,
            0xf8020c13,
            0xaa1303e1,
            0x94001000,
            0xd65f03c0,
            0xd65f03c0,
        ];
        words[index] = word;
        let bytes = words
            .into_iter()
            .flat_map(u32::to_le_bytes)
            .collect::<Vec<_>>();
        let g = Graph::build(0x1000, &bytes, |_| 3, 0).unwrap();
        assert_eq!(
            guarded_assignment(&g.steps[0], &g.steps[1..]).is_some(),
            ok,
            "{word:x}"
        );
    }
}

#[test]
fn delegate_guard_must_skip_the_call_on_the_null_edge() {
    for (branch, valid) in [
        (0xb40000c8, true),
        (0xb4000028, false),
        (0xb40000a8, false),
        (0xb4ffffe8, false),
        (0x340000c8, false),
        (0xb50000c8, false),
    ] {
        let words = [
            branch,
            0xf9402100,
            0xf9400d09,
            0xf9401502,
            0x2a1303e1,
            0xd63f0120,
            0xd65f03c0u32,
        ];
        let bytes = words
            .into_iter()
            .flat_map(u32::to_le_bytes)
            .collect::<Vec<_>>();
        let g = Graph::build(0x1000, &bytes, |_| 0, 0).unwrap();
        let Flow::Conditional(null) = g.steps[0].ins.flow else {
            unreachable!()
        };
        assert_eq!(
            guarded_invoke(&g.steps[..6], 8, 0x1014, null),
            valid,
            "{branch:x}"
        );
    }
}

#[test]
fn protected_null_path_requires_an_exclusive_guard_and_terminal_throw() {
    // A preceding branch may skip both the invocation and its null guard.
    for (index, w, ok) in [
        (0, 0x360000e0, true),  // tbz w0,#0,restore
        (0, 0x36000040, false), // enters the call without the guard
        (0, 0x36000100, false), // shares the throw with another branch
        (1, 0xb50000e1, false), // reversed guard
        (1, 0xb40000e2, false), // wrong object
        (1, 0x340000e1, false), // low 32 bits only
        (4, 0xf9000c28, false), // store while setting up the call
    ] {
        let mut ops = [
            0x360000e0u32,
            0xb40000e1,
            0xf9402020,
            0xf9401422,
            0xf9400c28,
            0xaa0303e1,
            0xd63f0100,
            0xd65f03c0,
            0x94000100,
        ];
        ops[index] = w;
        let bytes = ops
            .into_iter()
            .flat_map(u32::to_le_bytes)
            .collect::<Vec<_>>();
        let g = Graph::build_with_islands(0x1000, &bytes, |_| 0u128, 0, |t| t == 0x1420, |_| None)
            .unwrap();
        let i = *g.index.get(&0x1008).unwrap();
        assert_eq!(
            private_null_guard(&g, i, 0x1018, 0x1020).is_some(),
            ok,
            "{w:x}"
        );
        assert!(private_null_guard(&g, i, 0x1014, 0x1020).is_none());
        assert!(private_null_guard(&g, i, 0x1018, 0x101c).is_none());
    }
}
