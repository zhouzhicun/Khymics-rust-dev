//! A protected delegate call may have an unprotected receiver load or
//! metadata preamble. Keep those statements outside the try, and accept
//! only handlers whose exit returns directly through the normal frame.
use super::{
    Clause, assigned_on_entry, frame,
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
    let (n, mask) = frame(ops)?;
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
                ((19..=29).contains(&r) && mask & (1 << r) == 0) || (40..=47).contains(&r)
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
    if test.ins.word >> 24 != 0xb4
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
        let [head, init, ..] = codes else { return None };
        if !head.metadata_guard || head.body.len() != 1 || !init.body.is_empty() {
            return None;
        }
        let mut calls = eh.edges().iter();
        for (i, b) in g.blocks.iter().enumerate() {
            for step in &g.steps[b.ops.clone()] {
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
        if !matches!(
            self.analysis.access(self.model, s, 0, size),
            Some(crate::infer::Access::Member(_, _))
        ) {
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
        &self,
        bytes: &[u8],
        eh: &ExceptionGraph,
        codes: &mut [Code],
    ) -> Option<()> {
        let [edge] = eh.edges() else { return None };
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
        let exit = terminal_frame(g)?;
        let (i, call) = g.blocks.iter().enumerate().find_map(|(i, b)| {
            let op = g.steps[b.ops.clone()]
                .iter()
                .find(|s| s.ins.pc == edge.call && s.ins.flow == Flow::CallIndirect)?;
            Some((i, op))
        })?;
        let c = &mut codes[i];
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
        let d = eh.shared_dispatch()?;
        let clause = finish(self.model, self.id, g, bytes, eh, &d, exit)?;
        c.body = wrap(&format!("    {statement}"), &clause)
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
