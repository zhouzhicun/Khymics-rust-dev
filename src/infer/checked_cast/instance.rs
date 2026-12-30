//! Recognize a nullable checked cast through il2cpp_codegen_isinst.
//! Both paths deliver one managed reference to the same SSA join.
use super::*;

fn is_copy(s: &Step) -> bool {
    // MOV Xd, Xm only. Exclude a move to XZR and any shifted form.
    s.ins.word & 0xffe0_ffe0 == 0xaa00_03e0 && s.ins.word & 31 != 31
}

impl Analysis {
    pub(super) fn instance_cast(
        &self,
        g: &Graph,
        m: &Model<'_>,
        facts: &Facts,
        b: usize,
    ) -> Option<Projection> {
        let check = &g.blocks[b];
        let [head] = check.preds[..] else { return None };
        let [taken, next] = check.edges[..] else {
            return None;
        };
        if !(4..=9).contains(&check.ops.len()) {
            return None;
        }
        let ops = &g.steps[check.ops.clone()];
        let (last, body) = ops.split_last()?;
        let (success, failure) = match last.ins.word >> 24 {
            0xb4 => (next, taken),
            0xb5 => (taken, next),
            _ => return None,
        };
        let body = if is_copy(body.last()?) {
            &body[..body.len() - 1]
        } else {
            body
        };
        let (test, setup) = body.split_last()?;
        let Flow::Call(to) = test.ins.flow else {
            return None;
        };
        let helper = m.helpers.get(&to)?;
        if helper.name != "il2cpp_codegen_isinst"
            || helper.args != 2
            || !helper.returns
            || self.root(op_id(last, 0)?) != test.written(0)?
        {
            return None;
        }
        let pre = &g.blocks[head];
        let step = pre.ops.end.checked_sub(1)?;
        let branch = &g.steps[step];
        let [null, nonnull] = pre.edges[..] else {
            return None;
        };
        let value = op_id(branch, 0)?;
        let input = m.info(self.ty(value)? as u32)?;
        let expected = self.root(test.read(1)?);
        let ty = *facts.classes.get(&expected)?;
        let target = m.info(ty as u32)?;
        if branch.ins.word >> 24 != 0xb4
            || nonnull != check.start
            || self.root(test.read(0)?) != self.root(value)
            || input.by_ref
            || !reference(m, input)
            || !facts.class_slots.contains_key(&expected)
            || self.class(expected)? != ty
            || target.by_ref
            || !reference(m, target)
            || !crate::layout::closed_element(m, target)
        {
            return None;
        }
        // Apart from copies, setup must be a fixed TypeInfo access. No
        // stores, extra reads or invocations may be skipped on success.
        let mut address = setup.iter().filter(|op| !is_copy(op));
        let first = address.next()?;
        let class_load = if let Some(slot) = address.next() {
            let (ptr, base, _) = crate::guard::class::pointer(slot)?;
            if !matches!(first.ins.mnemonic.as_str(), "adrp" | "adr")
                || output(first)? != base
                || !facts.fixed_slot_addresses.contains(&ptr)
            {
                return None;
            }
            let load = address.next()?;
            if crate::guard::class::pointer(load)? != (expected, ptr, 0) {
                return None;
            }
            load
        } else {
            first
        };
        let (id, base, offset) = crate::guard::class::pointer(class_load)?;
        if address.next().is_some()
            || id != expected
            || offset != 0
            || !facts.fixed_slot_addresses.contains(&base)
        {
            return None;
        }

        let success = *g.index.get(&success)?;
        let join = &g.blocks[success];
        let mut regs = join.phis.iter().filter(|p| p.reg != MEM);
        let phi = regs.next()?;
        let arg = |from| phi.args.iter().find(|x| x.0 == Some(from)).map(|x| x.1);
        let mut skip = vec![b];
        // A compiler may materialize a separate zero instead of forwarding
        // the null receiver. This is a reference null, not boxed Int32 zero.
        let null_pred = if null == join.start {
            if arg(head)? != value {
                return None;
            }
            head
        } else {
            let n = *g.index.get(&null)?;
            let block = &g.blocks[n];
            let [zero] = &g.steps[block.ops.clone()] else {
                return None;
            };
            if block.preds != [head]
                || block.edges != [join.start]
                || zero.ins.word & 0xffff_ffe0 != 0xaa1f_03e0
                || output(zero)? != arg(n)?
            {
                return None;
            }
            skip.push(n);
            n
        };
        if head == success
            || success == 0
            || regs.next().is_some()
            || join.preds.len() != 2
            || !join.preds.contains(&b)
            || !join.preds.contains(&null_pred)
            || phi.args.len() != 2
            || self.root(arg(b)?) != test.written(0)?
        {
            return None;
        }

        let mut fail = *g.index.get(&failure)?;
        let mut pred = b;
        let mut bad = &g.blocks[fail];
        if bad.ops.len() == 1
            && let Flow::Jump(to) = g.steps[bad.ops.start].ins.flow
        {
            if bad.preds != [b] || bad.edges != [to] {
                return None;
            }
            skip.push(fail);
            pred = fail;
            fail = *g.index.get(&to)?;
            bad = &g.blocks[fail];
        }
        let [a, z, raise] = &g.steps[bad.ops.clone()] else {
            return None;
        };
        let Flow::Call(to) = raise.ins.flow else {
            return None;
        };
        let h = m.helpers.get(&to)?;
        if bad.preds != [pred]
            || !bad.edges.is_empty()
            || !is_copy(a)
            || !is_copy(z)
            || h.name != "il2cpp_codegen_raise_invalid_cast_exception"
            || h.args != 2
            || !h.noreturn()
            || self.root(raise.read(0)?) != self.root(value)
            || self.root(raise.read(1)?) != expected
        {
            return None;
        }
        skip.push(fail);

        // Count every read, including phi arguments on the two incoming
        // edges. A live clobber or a reused class pointer blocks projection.
        let mut uses = HashMap::new();
        for &p in &skip {
            if p == 0 || p == head || p == success || !g.blocks[p].phis.is_empty() {
                return None;
            }
            for s in &g.steps[g.blocks[p].ops.clone()] {
                for &(_, id) in &s.inputs {
                    *uses.entry(id).or_insert(0) += 1;
                }
            }
        }
        for p in &join.phis {
            for &(_, id) in &p.args {
                *uses.entry(id).or_insert(0) += 1;
            }
        }
        for &p in &skip {
            for s in &g.steps[g.blocks[p].ops.clone()] {
                if s.outputs
                    .iter()
                    .any(|&(_, id)| g.uses[id as usize] != uses.get(&id).copied().unwrap_or(0))
                {
                    return None;
                }
            }
        }
        Some(Projection {
            head,
            step,
            success,
            skip,
            checked: Checked {
                value,
                ty,
                destination: Destination::Merge(phi.id),
            },
        })
    }
}
