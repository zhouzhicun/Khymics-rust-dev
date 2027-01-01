//! A delegate's native trampoline receives method_code in x0, not the
//! managed delegate. Require the companion MethodInfo from the same object.
mod buffer;
mod embedded;
mod trampoline;
use super::*;
use crate::{graph::MEM, metadata::MethodDef, specialize};
pub(crate) use buffer::Buffered;
use std::collections::HashSet;

pub(crate) fn invoke(
    m: &Model<'_>,
    ty: i32,
) -> Option<(usize, MethodDef<'static>, std::ops::Range<usize>)> {
    invoke_for(m, ty, None)
}

// Identifying the sole Invoke declaration is independent of how
// (or even whether) a later call passes its arguments in registers.
pub(crate) fn declaration(m: &Model<'_>, ty: i32) -> Option<(usize, std::ops::Range<usize>)> {
    let t = m.info(ty as u32)?;
    if !reference(m, t) {
        return None;
    }
    let class = t.definition?;
    let d = m.md.types.get(class as usize)?;
    let mut base = d;
    for name in ["MulticastDelegate", "Delegate"] {
        let parent = m.info(base.parent_type as u32)?;
        base = m.md.types.get(parent.definition? as usize)?;
        if parent.by_ref || base.namespace != "System" || base.name != name {
            return None;
        }
    }
    let end = d.method_start.checked_add(d.method_count)?;
    let mut found =
        m.md.methods
            .get(d.method_start as usize..end as usize)?
            .iter()
            .enumerate()
            .filter(|(_, f)| f.name == "Invoke");
    let (offset, method) = found.next()?;
    if found.next().is_some()
        || method.declaring_type != class
        || method.flags & 0x50 != 0x40
        || method.generic_container != -1
    {
        return None;
    }
    let mid = d.method_start as usize + offset;
    Some((
        mid,
        base.field_start as usize..base.field_start.checked_add(base.field_count)? as usize,
    ))
}

fn invoke_for(
    m: &Model<'_>,
    ty: i32,
    shared_object: Option<i32>,
) -> Option<(usize, MethodDef<'static>, std::ops::Range<usize>)> {
    let t = m.info(ty as u32)?;
    let (mid, fields) = declaration(m, ty)?;
    let d = m.md.types.get(t.definition? as usize)?;
    let method = m.md.methods.get(mid)?;
    let sig = if t.kind == 0x15 {
        specialize::class_signature(m, ty, mid).or_else(|| {
            // For a delegate on a proven shared receiver, an owner's
            // direct variables occupy one reference register each. Use
            // Object only for this ABI check. The receiver retains its
            // declared type and no erased return type can escape.
            let object = shared_object?;
            if m.info(method.return_type as u32)?.kind != 1
                || method
                    .parameters
                    .iter()
                    .any(|p| m.info(p.type_index as u32).is_none_or(|t| t.by_ref))
            {
                return None;
            }
            let mut args = crate::layout::arguments(m, t, d)?;
            for arg in &mut args {
                let v = m.info(*arg as u32)?;
                if !v.by_ref && v.kind == 0x13 {
                    *arg = object;
                }
            }
            specialize::class_call(m, ty, mid, &args)
        })?
    } else if t.kind == 0x12
        && d.generic_container == -1
        && super::indirect::register_call(m, method)
    {
        method.owned_signature()
    } else {
        return None;
    };
    Some((mid, sig, fields))
}

fn arguments(s: &Step, mask: u128) -> Option<[Id; 3]> {
    let n = (mask & 255).count_ones() as u8;
    if n == 0
        || n >= 8
        || !matches!(s.ins.mnemonic.as_str(), "blr" | "br")
        || (1u128 << n) - 1 != mask & 255
    {
        return None;
    }
    let required = mask | (1u128 << n);
    let supplied = s.inputs.iter().fold(0u128, |v, &(r, _)| v | (1u128 << r));
    if required & !supplied != 0 {
        return None;
    }
    Some([op_id(s, 0)?, s.read(0)?, s.read(n)?])
}

// A local SP-relative spill cannot alias a managed delegate. Require an
// unbroken memory SSA chain and a disjointness proof for other writes.
fn defining_read(
    prior: &[Step],
    id: Id,
    mut mem: Id,
    disjoint: impl Fn(&Step) -> bool,
) -> Option<&Step> {
    for step in prior.iter().rev() {
        if step.outputs.iter().any(|&(_, out)| out == id) {
            return (step.read(MEM) == Some(mem)).then_some(step);
        }
        if let Some(out) = step.written(MEM) {
            let addr = step.ins.memory.as_ref()?;
            if out != mem
                || !(addr.base == "sp"
                    && matches!(step.ins.mnemonic.as_str(), "str" | "stp" | "stur")
                    || disjoint(step))
                || addr.index.is_some()
                || addr.offset < 0
                || addr.writeback
                || addr.post_index
            {
                return None;
            }
            mem = step.read(MEM)?;
        }
    }
    None
}

fn companions<'a>(rx: Id, ids: [Id; 3], read: impl Fn(Id) -> Option<(Id, &'a str)>) -> bool {
    read(ids[1]) == Some((rx, "method_code")) && read(ids[2]) == Some((rx, "method"))
}

// A second load of a delegate field after a known parameterless
// invocation still reads a fresh reference. Match exact SP-relative
// words and require both memory edges; no value is substituted.
fn subsequent_load(prior: &[Step], call: &Step, next: &Step, source: Id) -> Option<Id> {
    let load = prior
        .iter()
        .rev()
        .find(|s| s.outputs.iter().any(|&(_, id)| id == source))?;
    if call.ins.flow != Flow::CallIndirect
        || load.ins.word & 0xffc0_03e0 != 0xf940_03e0
        || next.ins.word & !31 != load.ins.word & !31
        || load.read(SP)? != next.read(SP)?
        || load.read(MEM)? != call.read(MEM)?
        || call.written(MEM)? != next.read(MEM)?
    {
        return None;
    }
    next.written(reg(next.ins.operands.first()?)?)
}
impl Analysis {
    // A scheduler may hold method_code or MethodInfo in a scratch
    // register during argument setup. Require one exact 64-bit
    // move inside the same proof window. Never erase a shared source.
    pub(super) fn pointer_source(&self, prior: &[Step], id: Id) -> Option<Id> {
        let root = self.root(id);
        if root == id {
            return Some(id);
        }
        prior
            .iter()
            .rev()
            .find(|s| {
                s.ins.word & 0xffe0ffe0 == 0xaa0003e0
                    && s.written((s.ins.word & 31) as u8) == Some(id)
                    && s.read(((s.ins.word >> 16) & 31) as u8) == Some(root)
            })
            .map(|_| root)
    }

    // Folding the loads into Invoke must not postpone a null fault past
    // a field write. Each path to the call must pass the non-null edge of
    // a check of that exact receiver. Stop at a redefinition or a phi.
    pub(crate) fn checked_receiver(&self, g: &Graph, block: usize, object: Id) -> bool {
        let mut seen = HashSet::new();
        let mut work = vec![block];
        let mut budget = 128;
        while let Some(i) = work.pop() {
            if !seen.insert(i) {
                continue;
            }
            let b = &g.blocks[i];
            if i == 0
                || b.preds.is_empty()
                || b.phis.iter().any(|phi| phi.id == object)
                || g.steps[b.ops.clone()]
                    .iter()
                    .any(|s| s.outputs.iter().any(|&(_, id)| id == object))
            {
                return false;
            }
            for &pred in &b.preds {
                if budget == 0 {
                    return false;
                }
                budget -= 1;
                let prev = &g.blocks[pred];
                let check = &g.steps[prev.ops.end - 1];
                if let [taken, fall] = prev.edges[..]
                    && taken != fall
                    && ((check.ins.mnemonic == "cbz" && fall == b.start)
                        || (check.ins.mnemonic == "cbnz" && taken == b.start))
                    && check
                        .ins
                        .operands
                        .first()
                        .is_some_and(|x| x.starts_with('x'))
                    && op_id(check, 0).is_some_and(|id| self.root(id) == object)
                {
                    continue;
                }
                work.push(pred);
            }
        }
        true
    }

    // A scheduler may sink a field update between loading the delegate
    // pointers and BLR. Only cross an ordinary, typed object field store.
    // Two managed object bases are either equal or disjoint, so even
    // aliases cannot change the eight bytes being consumed at this read.
    pub(super) fn separate_store(&self, m: &Model<'_>, load: Origin, store: &Step) -> Option<()> {
        if load.index.is_some()
            || load.offset < 16
            || store.ins.op != Op::Store
            || !matches!(
                store.ins.mnemonic.as_str(),
                "str" | "strb" | "strh" | "stur" | "sturb" | "sturh"
            )
        {
            return None;
        }
        let (bytes, 1) = stack::layout(&store.ins)? else {
            return None;
        };
        let Access::Member(obj, field) = self.access(m, store, 0, bytes)? else {
            return None;
        };
        let ty = m.info(self.ty(obj)? as u32)?;
        (reference(m, ty)
            && field.offset >= 16
            && (field.offset.checked_add(bytes)? <= load.offset
                || load.offset.checked_add(8)? <= field.offset))
            .then_some(())
    }

    fn delegate_read(
        &self,
        m: &Model<'_>,
        prior: &[Step],
        id: Id,
        mem: Id,
        site: Option<(&Graph, usize)>,
    ) -> Option<(Id, usize)> {
        let load = self.loads.get(&id)?;
        let step = defining_read(prior, id, mem, |store| {
            self.separate_store(m, *load, store).is_some()
                && site.is_some_and(|(g, b)| self.checked_receiver(g, b, load.root))
        })?;
        let (8, count) = stack::layout(&step.ins)? else {
            return None;
        };
        if !matches!(step.ins.mnemonic.as_str(), "ldr" | "ldur" | "ldp" | "ldnp")
            || step.ins.memory.as_ref()?.writeback
        {
            return None;
        }
        let lane = (0..count).find(|&n| {
            step.ins
                .operands
                .get(n)
                .and_then(|s| reg(s))
                .and_then(|r| step.written(r))
                == Some(id)
        })?;
        let Access::Member(object, field) = self.access(m, step, lane, 8)? else {
            return None;
        };
        Some((object, field.number))
    }
    pub(super) fn delegate_at(
        &self,
        m: &Model<'_>,
        prior: &[Step],
        s: &Step,
    ) -> Option<(usize, MethodDef<'static>, Id, [Id; 3])> {
        self.delegate_form(m, prior, s, false, None)
    }

    fn delegate_form(
        &self,
        m: &Model<'_>,
        prior: &[Step],
        s: &Step,
        buffered: bool,
        site: Option<(&Graph, usize)>,
    ) -> Option<(usize, MethodDef<'static>, Id, [Id; 3])> {
        let mem = s.read(MEM)?;
        let read = |id| self.delegate_read(m, prior, self.pointer_source(prior, id)?, mem, site);
        let (rx, target) = read(op_id(s, 0)?)?;
        if m.md.fields.get(target)?.name != "invoke_impl" {
            return None;
        }
        let ty = self.ty(rx)?;
        let shared_object = (|| {
            if self.shared_fields.is_empty() {
                return None;
            }
            let load = self.loads.get(&self.root(rx))?;
            if load.root != 0
                || load.index.is_some()
                || !self
                    .shared_fields
                    .iter()
                    .any(|f| f.ty == ty && f.offset == load.offset && f.width == 8)
            {
                return None;
            }
            let owner = m.info(self.ty(0)? as u32)?.definition?;
            let parent = m.md.types.get(owner as usize)?.parent_type;
            let info = m.info(parent as u32)?;
            (info.kind == 0x1c && !info.by_ref).then_some(parent)
        })();
        let (mid, sig, fields) = invoke_for(m, ty, shared_object)?;
        let mut mask = m.param_mask(&sig);
        if buffered {
            // A shared delegate trampoline can insert a result pointer
            // immediately before the hidden method descriptor.
            let n = sig.parameters.len() + 1;
            if n >= 7 || mask != (1u128 << n) - 1 || !generic::private_target(s, n as u8 + 1) {
                return None;
            }
            mask |= 1u128 << n;
        }
        let ids = arguments(s, mask)?;
        if !fields.contains(&target)
            || !companions(rx, ids, |id| {
                let (obj, f) = read(id)?;
                fields
                    .contains(&f)
                    .then_some((obj, m.md.fields.get(f)?.name.as_ref()))
            })
        {
            return None;
        }
        Some((mid, sig, rx, ids))
    }
    pub(super) fn bind_delegates(&mut self, g: &Graph, m: &Model<'_>) -> Vec<(usize, usize)> {
        let mut pending = Vec::new();
        let frames = std::cell::OnceCell::new();
        for (index, block) in g.blocks.iter().enumerate() {
            for i in block.ops.clone() {
                let s = &g.steps[i];
                let pc = s.ins.pc;
                if s.ins.flow != Flow::CallIndirect || self.calls.contains_key(&pc) {
                    continue;
                }
                let start = block.ops.start.max(i.saturating_sub(32));
                if let Some(origin) = op_id(s, 0).and_then(|id| self.loads.get(&self.root(id)))
                    && self.ty(origin.root).is_none()
                    && origin.offset >= 16
                {
                    pending.push((index, i));
                    continue;
                }
                let prior = &g.steps[start..i];
                let site = self
                    .delegate_form(m, prior, s, false, Some((g, index)))
                    .or_else(|| {
                        let site = self.delegate_form(m, prior, s, true, None)?;
                        for (i, p) in site.1.parameters.iter().enumerate() {
                            if reference(m, m.info(p.type_index as u32)?) {
                                let t = self.ty(s.read(i as u8 + 1)?)?;
                                if !reference(m, m.info(t as u32)?) {
                                    return None;
                                }
                            }
                        }
                        let frame = *frames.get_or_init(|| stack::indirect_frames(g)).get(&pc)?;
                        let buffer = Buffered::prove(
                            g,
                            m,
                            prior,
                            s,
                            &g.steps[i + 1..block.ops.end],
                            frame,
                            (&m.md.methods[site.0], &site.1),
                        )?;
                        self.buffered_delegates.insert(pc, buffer);
                        Some(site)
                    });
                if let Some(site) = site {
                    // No managed arguments or indirect result buffer can
                    // designate this stack word. The receiver must already
                    // be a proven delegate from a typed ref-record reload.
                    if !self.returned_references.is_empty()
                        && let Some(&ty) = self.returned_references.get(&site.2)
                        && site.1.parameters.is_empty()
                        && !self.buffered_delegates.contains_key(&pc)
                        && m.info(site.1.return_type as u32)
                            .is_some_and(|t| !t.by_ref && matches!(t.kind, 1..=14 | 0x1c))
                        && i + 1 < block.ops.end
                        && let Some(output) = subsequent_load(
                            &g.steps[i.saturating_sub(32)..i],
                            s,
                            &g.steps[i + 1],
                            site.2,
                        )
                        && self.tags[output as usize] == Tag::Unknown
                    {
                        self.returned_references.insert(output, ty);
                        self.tags[output as usize] = Tag::Value(ty);
                    }
                    self.record_delegate(g, pc, site);
                }
            }
        }
        pending
    }
    fn record_delegate(
        &mut self,
        g: &Graph,
        pc: u64,
        (mid, sig, object, ids): (usize, MethodDef<'static>, Id, [Id; 3]),
    ) {
        self.calls.insert(pc, mid);
        self.specialized.insert(pc, (sig, String::new()));
        self.delegate_receivers.insert(pc, object);
        if ids.iter().all(|&id| g.uses[id as usize] == 1) {
            self.delegate_inputs.insert(pc, ids);
        }
    }
    // A direct or virtual result may have established the delegate type
    // after the first pass. Revisit just the unresolved, untyped loads.
    pub(super) fn retry_delegates(
        &mut self,
        g: &Graph,
        m: &Model<'_>,
        pending: Vec<(usize, usize)>,
    ) -> bool {
        let mut changed = false;
        for (index, i) in pending {
            let s = &g.steps[i];
            let start = g.blocks[index].ops.start.max(i.saturating_sub(32));
            if !self.calls.contains_key(&s.ins.pc)
                && let Some(site) =
                    self.delegate_form(m, &g.steps[start..i], s, false, Some((g, index)))
            {
                self.record_delegate(g, s.ins.pc, site);
                changed = true;
            }
        }
        changed
    }
    // In the runtime implementation of Invoke, folding these loads into
    // a managed call on the same receiver would make the method recursive.
    // A call from any other method, or via another instance, stays managed.
    pub(crate) fn entry_dispatch(&self, pc: u64, runtime: Option<usize>) -> Option<[Id; 3]> {
        let caller = runtime?;
        if self.calls.get(&pc) != Some(&caller) || self.delegate_receivers.get(&pc) != Some(&0) {
            return None;
        }
        self.delegate_inputs.get(&pc).copied()
    }

    pub(crate) fn delegate_mask(&self, pc: u64, runtime: Option<usize>, mask: u128) -> u128 {
        // arguments() has proved that the first free X register holds
        // MethodInfo. FP parameters occupy a separate register bank.
        if self.entry_dispatch(pc, runtime).is_some() {
            mask | (1u128 << (mask & 255).count_ones())
        } else {
            mask
        }
    }

    pub(crate) fn consumed_delegate(&self, g: &Graph, runtime: Option<usize>) -> HashSet<Id> {
        self.delegate_inputs
            .iter()
            .filter(|(pc, _)| {
                self.calls.contains_key(pc) && self.entry_dispatch(**pc, runtime).is_none()
            })
            .flat_map(|(_, ids)| *ids)
            .filter(|&id| g.uses[id as usize] <= 1)
            .flat_map(|id| [id, self.root(id)])
            .filter(|&id| g.uses[id as usize] <= 1)
            .collect()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::graph::{V0, bit};

    #[test]
    fn fresh_delegate_word_requires_both_memory_edges_and_the_same_frame() {
        let check = |middle: u32, reload: u32, change: usize| {
            let words = [0xf94007e8_u32, middle, 0xd63f0120, reload, 0xd65f03c0];
            let bytes = words
                .into_iter()
                .flat_map(u32::to_le_bytes)
                .collect::<Vec<_>>();
            let mut g = Graph::build(0x1000, &bytes, |_| 0, 0).unwrap();
            if change != 0 {
                for (r, id) in &mut g.steps[change].inputs {
                    if *r == MEM {
                        *id = 9000;
                    }
                }
            }
            let source = g.steps[0].written(8).unwrap();
            subsequent_load(&g.steps[..2], &g.steps[2], &g.steps[3], source)
        };
        const NOP: u32 = 0xd503201f;
        const SAME: u32 = 0xf94007ea; // ldr x10,[sp,#8]
        assert!(check(NOP, SAME, 0).is_some());
        assert!(check(NOP, SAME, 2).is_none());
        assert!(check(NOP, SAME, 3).is_none());
        assert!(check(0xd10083ff, SAME, 0).is_none());
        assert!(check(0xf90007ff, SAME, 0).is_none());
        assert!(check(NOP, 0xf9400bea, 0).is_none());
        assert!(check(NOP, 0xb9400bea, 0).is_none());
    }

    fn graph(intervening: u32) -> Graph {
        let words = [
            0xf9400e68, // ldr x8, [x19,#24]
            0xf9402260, // ldr x0, [x19,#64]
            0xf9401661, // ldr x1, [x19,#40]
            intervening,
            0xd63f0100, // blr x8
            0xd65f03c0,
        ];
        Graph::build(
            0x1000,
            &words
                .into_iter()
                .flat_map(u32::to_le_bytes)
                .collect::<Vec<_>>(),
            |_| 0,
            0,
        )
        .unwrap()
    }

    #[test]
    fn moving_a_delegate_read_requires_full_width_dominating_nonnull_edge() {
        let check = |prefix: u32, branch: u32| {
            let words = [prefix, branch, 0xd63f0100, 0xd65f03c0];
            let code = words
                .into_iter()
                .flat_map(u32::to_le_bytes)
                .collect::<Vec<_>>();
            let g = Graph::build(0x1000, &code, |_| 0, 0).unwrap();
            let mut a = Analysis::default();
            a.track(&g);
            a.checked_receiver(&g, g.index[&0x1008], 19)
        };
        let nop = 0xd503201f;
        assert!(check(nop, 0xb4000053)); // cbz x19,ret
        assert!(!check(nop, 0x34000053)); // w19
        assert!(!check(nop, 0xb5000053)); // null edge
        assert!(!check(nop, 0xb4000054)); // x20
        assert!(!check(0xb4000042, 0xb4000053)); // earlier edge bypasses check
    }

    #[test]
    fn hidden_metadata_register_follows_integer_bank_only() {
        let g = graph(0xd503201f);
        let call = &g.steps[4];
        let ids = arguments(call, bit(0) | bit(V0)).unwrap();
        assert_eq!(
            ids,
            [
                g.steps[0].written(8).unwrap(),
                g.steps[1].written(0).unwrap(),
                g.steps[2].written(1).unwrap()
            ]
        );
        assert_eq!(
            arguments(call, bit(0) | bit(1)).unwrap()[2],
            call.read(2).unwrap()
        );
        assert!(arguments(call, 0xff).is_none()); // hidden pointer spills
        assert!(arguments(call, 5).is_none());
        assert!(arguments(call, bit(0) | bit(V0 + 8)).is_none());
        assert!(companions(90, ids, |v| Some((
            90,
            if v == ids[1] { "method_code" } else { "method" }
        ))));
        assert!(!companions(90, ids, |v| if v == ids[1] {
            Some((90, "method_code"))
        } else {
            Some((91, "method"))
        }));
        assert!(!companions(90, ids, |_| Some((90, "method_code"))));
    }

    #[test]
    fn only_follow_non_aliasing_stack_spills() {
        for (word, accepted) in [
            (0xd503201f, true),  // nop
            (0xbd00d7e0, true),  // str s0,[sp,#212]
            (0xf9000fe0, true),  // str x0,[sp,#24]
            (0xf9000e60, false), // str x0,[x19,#24]
            (0xf8213062, false), // ldset x1,x2,[x3]
            (0x94000100, false), // bl unknown
            (0xf80087e0, false), // str x0,[sp],#8
        ] {
            let g = graph(word);
            let target = g.steps[0].written(8).unwrap();
            let mem = g.steps[4].read(MEM).unwrap();
            assert_eq!(
                defining_read(&g.steps[..4], target, mem, |_| false).is_some(),
                accepted,
                "{word:#x}"
            );
        }
    }

    #[test]
    fn delegate_pointer_copy_is_full_width_and_private() {
        for (moves, ok) in [
            (vec![0xaa0903e0], true),              // mov x0,x9
            (vec![0x2a0903e0], false),             // high half lost
            (vec![0xaa0903ea, 0xaa0a03e0], false), // second copy
        ] {
            let mut words = vec![0xf9402269u32]; // ldr x9,[x19,#64]
            words.extend(moves);
            words.extend([0xd63f0100, 0xd65f03c0]);
            let bytes = words
                .into_iter()
                .flat_map(u32::to_le_bytes)
                .collect::<Vec<_>>();
            let mut g = Graph::build(0x1000, &bytes, |_| 0, 0).unwrap();
            let n = g.steps.len() - 2;
            let s = &g.steps[n];
            let src = g.steps[0].written(9).unwrap();
            let id = s.read(0).unwrap();
            let mut a = Analysis::default();
            a.track(&g);
            assert_eq!(a.pointer_source(&g.steps[..n], id) == Some(src), ok);
            if ok {
                assert!(a.pointer_source(&[], id).is_none());
                a.delegate_inputs.insert(s.ins.pc, arguments(s, 1).unwrap());
                a.calls.insert(s.ins.pc, 1);
                assert!(a.consumed_delegate(&g, None).contains(&src));
                g.uses[src as usize] += 1;
                assert!(!a.consumed_delegate(&g, None).contains(&src));
            }
        }
    }

    #[test]
    fn runtime_entry_preserves_dispatch_inputs_only_for_the_same_instance() {
        let g = graph(0xd503201f);
        let call = &g.steps[4];
        let pc = call.ins.pc;
        let ids = arguments(call, 1).unwrap();
        let mut a = Analysis::default();
        a.delegate_inputs.insert(pc, ids);
        a.calls.insert(pc, 1);
        a.delegate_receivers.insert(pc, 0);
        assert_eq!(a.entry_dispatch(pc, Some(1)), Some(ids));
        assert!(a.consumed_delegate(&g, Some(1)).is_empty());
        let mask = bit(0) | bit(V0) | bit(V0 + 1);
        assert_eq!(a.delegate_mask(pc, Some(1), mask), mask | bit(1));
        assert_eq!(a.delegate_mask(pc, Some(2), mask), mask);
        assert_eq!(a.delegate_mask(pc, None, mask), mask);
        for caller in [None, Some(2)] {
            assert_eq!(a.entry_dispatch(pc, caller), None);
            let hidden = a.consumed_delegate(&g, caller);
            assert!(ids.iter().all(|id| hidden.contains(id)));
        }
        a.delegate_receivers.insert(pc, 19);
        assert_eq!(a.entry_dispatch(pc, Some(1)), None);
    }

    #[test]
    fn no_hiding_shared_loads_or_unbound_calls() {
        let g = graph(0xaa0803f4); // mov x20,x8
        let call = &g.steps[4];
        let ids = arguments(call, 1).unwrap();
        let mut a = Analysis::default();
        a.delegate_inputs.insert(call.ins.pc, ids);
        assert!(a.consumed_delegate(&g, None).is_empty());
        a.calls.insert(call.ins.pc, 1);
        let consumed = a.consumed_delegate(&g, None);
        assert!(!consumed.contains(&ids[0]));
        assert!(consumed.contains(&ids[1]) && consumed.contains(&ids[2]));
    }
}
