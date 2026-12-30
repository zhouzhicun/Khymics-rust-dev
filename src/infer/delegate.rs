//! A delegate's native trampoline receives method_code in x0, not the
//! managed delegate. Require the companion MethodInfo from the same object.
mod buffer;
use super::*;
use crate::{graph::MEM, metadata::MethodDef, specialize};
pub(crate) use buffer::Buffered;
use std::collections::HashSet;

pub(crate) fn invoke(m: &Model<'_>, ty: i32) -> Option<(usize, MethodDef, std::ops::Range<usize>)> {
    invoke_for(m, ty, None)
}

fn invoke_for(
    m: &Model<'_>,
    ty: i32,
    shared_object: Option<i32>,
) -> Option<(usize, MethodDef, std::ops::Range<usize>)> {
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
        method.clone()
    } else {
        return None;
    };
    Some((
        mid,
        sig,
        base.field_start as usize..base.field_start.checked_add(base.field_count)? as usize,
    ))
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
// unbroken memory SSA chain and reject all other intervening writes.
fn defining_read(prior: &[Step], id: Id, mut mem: Id) -> Option<&Step> {
    for step in prior.iter().rev() {
        if step.outputs.iter().any(|&(_, out)| out == id) {
            return (step.read(MEM) == Some(mem)).then_some(step);
        }
        if let Some(out) = step.written(MEM) {
            let addr = step.ins.memory.as_ref()?;
            if out != mem
                || !matches!(step.ins.mnemonic.as_str(), "str" | "stp" | "stur")
                || addr.base != "sp"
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

    fn delegate_read(&self, m: &Model<'_>, prior: &[Step], id: Id, mem: Id) -> Option<(Id, usize)> {
        if !self.loads.contains_key(&id) {
            return None;
        }
        let step = defining_read(prior, id, mem)?;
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
    ) -> Option<(usize, MethodDef, Id, [Id; 3])> {
        self.delegate_form(m, prior, s, false)
    }

    fn delegate_form(
        &self,
        m: &Model<'_>,
        prior: &[Step],
        s: &Step,
        buffered: bool,
    ) -> Option<(usize, MethodDef, Id, [Id; 3])> {
        let mem = s.read(MEM)?;
        let read = |id| self.delegate_read(m, prior, self.pointer_source(prior, id)?, mem);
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
                    .then_some((obj, m.md.fields.get(f)?.name.as_str()))
            })
        {
            return None;
        }
        Some((mid, sig, rx, ids))
    }
    pub(super) fn bind_delegates(&mut self, g: &Graph, m: &Model<'_>) {
        let frames = std::cell::OnceCell::new();
        for block in &g.blocks {
            for i in block.ops.clone() {
                let s = &g.steps[i];
                let pc = s.ins.pc;
                if s.ins.flow != Flow::CallIndirect || self.calls.contains_key(&pc) {
                    continue;
                }
                let prior = &g.steps[block.ops.start.max(i.saturating_sub(32))..i];
                let site = self.delegate_at(m, prior, s).or_else(|| {
                    let site = self.delegate_form(m, prior, s, true)?;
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
                if let Some((mid, sig, object, ids)) = site {
                    self.calls.insert(pc, mid);
                    self.specialized.insert(pc, (sig, String::new()));
                    self.delegate_receivers.insert(pc, object);
                    if ids.iter().all(|&id| g.uses[id as usize] == 1) {
                        self.delegate_inputs.insert(pc, ids);
                    }
                }
            }
        }
    }
    pub(crate) fn consumed_delegate(&self, g: &Graph) -> HashSet<Id> {
        self.delegate_inputs
            .iter()
            .filter(|(pc, _)| self.calls.contains_key(pc))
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
            (0x94000100, false), // bl unknown
            (0xf80087e0, false), // str x0,[sp],#8
        ] {
            let g = graph(word);
            let target = g.steps[0].written(8).unwrap();
            let mem = g.steps[4].read(MEM).unwrap();
            assert_eq!(
                defining_read(&g.steps[..4], target, mem).is_some(),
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
                assert!(a.consumed_delegate(&g).contains(&src));
                g.uses[src as usize] += 1;
                assert!(!a.consumed_delegate(&g).contains(&src));
            }
        }
    }

    #[test]
    fn no_hiding_shared_loads_or_unbound_calls() {
        let g = graph(0xaa0803f4); // mov x20,x8
        let call = &g.steps[4];
        let ids = arguments(call, 1).unwrap();
        let mut a = Analysis::default();
        a.delegate_inputs.insert(call.ins.pc, ids);
        assert!(a.consumed_delegate(&g).is_empty());
        a.calls.insert(call.ins.pc, 1);
        let consumed = a.consumed_delegate(&g);
        assert!(!consumed.contains(&ids[0]));
        assert!(consumed.contains(&ids[1]) && consumed.contains(&ids[2]));
    }
}
