//! Keep a reference snapshot at its original call or field read. Narrow
//! the local only if all consumers resolve to matching managed signatures.
use super::*;
use crate::native::TypeInfo;

fn accepts(m: &Model<'_>, mut source: TypeInfo, formal: TypeInfo) -> bool {
    if formal.by_ref {
        return false;
    }
    if formal.kind == 0x1c {
        return true;
    }
    for _ in 0..16 {
        if source.kind == formal.kind && source.data == formal.data {
            return true;
        }
        if source.kind != 0x12 {
            return false;
        }
        let Some(d) = source.definition.and_then(|id| m.md.types.get(id as usize)) else {
            return false;
        };
        let Some(parent) = m.info(d.parent_type as u32) else {
            return false;
        };
        if parent.by_ref {
            return false;
        }
        source = parent;
    }
    false
}

impl Writer<'_> {
    fn typed_consumer(&self, use_site: &Step, r: Reg, t: TypeInfo) -> Option<()> {
        let m = self.model;
        let id = match use_site.ins.flow {
            Flow::Call(pc) if !m.helpers.contains_key(&pc) => m.unique(pc)?,
            Flow::CallIndirect => *self.analysis.calls.get(&use_site.ins.pc)?,
            _ => return None,
        };
        let f = m.md.methods.get(id)?;
        let owner = m.typedef(f.declaring_type);
        if f.generic_container != -1
            || owner.generic_container != -1
            || f.flags & 7 != 6
            || self.analysis.specialized.contains_key(&use_site.ins.pc)
            || !crate::specialize::register_call(m, f)
        {
            return None;
        }
        let (_, receiver, ty) = m.abi_inputs(f).find(|&(p, _, _)| p == r)?;
        if receiver {
            if matches!(f.name.as_ref(), "get_Item" | "set_Item")
                && (use_site.ins.flow != Flow::CallIndirect || !property::object_indexer(m, id))
            {
                return None;
            }
            return (t.definition == Some(f.declaring_type)
                && (f.flags & 0x40 == 0 || use_site.ins.flow == Flow::CallIndirect))
                .then_some(());
        }
        let formal = m.info(ty as u32)?;
        if !accepts(m, t, formal) {
            return None;
        }
        if formal.kind != t.kind || formal.data != t.data {
            // An implicit upcast can redirect an overloaded invocation.
            // Retain the original binding unless the arity is unique.
            let methods = m.md.methods.get(
                owner.method_start as usize
                    ..owner.method_start.checked_add(owner.method_count)? as usize,
            )?;
            if methods.len() > 1024
                || methods
                    .iter()
                    .filter(|other| {
                        other.name == f.name && other.parameters.len() == f.parameters.len()
                    })
                    .count()
                    != 1
            {
                return None;
            }
        }
        Some(())
    }

    pub(super) fn reference_snapshot(&self, s: &Step, r: Reg, ty: i32) -> Option<String> {
        let m = self.model;
        let t = m.info(ty as u32)?;
        if t.by_ref || !matches!(t.kind, 0x12 | 14) || r >= crate::graph::SP {
            return None;
        }
        match s.ins.flow {
            Flow::Call(pc) => {
                let f = m.md.methods.get(m.unique(pc)?)?;
                if r != 0
                    || f.return_type != ty
                    || f.generic_container != -1
                    || m.typedef(f.declaring_type).generic_container != -1
                    || self.analysis.specialized.contains_key(&s.ins.pc)
                    || m.helpers.contains_key(&pc)
                    || !(f.flags & 16 != 0
                        || s.read(0).is_some_and(|v| {
                            self.analysis.root(v) == 0
                                && self.model.md.methods[self.id].flags & 16 == 0
                        })
                        || matches!(
                            self.stack.action(s.ins.pc, 0),
                            crate::stack::Action::Borrow(_)
                        ))
                {
                    return None;
                }
            }
            Flow::Next if s.ins.op == Op::Load => {
                let crate::infer::Access::Member(root, field) = self.analysis.access(m, s, 0, 8)?
                else {
                    return None;
                };
                if !matches!(s.ins.mnemonic.as_str(), "ldr" | "ldur")
                    || !s.ins.operands.first()?.starts_with('x')
                    || field.ty != ty
                    || self.analysis.root(root) != 0
                    || m.md.methods[self.id].flags & 16 != 0
                {
                    return None;
                }
            }
            _ => return None,
        }
        let mut pending = vec![(self.at, r, s.written(r)?)];
        let mut budget = 32;
        let mut calls = 0;
        while let Some((at, reg_src, id)) = pending.pop() {
            let mut left = *self.g.uses.get(id as usize)?;
            if left == 0 || left > 8 {
                return None;
            }
            for (i, use_site) in self.g.steps.iter().enumerate().skip(at + 1).take(48) {
                if use_site.read(reg_src) != Some(id) {
                    continue;
                }
                budget -= 1;
                if budget == 0 {
                    return None;
                }
                let ins = &use_site.ins;
                if ins.word & 0xffe0ffe0 == 0xaa0003e0 && ((ins.word >> 16) & 31) as Reg == reg_src
                {
                    let next = (ins.word & 31) as Reg;
                    pending.push((i, next, use_site.written(next)?));
                } else if matches!(ins.flow, Flow::Call(_) | Flow::CallIndirect) {
                    self.typed_consumer(use_site, reg_src, t)?;
                    calls += 1;
                } else if !(matches!(ins.mnemonic.as_str(), "cbz" | "cbnz")
                    && ins.operands.first()?.starts_with('x')
                    || ins.mnemonic == "ldr"
                        && use_site.outputs.len() == 1
                        && self.consumed.contains(&use_site.outputs[0].1))
                {
                    return None;
                }
                left -= 1;
                if left == 0 {
                    break;
                }
            }
            if left != 0 {
                return None;
            }
        }
        if calls == 0 {
            return None;
        }
        if t.kind == 14 {
            return Some("string".into());
        }
        exact::public_type(m.typedef(t.definition?))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn string_snapshot_requires_every_reader_to_accept_the_declared_type() {
        let mut elf = crate::native::tests::example();
        elf[0x480..0x48b].copy_from_slice(b"Example.dll");
        elf[0x688..0x690].copy_from_slice(&0xe0000u64.to_le_bytes());
        let input = crate::input::Inputs {
            elf,
            metadata: crate::metadata::tests::fixture(31, 4),
        };
        let mut m = Model::load(&input).unwrap();
        m.md.types[0].generic_container = -1;
        let f = &mut m.md.methods[0];
        f.flags = 0x16;
        f.return_type = 0;
        f.parameters[0].type_index = 0;
        f.generic_container = -1;
        m.addresses[0] = Some(0x4100);
        m.address_map
            .insert(0x4100, crate::model::AddressMethods::Single(0));
        let check = |copy: u32, extra: u32, call: u32| {
            let ops = [0x94000040, copy, extra, 0xaa1303e0, call, 0xd65f03c0];
            let code = ops
                .into_iter()
                .flat_map(u32::to_le_bytes)
                .collect::<Vec<_>>();
            let g = Graph::build(0x4000, &code, |_| 1, 1).unwrap();
            let facts = crate::usage::Facts::default();
            let a = crate::infer::Analysis::new(&g, &m, 0, &facts);
            let w = Writer::new(&m, &g, 0, facts, a);
            w.reference_snapshot(&g.steps[0], 0, 0)
        };
        let nop = 0xd503201f;
        let mov = 0xaa0003f3;
        let call = 0x9400003c;
        assert_eq!(check(mov, nop, call).as_deref(), Some("string"));
        assert_eq!(check(0x2a0003f3, nop, call), None); // W copy
        assert_eq!(check(mov, 0x91000669, call), None); // address arithmetic
        assert_eq!(check(mov, nop, 0x94000050), None); // unbound call
    }
}
