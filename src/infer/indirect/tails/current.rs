//! Shared reference instantiations preserve the open caller's VAR identity.
//! Do not classify arbitrary open generic calls by their apparent registers.
use super::*;

fn method(m: &Model<'_>, owner: u32, slot: u32, token: u32) -> Option<usize> {
    let d = m.md.types.get(owner as usize)?;
    if d.generic_container < 0
        || d.flags & 0x20 != 0
        || d.bitfield & 1 != 0
        || slot >= d.vtable_count
        || slot >= 65535
    {
        return None;
    }
    let range = d.method_start as usize..d.method_start.checked_add(d.method_count)? as usize;
    let methods = m.md.methods.get(range.clone())?;
    let mut sites = methods
        .iter()
        .enumerate()
        .filter(|(_, f)| u32::from(f.slot) == slot);
    let (i, f) = sites.next()?;
    let mid = range.start + i;
    if sites.next().is_some()
        || f.flags & 0x50 != 0x40
        || f.declaring_type != owner
        || f.generic_container != -1
        || f.flags & 7 != 6 && f.flags & 7 != 4
        || methods.iter().enumerate().any(|(j, h)| {
            j != i
                && h.parameters.len() == f.parameters.len()
                && crate::model::ident(&h.name) == crate::model::ident(&f.name)
        })
    {
        return None;
    }
    if token == 1 && d.flags & 0x180 == 0x80 && f.flags & 0x420 == 0x400 {
        return Some(mid);
    }
    if token >> 29 == 3
        && token & 1 != 0
        && (token & 0x1fff_ffff) >> 1 == mid as u32
        && f.flags & 0x400 == 0
    {
        return Some(mid);
    }
    None
}

fn referent(m: &Model<'_>, owner: u32, t: TypeInfo) -> bool {
    if reference(m, t) {
        return true;
    }
    let d = m.typedef(owner);
    if t.kind != 0x13 || t.by_ref {
        return false;
    }
    let Some(c) = m.md.generic_containers.get(d.generic_container as usize) else {
        return false;
    };
    let Some(v) = m.md.generic_parameters.get(t.data as usize) else {
        return false;
    };
    v.owner as i32 == d.generic_container
        && u32::from(v.number) < c.parameter_count
        && u64::from(c.parameter_start) + u64::from(v.number) == t.data
}

fn private_slot(a: &Analysis, prior: &[Step], s: &Step) -> Option<(Id, Origin)> {
    let target = op_id(s, 0)?;
    let load = *a.loads.get(&target)?;
    let base = a.loads.get(&load.root)?;
    let memory = s.read(MEM)?;
    if base.root != 0
        || base.offset != 0
        || base.index.is_some()
        || load.index.is_some()
        || a.root(s.read(0)?) != 0
        || !prior.iter().any(|p| {
            p.ins.op == Op::Load
                && p.read(MEM) == Some(memory)
                && p.outputs.iter().any(|&(_, id)| id == load.root)
        })
    {
        return None;
    }
    Some((target, load))
}

impl Analysis {
    pub(super) fn current_tail(
        &mut self,
        g: &Graph,
        m: &Model<'_>,
        prior: &[Step],
        s: &Step,
        caller: usize,
    ) -> Option<usize> {
        if !matches!(m.md.version, 27 | 29 | 31 | 39) {
            return None;
        }
        let arity = *m.reference_owners.get(caller)?;
        let f = m.md.methods.get(caller)?;
        if !(1..=32).contains(&arity)
            || f.flags & 16 != 0
            || f.generic_container != -1
            || m.addresses.get(caller)? != &Some(g.blocks.first()?.start)
            || m.info(f.return_type as u32)?.kind != 1
            || m.info(f.return_type as u32)?.by_ref
        {
            return None;
        }
        let owner = f.declaring_type;
        let d = m.typedef(owner);
        let c = m.md.generic_containers.get(d.generic_container as usize)?;
        if c.is_method
            || c.owner != owner
            || c.parameter_count != u32::from(arity)
            || self.ty(0) != Some(d.byval_type)
            || d.bitfield & 1 != 0
            || d.flags & 0x20 != 0
        {
            return None;
        }
        let (_, load) = private_slot(self, prior, s)?;
        let off = load.offset.checked_sub(layout(m.md.version)?.vtable)?;
        let slot = u32::try_from(off / 16).ok()?;
        if off < 0 || off % 16 != 0 || slot >= d.vtable_count {
            return None;
        }
        let token = *m
            .md
            .vtable_methods
            .get(d.vtable_start.checked_add(slot)? as usize)?;
        let mut args = None;
        let mid = if let Some(mid) = method(m, owner, slot, token) {
            mid
        } else {
            if token >> 29 != 6 || token & 1 == 0 {
                return None;
            }
            let spec = (token & 0x1fff_ffff) >> 1;
            let parent = m.info(d.parent_type as u32)?;
            let class = parent.definition?;
            let p = m.typedef(class);
            let actual = crate::layout::arguments(m, parent, p)?;
            if parent.kind != 0x15
                || parent.by_ref
                || actual.is_empty()
                || m.native.class_arguments(parent, actual.len() as u32)?
                    != m.native.owner_arguments(spec, actual.len() as u32)?
            {
                return None;
            }
            let mid = method(
                m,
                class,
                slot,
                *m.md
                    .vtable_methods
                    .get(p.vtable_start.checked_add(slot)? as usize)?,
            )?;
            if m.native.method_spec(spec)? as usize != mid
                || Self::virtual_method(m, d.byval_type, slot) != Some(mid)
            {
                return None;
            }
            args = Some(actual);
            mid
        };
        let callee = m.md.methods.get(mid)?;
        let count = callee.parameters.len();
        let hidden = u8::try_from(count + 1).ok()?;
        if count == 0
            || hidden >= 8
            || m.info(callee.return_type as u32)?.kind != 1
            || m.info(callee.return_type as u32)?.by_ref
            || m.param_mask(callee) != (1u128 << hidden) - 1
            || self.shared_pair.is_none()
                && f.parameters.iter().any(|p| {
                    !m.info(p.type_index as u32)
                        .is_some_and(|t| referent(m, owner, t))
                })
        {
            return None;
        }
        for (n, p) in callee.parameters.iter().enumerate() {
            let mut ty = m.info(p.type_index as u32)?;
            if !referent(m, callee.declaring_type, ty) {
                return None;
            }
            if let Some(args) = &args {
                if ty.kind != 0x13 {
                    return None;
                }
                let ordinal = m.md.generic_parameters.get(ty.data as usize)?.number;
                ty = m.info(*args.get(ordinal as usize)? as u32)?;
                if !referent(m, owner, ty) {
                    return None;
                }
            }
            let value = s.read((n + 1) as u8)?;
            let root = self.root(value);
            if prior.iter().any(|p| {
                p.ins.word & 0xffff_ffe0 == 0xaa1f_03e0
                    && p.written((p.ins.word & 31) as u8) == Some(value)
            }) {
                continue;
            }
            let id = if (1..8).contains(&root) {
                if let Some(pair) = &self.shared_pair {
                    pair.get(root as usize - 1)?.0
                } else {
                    f.parameters.get(root as usize - 1)?.type_index
                }
            } else {
                self.ty(root)?
            };
            let src = m.info(id as u32)?;
            if src.by_ref || src.kind != ty.kind || src.data != ty.data {
                return None;
            }
        }
        self.confirm_pair(s, load, hidden).then_some(mid)
    }
}

// A shared generic getter can return a reference whose concrete type is
// absent from TypeInfo. A fixed Object slot still has a well-defined ABI.
// Preserve the parameter identity through the class instantiation and
// require the same generic parameter on the argument loaded from this.
impl Analysis {
    pub(super) fn equality_tail(
        &mut self,
        g: &Graph,
        m: &Model<'_>,
        b: &crate::graph::Block,
        s: &Step,
        caller: usize,
    ) -> Option<(usize, Id)> {
        let from = &m.md.methods[caller];
        let owner = m.typedef(from.declaring_type);
        let arity = *m.reference_owners.get(caller)?;
        let c =
            m.md.generic_containers
                .get(owner.generic_container as usize)?;
        if !(1..=32).contains(&arity)
            || c.is_method
            || c.owner != from.declaring_type
            || c.parameter_count != u32::from(arity)
            || from.flags & 16 != 0
            || from.generic_container != -1
            || m.addresses.get(caller)? != &Some(g.blocks.first()?.start)
            || owner.bitfield & 1 != 0
            || owner.flags & 0x20 != 0
        {
            return None;
        }
        let [pred] = *b.preds.as_slice() else {
            return None;
        };
        let p = &g.blocks[pred];
        let [_, fall] = *p.edges.as_slice() else {
            return None;
        };
        if fall != b.start || p.ops.len() < 2 {
            return None;
        }
        let branch = &g.steps[p.ops.end - 1];
        let get = &g.steps[p.ops.end - 2];
        let result = s.read(0)?;
        if branch.ins.word & 0xff00_001f != 0xb400_0000
            || branch.read(0) != Some(result)
            || get.ins.flow != Flow::CallIndirect
            || get.written(0) != Some(result)
            || get.written(MEM) != s.read(MEM)
            || g.uses[result as usize] != 3
        {
            return None;
        }
        let getter = &m.md.methods[*self.calls.get(&get.ins.pc)?];
        let r = m.info(getter.return_type as u32)?;
        if getter.flags & 0x857 != 0x846
            || getter.generic_container != -1
            || r.kind != 0x13
            || !referent(m, getter.declaring_type, r)
        {
            return None;
        }
        let (expected, actual) = if let Some(pair) = &self.shared_pair {
            let [param] = getter.parameters.as_slice() else {
                return None;
            };
            let key = m.info(param.type_index as u32)?;
            let arg = self.root(get.read(1)?);
            let rhs = self.root(s.read(1)?);
            let at = |id: Id| -> Option<TypeInfo> {
                m.info(pair.get(id.checked_sub(1)? as usize)?.0 as u32)
            };
            let index = at(arg)?;
            if getter.declaring_type != from.declaring_type
                || self.root(get.read(0)?) != 0
                || arg == rhs
                || key.by_ref
                || (key.kind, key.data) != (index.kind, index.data)
            {
                return None;
            }
            (r, at(rhs)?)
        } else {
            let inst = m.info(self.ty(get.read(0)?)? as u32)?;
            if !getter.parameters.is_empty()
                || inst.kind != 0x15
                || !reference(m, inst)
                || inst.definition != Some(getter.declaring_type)
            {
                return None;
            }
            let args = crate::layout::expression(m, inst)?;
            let ix = m.md.generic_parameters.get(r.data as usize)?.number;
            let expected = m.info(*args.get(ix as usize)? as u32)?;
            if !self.shared_variable(m, expected) {
                return None;
            }
            (expected, m.info(self.ty(s.read(1)?)? as u32)?)
        };
        if !referent(m, from.declaring_type, expected)
            || actual.by_ref
            || actual.kind != expected.kind
            || actual.data != expected.data
        {
            return None;
        }
        let load = *self.loads.get(&op_id(s, 0)?)?;
        let base = self.loads.get(&load.root)?;
        let prior = &g.steps[b.ops.start..b.ops.end - 1];
        if base.root != result
            || base.offset != 0
            || base.index.is_some()
            || load.index.is_some()
            || !prior.iter().any(|p| {
                p.ins.op == Op::Load
                    && p.read(MEM) == s.read(MEM)
                    && p.outputs.iter().any(|&(_, id)| id == load.root)
            })
        {
            return None;
        }
        let off = load.offset.checked_sub(layout(m.md.version)?.vtable)?;
        let slot = u32::try_from(off / 16).ok()?;
        if off < 0 || off % 16 != 0 {
            return None;
        }
        let mid = abstract_slots::declaration(m, owner.parent_type, slot)?;
        let callee = m.md.methods.get(mid)?;
        let cls = m.typedef(callee.declaring_type);
        let [arg] = callee.parameters.as_slice() else {
            return None;
        };
        let param = m.info(arg.type_index as u32)?;
        if callee.name != "Equals"
            || cls.name != "Object"
            || cls.namespace != "System"
            || !matches!(m.image(mid), "mscorlib.dll" | "System.Private.CoreLib.dll")
            || callee.flags & 0x457 != 0x46
            || m.info(callee.return_type as u32)?.kind != 2
            || param.by_ref
            || param.kind != 0x1c
            || param.data != u64::from(callee.declaring_type)
        {
            return None;
        }
        self.confirm_pair(s, load, 2).then_some((mid, result))
    }
}
#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn slots_require_one_accessible_declaration_and_compatible_token() {
        let mut elf = crate::native::tests::example();
        elf[0x480..0x48b].copy_from_slice(b"Example.dll");
        for (off, word) in [
            (0x550, 2u64),
            (0x558, 0x700),
            (0x560, 2),
            (0x568, 0x710),
            (0x700, 0x8a0),
            (0x708, 0x8c0),
            (0x710, 0x8e0),
            (0x718, 0x8f0),
            (0x680, 0),
            (0x688, 0x120000),
            (0x690, 1),
            (0x698, 0x120000),
            (0x6a0, 0),
            (0x6a8, 0x1c0000),
            (0x6b0, 0),
            (0x6b8, 0x80000),
        ] {
            elf[off..off + 8].copy_from_slice(&word.to_le_bytes())
        }
        let input = crate::input::Inputs {
            elf,
            metadata: crate::metadata::tests::fixture(31, 4),
        };
        let mut m = Model::load(&input).unwrap();
        let d = &mut m.md.types[0];
        d.flags = 0x80;
        d.bitfield = 0;
        d.generic_container = 0;
        d.method_count = 1;
        d.method_start = 0;
        d.vtable_count = 2;
        let f = &mut m.md.methods[0];
        f.flags = 0x444;
        f.generic_container = -1;
        f.declaring_type = 0;
        f.slot = 1;
        let find = |m: &Model<'_>, token| method(m, 0, 1, token);
        assert_eq!(find(&m, 1), Some(0));
        assert_eq!(find(&m, 0x60000001), None);
        m.md.methods[0].flags = 0x46;
        assert_eq!(find(&m, 1), None);
        assert_eq!(find(&m, 0x60000001), Some(0));
        assert_eq!(find(&m, 0x60000003), None);
        assert_eq!(find(&m, 0x60000000), None);
        m.md.methods[0].flags = 0x56;
        assert_eq!(find(&m, 0x60000001), None);
        m.md.methods[0].flags = 0x46;
        m.md.methods.truncate(1);
        m.md.methods.push(m.md.methods[0].clone());
        m.md.types[0].method_count = 2;
        assert_eq!(find(&m, 0x60000001), None);
        m.md.methods[1].slot = 0;
        assert_eq!(find(&m, 0x60000001), None);
    }

    #[test]
    fn tail_target_uses_the_entry_receiver_at_the_latest_memory_version() {
        let valid = |load, between| {
            let body = [load, between, 0xf9415504u32, 0xd61f0080]
                .into_iter()
                .flat_map(u32::to_le_bytes)
                .collect::<Vec<_>>();
            let g = Graph::build(0x4000, &body, |_| 0, 0).unwrap();
            let mut a = Analysis::default();
            a.track(&g);
            private_slot(&a, &g.steps[..3], &g.steps[3]).is_some()
        };
        assert!(valid(0xf9400008, 0xd503201f));
        assert!(!valid(0xf9400028, 0xd503201f)); // x1 as receiver
        assert!(!valid(0xf9400008, 0xf900001f)); // overwrite klass
        assert!(!valid(0xf9400008, 0xaa0103e0)); // change receiver
        assert!(!valid(0xf9400408, 0xd503201f)); // wrong field
    }
}
