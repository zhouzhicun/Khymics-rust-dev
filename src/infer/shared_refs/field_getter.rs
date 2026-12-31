//! Prove the receiver and signature of an inlined generic owner's field
//! access separately. The address helper and both RGCTX reads remain visible.
use super::*;
use crate::graph::MEM;

// BR can dispatch a method pointer loaded with its MethodInfo. Only
// permit full-width pair loads followed by moves and frame restores.
// A jump to the middle would invalidate the reaching-definition proof.
pub(super) fn dispatch_tail(bytes: &[u8], pos: usize) -> bool {
    let words = bytes.as_chunks::<4>().0;
    let Some(ins) = words.get(pos) else {
        return false;
    };
    let target = (u32::from_le_bytes(*ins) >> 5) & 31;
    if u32::from_le_bytes(*ins) & 0xffff_fc1f != 0xd61f_0000 || target >= 18 {
        return false;
    }
    let mut restored = false;
    for (i, &raw) in words[..pos].iter().enumerate().rev().take(12) {
        let w = u32::from_le_bytes(raw);
        let a = w & 31;
        let b = (w >> 10) & 31;
        let base = (w >> 5) & 31;
        if w & 0xffff_8000 == 0xa940_0000
            && base != 31
            && a == target
            && b != a
            && b != 31
            && restored
        {
            return words.iter().enumerate().all(|(n, &raw)| {
                let x = u32::from_le_bytes(raw);
                let d = if x >> 26 == 5 {
                    (x << 6) as i32 >> 6
                } else if x >> 24 == 0x54 || x & 0x7e00_0000 == 0x3400_0000 {
                    (x << 8) as i32 >> 13
                } else if x & 0x7e00_0000 == 0x3600_0000 {
                    (x << 13) as i32 >> 18
                } else {
                    return true;
                };
                !n.checked_add_signed(d as isize)
                    .is_some_and(|j| i < j && j <= pos)
            });
        }
        if a == target {
            return false;
        }
        if w & 0x7fe0_ffe0 == 0x2a00_03e0 && a != 30 {
            continue;
        }
        if !matches!(w & 0xffc0_0000, 0xa940_0000 | 0xa8c0_0000)
            || base != 31
            || b == target
            || a == b
        {
            return false;
        }
        restored |= a == 30 || b == 30;
    }
    false
}

fn identity(m: &Model<'_>, owner: u32, t: crate::native::TypeInfo, arity: u32) -> Option<Vec<u64>> {
    let d = m.md.types.get(owner as usize)?;
    let c = m.md.generic_containers.get(d.generic_container as usize)?;
    if t.kind != 0x15 || t.by_ref || c.owner != owner || c.is_method || c.parameter_count != arity {
        return None;
    }
    let args = m.native.class_arguments(t, arity)?;
    let ids = m.type_ids.get_or_init(|| m.native.type_indices());
    for (i, arg) in args.iter().enumerate() {
        let v = m.info(*ids.get(arg)? as u32)?;
        let ix = c.parameter_start.checked_add(i as u32)?;
        let p = m.md.generic_parameters.get(ix as usize)?;
        if v.kind != 0x13
            || v.by_ref
            || v.data != u64::from(ix)
            || p.owner as i32 != d.generic_container
            || usize::from(p.number) != i
        {
            return None;
        }
    }
    Some(args)
}

fn resolve(
    m: &Model<'_>,
    spec: u32,
    field_slot: u32,
    method_slot: u32,
    target: u64,
) -> Option<(String, usize, crate::layout::Buffer)> {
    let from = m.native.method_spec(spec)? as usize;
    let owner = m.md.methods.get(from)?.declaring_type;
    let d = m.md.types.get(owner as usize)?;
    let (area, args) = crate::layout::receiver_storage(m, from, spec)?;
    let n = u32::try_from(args.len()).ok()?;
    let klass = m.info(m.native.context_class(m.image(from), d.token, field_slot)?)?;
    if klass.definition != Some(owner) || d.field_count == 0 {
        return None;
    }
    let vars = identity(m, owner, klass, n)?;
    let field = m.md.fields.get(d.field_start as usize)?;
    let ty = m.info(field.type_index as u32)?;
    if ty.attributes & 0x50 != 0 || identity(m, owner, ty, n)? != vars {
        return None;
    }
    let open = m
        .native
        .context_method(m.image(from), d.token, method_slot)?;
    let mid = m.native.method_spec(open)? as usize;
    let method = m.md.methods.get(mid)?;
    let decl = m.md.types.get(method.declaring_type as usize)?;
    let prop = property::declared_getter(m, mid, 0x11)?;
    if ty.definition != Some(method.declaring_type)
        || m.fully_shared_methods[mid] != (n as u16, 0)
        || m.native.owner_arguments(open, n)? != vars
        || m.info(enum_storage(m, method.return_type)? as u32)?.kind != 8
        || !matching_copy(m, mid, m.addresses[mid]?, target, true)?
    {
        return None;
    }
    let names = args.iter().map(|&t| m.ty(t)).collect::<Vec<_>>().join(", ");
    Some((
        format!("{}<{names}>", crate::model::bare(&decl.name)),
        prop,
        area,
    ))
}

impl Analysis {
    pub(crate) fn bind_field_getters(&mut self, g: &mut Graph, m: &Model<'_>, f: &Facts) {
        if !matches!(m.md.version, 29 | 31) || f.fixed_specs.is_empty() {
            return;
        }
        let mut helpers = HashMap::new();
        for s in &g.steps {
            if let Flow::Call(t) = s.ins.flow
                && m.helpers.get(&t).is_some_and(|h| {
                    h.name == "il2cpp_codegen_instance_field_address" && h.returns && h.args == 2
                })
                && let (Some(out), Some(field)) = (s.written(0), s.read(1))
                && let Some(addr) = self.loads.get(&self.root(field))
                && addr.index.is_none()
                && addr.offset == 128
            {
                helpers.insert(out, (addr.root, s.ins.pc));
            }
        }
        if helpers.is_empty() {
            return;
        }
        let inits = context::Initializers::collect(self, g, |pc| {
            m.helpers
                .get(&pc)
                .is_some_and(|h| h.name == "il2cpp_codegen_init_class" && h.returns && h.args == 1)
        });
        let frames = std::cell::OnceCell::new();
        let mut proofs = HashMap::new();
        let mut trimmed = Vec::new();
        for b in &g.blocks {
            let steps = &g.steps[b.ops.clone()];
            for (i, pair) in steps.windows(2).enumerate() {
                let (s, next) = (&pair[0], &pair[1]);
                let Flow::Call(t) = s.ins.flow else { continue };
                let (Some(r), Some(meta), Some(out)) = (s.read(0), s.read(1), s.written(0)) else {
                    continue;
                };
                if s.ins.word >> 26 != 0x25
                    || s.inputs.iter().any(|&(r, _)| !matches!(r, 0 | 1 | MEM))
                    || self.calls.contains_key(&s.ins.pc)
                    || self.specialized.contains_key(&s.ins.pc)
                    || f.init.contains(&t)
                    || !m.unregistered(t)
                    || g.uses[out as usize] != 1
                    || g.uses[meta as usize] != 1
                    || !local_info(g, &steps[..i], s, meta, 1)
                    || next.read(0) != Some(out)
                    || next.ins.word & 0xfe00001f != 0x34000000
                    || s.outputs
                        .iter()
                        .any(|&(r, id)| r != 0 && r != MEM && g.uses[id as usize] != 0)
                {
                    continue;
                }
                let Some(&(klass, field_pc)) = helpers.get(&self.root(r)) else {
                    continue;
                };
                let (Some((a, x)), Some((origin, y))) =
                    (inits.origin(self, klass), inits.origin(self, meta))
                else {
                    continue;
                };
                if a != origin || !f.fixed_specs.contains(&a) {
                    continue;
                }
                let Some(&spec) = f.specs.get(&a) else {
                    continue;
                };
                let Some((ty, prop, area)) = proofs
                    .entry((spec, x, y, t))
                    .or_insert_with(|| resolve(m, spec, x, y, t))
                    .as_ref()
                else {
                    continue;
                };
                if frames
                    .get_or_init(|| stack::argument_capacity(g, 0))
                    .get(&field_pc)
                    .is_some_and(|&cap| cap >= area.size && cap % area.align == 0)
                {
                    self.field_getters.insert(s.ins.pc, (ty.clone(), *prop));
                    trimmed.push((b.ops.start + i, meta));
                }
            }
        }

        // Remove only the implicit MethodInfo input. The original memory
        // operation must still execute and can still fault at the same PC.
        for (i, meta) in trimmed {
            g.steps[i].inputs.retain(|&(r, _)| r != 1);
            g.uses[meta as usize] -= 1;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn indirect_tail_needs_an_unmodified_code_pointer_and_frame_restore() {
        // Pair of code and context, register copies, stack restores, BR.
        let check = |i: usize, w: u32| {
            let mut ins = [
                0xd503201f, 0xa9400803, 0xaa1303e0, 0x2a1403e1, 0xa9414ff4, 0xa8c257fe, 0xd61f0060,
            ];
            ins[i] = w;
            let bytes = ins
                .into_iter()
                .flat_map(u32::to_le_bytes)
                .collect::<Vec<_>>();
            dispatch_tail(&bytes, 6)
        };
        assert!(check(0, 0x14000001)); // branch to pair
        assert!(!check(0, 0x14000002)); // branch into middle
        assert!(!check(0, 0x34000080)); // CBZ skips pointer load
        assert!(!check(0, 0x370000c0)); // TBNZ directly to BR
        assert!(!check(1, 0x29400803)); // 32-bit pointer
        assert!(!check(1, 0xa9400804)); // another register
        assert!(!check(2, 0xaa1303e3)); // clobber
        assert!(!check(3, 0x94000010)); // intervening call
        assert!(!check(4, 0xa9414fe3)); // clobber during restore
        assert!(!check(5, 0xa8c257fd)); // no LR restore
        assert!(!check(6, 0xd61f0040)); // wrong target
    }
}
