//! AAPCS64 returns a non-HFA larger than two words through X8. Only
//! project a private result buffer when every touched byte is accounted
//! for by exact field loads from the producer's memory version.
use super::*;
use crate::graph::MEM;

fn producer(m: &Model<'_>, g: &Graph, site: Site, a: &Analysis) -> Option<(i32, i64)> {
    let call = &g.steps[site.i];
    let Flow::Call(target) = call.ins.flow else {
        return None;
    };
    if m.helpers.contains_key(&target)
        || a.specialized.contains_key(&call.ins.pc)
        || a.indirect_values.contains_key(&call.ins.pc)
        || call.written(0).is_some_and(|id| g.uses[id as usize] != 0)
        || m.outgoing_stack(target) != Some(0)
    {
        return None;
    }
    let id = m.unique(target)?;
    let method = m.md.methods.get(id)?;
    let ty = method.return_type;
    let t = m.info(ty as u32)?;
    if method.generic_container != -1
        || method.flags & 0x2400 != 0
        || m.md
            .types
            .get(method.declaring_type as usize)?
            .generic_container
            != -1
        || t.kind != 0x11
        || t.by_ref
        || m.hfa(ty).is_some()
        || m.addresses.get(id).copied()?? != target
    {
        return None;
    }
    let bytes = crate::layout::indirect_size(m, t)?;
    Some((ty, i64::from(bytes)))
}

impl Scan {
    pub(super) fn result_fields(
        &mut self,
        g: &Graph,
        m: &Model<'_>,
        a: &Analysis,
        p: &mut Plan,
    ) -> Option<()> {
        if self.arguments.is_empty()
            || self.arguments.len() > 32
            || !self.pointer_slots.is_empty()
            || !self.unbounded.is_empty()
            || self.outgoing_end.is_some()
            || self.arguments.iter().any(|(s, _)| s.n != 8)
        {
            return None;
        }
        let sp = self.call_sp?;
        // A later call may reuse the same buffer. Its memory definition
        // selects a new local, never the value from a previous call.
        let mut results = HashMap::new();
        let mut pending = vec![];
        let mut reads = HashMap::new();
        let mut views = None;
        for &(site, start) in &self.arguments {
            let (ty, bytes) = producer(m, g, site, a)?;
            let end = start.checked_add(bytes)?;
            let method = &g.steps[site.i];
            if start < sp
                || end > 0
                || start % 4 != 0
                || p.returned_copies.contains_key(&method.ins.pc)
                || self.slots.range(..start).any(|(_, s)| s.end > start)
                || self
                    .arguments
                    .iter()
                    .any(|(_, other)| *other > start && *other < end)
            {
                return None;
            }
            if let Some(shape) = results.insert(start, (ty, end))
                && shape != (ty, end)
            {
                return None;
            }
            let memory = method.written(MEM)?;
            pending.push((method.ins.pc, ty));
            reads.insert(memory, (site, start, p.locals + pending.len() - 1));
        }
        // Do not retire a partial set of accesses. Validate every use
        // before publishing any action or declaration.
        let mut actions = vec![];
        let mut used = HashSet::new();
        for (start, (ty, end)) in results {
            let flds = crate::layout::fields(m, ty)?;
            for (&place, slot) in self.slots.range(start..end) {
                let width = slot.end - place;
                let offset = place - start + 16;
                let field = crate::infer::container(flds, offset, width)?;
                let def = m.md.fields.get(field.number)?;
                let t = m.info(field.ty as u32)?;
                if slot.blocked
                    || slot.end > end
                    || field.offset != offset
                    || field.width != width
                    || t.by_ref
                    || t.attributes & 0x57 != 6
                    || crate::model::ident(&def.name) != def.name
                    || flds
                        .iter()
                        .filter(|f| crate::model::ident(&m.md.fields[f.number].name) == def.name)
                        .count()
                        != 1
                {
                    return None;
                }
                let reference = crate::infer::reference(m, t);
                match slot.view {
                    b'w' if t.kind == 9 => (), // W loads zero-extend into X
                    b'x' if matches!(t.kind, 10 | 11) || reference => (),
                    b's' | b'd'
                        if matches!(t.kind, 12 | 13)
                            && views
                                .get_or_insert_with(|| views::Views::collect(g, Some(m), None))
                                .matches(g, slot) => {}
                    _ => return None,
                }
                for &use_site in &slot.sites {
                    let load = &g.steps[use_site.i];
                    let mem = load.ins.memory.as_ref()?;
                    let &(site, base, local) = reads.get(&load.read(MEM)?)?;
                    let out = load.written(use_site.reg(g)?)?;
                    if !use_site.load(g)
                        || site.block != use_site.block
                        || site.i >= use_site.i
                        || base != start
                        || mem.writeback
                        || mem.index.is_some()
                        || mem.base != "sp"
                        || mem.post_index
                        || !matches!(load.ins.mnemonic.as_str(), "ldr" | "ldur" | "ldp")
                        || p.action(load.ins.pc, use_site.n) != Action::Keep
                        || g.uses[out as usize] == 0
                    {
                        return None;
                    }
                    let mut null = false;
                    if reference {
                        let next = g.steps.get(use_site.i + 1)?;
                        let edge = g.blocks[use_site.block].ops.end;
                        if use_site.i + 1 >= edge {
                            return None;
                        }
                        if g.uses[out as usize] != 1 || next.read(use_site.reg(g)?) != Some(out) {
                            return None;
                        }
                        if next.ins.word & 0xffff_fc1f == 0xf100_001f {
                            let test = g.steps.get(use_site.i + 2)?;
                            let flags = next.written(crate::graph::FLAGS)?;
                            if use_site.i + 2 >= edge
                                || !matches!(
                                    test.ins.condition,
                                    Some(crate::arm64::Condition::Eq | crate::arm64::Condition::Ne)
                                )
                                || test.read(crate::graph::FLAGS) != Some(flags)
                                || test.ins.mnemonic != "cset"
                                || g.uses[flags as usize] != 1
                            {
                                return None;
                            }
                            null = true;
                        } else if next.ins.word & 0xfe00_0000 != 0xb400_0000 {
                            return None;
                        }
                    }
                    actions.push((
                        place,
                        (load.ins.pc, use_site.n),
                        Action::Result {
                            local,
                            field: u32::try_from(field.number).ok()?,
                            null_test: null,
                        },
                        reference.then_some(out),
                    ));
                    used.insert(local);
                }
            }
        }
        if used.len() != pending.len() {
            return None;
        }
        for (call, ty) in pending {
            p.returned_copies.insert(call, p.locals);
            p.typed.insert(p.locals, ty);
            p.locals += 1;
        }
        for (place, key, action, reference) in actions {
            self.slots.get_mut(&place).unwrap().blocked = true;
            p.actions.insert(key, action);
            p.reference_loads.extend(reference);
        }
        Some(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{input::Inputs, metadata::FieldDef, model::AddressMethods};

    const NOP: u32 = 0xd503201f;
    const READ: u32 = 0xf94007e0; // ldr x0,[sp,#8]

    fn check(words: [u32; 3], address: u32, field: u64, access: u32, duplicate: bool) -> bool {
        let mut elf = crate::native::tests::example();
        elf[0x480..0x48b].copy_from_slice(b"Example.dll");
        for (offset, value) in [
            (0x688, 0x8011_0000u64),
            (0x698, 0x000a_0006),
            (0x6a8, field),
            (0x6e0, 40),
            (0x6f0, 16 | (24 << 32)),
            (0x6f8, 32),
        ] {
            elf[offset..offset + 8].copy_from_slice(&value.to_le_bytes());
        }
        let data = Inputs {
            elf,
            metadata: crate::metadata::tests::fixture(31, 4),
        };
        let mut m = Model::load(&data).unwrap();
        let d = &mut m.md.types[0];
        d.flags = 8;
        d.bitfield = 1;
        d.field_count = 3;
        d.generic_container = -1;
        d.byval_type = 0;
        m.md.fields = [("a", 1), ("b", 2), (if duplicate { "b" } else { "c" }, 1)]
            .into_iter()
            .map(|(name, type_index)| FieldDef {
                name: name.into(),
                type_index,
                token: 0,
            })
            .collect();
        let f = &mut m.md.methods[0];
        f.flags = 0x16;
        f.generic_container = -1;
        f.parameters.clear();
        f.return_type = 0;
        m.addresses[0] = Some(0x1100);
        m.address_map.insert(0x1100, AddressMethods::Single(0));
        let code = [
            0xd10083ff, 0xf9000ffe, address, 0x9400003d, words[0], access, words[1], words[2],
            0xf9400ffe, 0x910083ff, 0xd65f03c0,
        ]
        .into_iter()
        .flat_map(u32::to_le_bytes)
        .collect::<Vec<_>>();
        let g = Graph::build(0x1000, &code, |t| m.call_mask(t), 1).unwrap();
        let p = Plan::build(
            &g,
            |t| m.outgoing_stack(t),
            Some((&m, &Analysis::default())),
        );
        let kept = matches!(
            p.action(0x1014, 0),
            Action::Result {
                local: 0,
                field: 1,
                ..
            }
        );
        assert_eq!(kept, p.returned_copies.contains_key(&0x100c));
        kept
    }

    #[test]
    fn project_only_a_complete_field_of_a_private_result() {
        const ADDR: u32 = 0x910003e8; // mov x8,sp
        const LONG: u64 = 0x000a_0006;
        let ok = |address, inst, field, read, alias| {
            check([inst, NOP, NOP], address, field, read, alias)
        };
        assert!(ok(ADDR, NOP, LONG, READ, false));
        assert!(!ok(ADDR, NOP, LONG, READ, true)); // duplicate field
        assert!(!ok(ADDR, NOP, LONG & !7, READ, false)); // inaccessible
        assert!(!ok(ADDR, NOP, LONG, 0xb9400be0, false)); // narrow
        assert!(!ok(0x910043e8, NOP, LONG, READ, false)); // result exceeds frame
        assert!(!ok(0x910003e7, NOP, LONG, READ, false)); // ordinary argument
        for op in [0xf90007e1, 0x9400003c, 0xf90003e1, 0xf9400be1] {
            assert!(!ok(ADDR, op, LONG, READ, false), "{op:x}");
        }
    }

    #[test]
    fn converting_a_returned_reference_to_a_null_test_requires_exact_consumers() {
        let test = |cmp, cset| check([NOP, cmp, cset], 0x910003e8, 0x001c_0006, READ, false);
        let cmp = 0xf100001f; // cmp x0,#0
        let cset = 0x1a9f07e0; // cset w0,ne
        assert!(test(cmp, cset));
        assert!(!test(cmp + 0x400, cset)); // nonzero
        assert!(!test(cmp, cset + 0x2000)); // unsigned relation
        assert!(!test(cmp, NOP)); // full pointer returned
    }
}
