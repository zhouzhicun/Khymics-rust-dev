//! A managed value-type instance call borrows a location, not its address
//! as a numeric value. Verify the complete frame before promoting any slot.
//! In particular the same location can participate in a loop, and calls may
//! modify it. Keep loads as snapshots at their original program points.
use super::*;

fn receiver(g: &Graph, site: Site, m: &Model<'_>) -> Option<(i32, i64, bool)> {
    let s = &g.steps[site.i];
    let Flow::Call(target) = s.ins.flow else {
        return None;
    };
    let id = m.unique(target)?;
    let f = m.md.methods.get(id)?;
    let d = m.md.types.get(f.declaring_type as usize)?;
    let ty = d.byval_type;
    let t = m.info(ty as u32)?;
    let result = m.info(f.return_type as u32)?;
    if site.n != 0
        || m.helpers.contains_key(&target)
        || *m.addresses.get(id)? != Some(target)
        || f.flags & 0x2417 != 6
        || f.generic_container != -1
        || f.name.starts_with('.')
        || !f.parameters.is_empty()
        || d.generic_container != -1
        || d.bitfield & 3 != 1
        || result.by_ref
        || !matches!(result.kind, 1..=14)
        || t.by_ref
        || !crate::specialize::register_call(m, f)
    {
        return None;
    }
    match t.kind {
        8 if d.namespace == "System"
            && d.name == "Int32"
            && unwind::argument_bytes(g, m, site) == Some(4) =>
        {
            Some((ty, 4, true))
        }
        0x11 if t.definition == Some(f.declaring_type)
            && d.flags & 7 == 1
            && d.declaring_type == -1
            && crate::layout::single_gpr_fields(m, t).is_some() =>
        {
            let width = crate::layout::width(m, t)?;
            matches!(width, 4 | 8).then_some((ty, width, false))
        }
        _ => None,
    }
}

// A W store by itself proves neither a managed int nor its signedness.
// Accept a literal initializer or an increment/decrement of a full
// reload of the same place. No per-iteration forwarding of an old value.
fn counter(g: &Graph, slot: &Slot, site: Site) -> bool {
    let store = &g.steps[site.i];
    let Some(src) = site.reg(g).and_then(|r| store.read(r)) else {
        return false;
    };
    let Some(def) = g.steps[..site.i]
        .iter()
        .rev()
        .take(128)
        .find(|s| s.outputs.iter().any(|&(_, id)| id == src))
    else {
        return false;
    };
    let w = def.ins.word;
    if w & 0xff80_0000 == 0x5280_0000 {
        return true; // MOVZ Wd, #imm
    }
    if w & 0xbf80_0000 != 0x1100_0000 {
        return false;
    } // ADD/SUB immediate, W
    let r = ((w >> 5) & 31) as Reg;
    let Some(input) = def.read(r) else {
        return false;
    };
    slot.sites
        .iter()
        .any(|&read| read.load(g) && g.steps[read.i].written(r) == Some(input))
}

fn returned(g: &Graph, site: Site, m: &Model<'_>, ty: i32) -> bool {
    let Some(i) = site.i.checked_sub(1) else {
        return false;
    };
    if i < g.blocks[site.block].ops.start || site.reg(g) != Some(0) {
        return false;
    }
    let producer = &g.steps[i];
    let Flow::Call(target) = producer.ins.flow else {
        return false;
    };
    if m.helpers.contains_key(&target)
        || producer.written(0).is_none()
        || producer.written(0) != g.steps[site.i].read(0)
    {
        return false;
    }
    let Some(id) = m.unique(target) else {
        return false;
    };
    let f = &m.md.methods[id];
    f.return_type == ty
        && f.generic_container == -1
        && m.typedef(f.declaring_type).generic_container == -1
        && m.addresses[id] == Some(target)
        && m.return_mask(id) == 1
}

impl Scan {
    pub(super) fn value_receivers(
        &self,
        g: &Graph,
        p: &mut Plan,
        m: &Model<'_>,
        a: &Analysis,
    ) -> Option<()> {
        if self.arguments.is_empty()
            || self.arguments.len() > 64
            || self.returns == 0
            || self.slots.len() > 128
            || !self.pointer_slots.is_empty()
            || self.outgoing_end.is_some()
            || !p.actions.is_empty()
            || self.unbounded.iter().any(|&i| {
                let s = &g.steps[i];
                s.ins.flow != Flow::CallIndirect || !borrow::register_only(s, m, a)
            })
        {
            return None;
        }
        let mut copies = Vec::new();
        let mut types = BTreeMap::new();
        for &(site, start) in &self.arguments {
            let s = &g.steps[site.i];
            let addr = s.read(0)?;
            let (ty, width, int) = receiver(g, site, m)?;
            let slot = self.slots.get(&start)?;
            if a.specialized.contains_key(&s.ins.pc)
                || !self.addresses.contains_key(&addr)
                || g.uses[addr as usize] != 1
                || start < self.call_sp?
                || start % width != 0
                || slot.end != start.checked_add(width)?
                || slot.end > 0
                || slot.blocked
                || slot.view != if width == 4 { b'w' } else { b'x' }
            {
                return None;
            }
            let local = types.entry(start).or_insert_with(|| {
                (
                    ty,
                    int,
                    Slot {
                        end: slot.end,
                        view: slot.view,
                        blocked: false,
                        sites: slot.sites.clone(),
                    },
                )
            });
            if local.0 != ty {
                return None;
            }
            local.2.sites.push(site);
        }
        let mut actions = Vec::new();
        let mut names = Vec::new();
        let mut seen = HashSet::new();
        let mut places = Vec::new();
        let mut silent = Vec::new();
        for (&start, s) in self.slots.iter().rev() {
            if s.blocked || s.sites.len() > 64 {
                return None;
            }
            let Some(&(ty, int, ref observed)) = types.get(&start) else {
                if !seen.insert(self.preserved(g, s)?) {
                    return None;
                }
                places.push((start, s, true));
                for site in &s.sites {
                    actions.push(((g.steps[site.i].ins.pc, site.n), Action::Drop));
                }
                continue;
            };
            places.push((start, observed, false));
            let local = p.locals + names.len();
            names.push((local, ty));
            // Zeroing a struct is redundant only if no borrow sees that
            // initialization. This also handles bypasses and backedges.
            let dead_zero = !int
                && missing_definitions::<true>(g, &[(start, observed, false)], &self.pops) == 0;
            for &site in &observed.sites {
                let step = &g.steps[site.i];
                let action = if site.borrowed(g) {
                    silent.push(step.read(0)?);
                    Action::Borrow(local)
                } else {
                    let ins = &step.ins;
                    let mem = ins.memory.as_ref()?;
                    if mem.base != "sp"
                        || mem.writeback
                        || mem.index.is_some()
                        || !matches!(ins.mnemonic.as_str(), "ldr" | "ldur" | "str" | "stur")
                        || layout(ins) != Some((s.end - start, 1))
                    {
                        return None;
                    }
                    let zero = matches!(ins.operands[0].as_str(), "wzr" | "xzr");
                    if int && site.load(g) {
                        // LDR W zero-extends to X. Reject wide, address
                        // and unknown consumers of a signed snapshot.
                        let r = site.reg(g)?;
                        let id = step.written(r)?;
                        let next = g.steps.get(site.i + 1)?;
                        if g.uses[id as usize] != 1
                            || next.read(r) != Some(id)
                            || next.ins.word & 0xbf80_0000 != 0x1100_0000
                        {
                            return None;
                        }
                        Action::Load(local)
                    } else if int && (zero || counter(g, s, site)) {
                        Action::SaveScalar(local)
                    } else if zero && dead_zero {
                        Action::Drop
                    } else if !int && !site.load(g) && returned(g, site, m, ty) {
                        // A private full-width store immediately following its
                        // only producer can use the typed destination directly.
                        // Commit only once the entire frame has been checked.
                        let producer = &g.steps[site.i - 1];
                        if g.uses[step.read(0)? as usize] == 1
                            && !a.specialized.contains_key(&producer.ins.pc)
                            && !p.returned_copies.contains_key(&producer.ins.pc)
                        {
                            copies.push((producer.ins.pc, local));
                            Action::Drop
                        } else {
                            Action::Save(local)
                        }
                    } else {
                        return None;
                    }
                };
                actions.push(((step.ins.pc, site.n), action));
            }
        }
        if !seen.contains(&30) || uninitialized(g, &places, &self.pops) != 0 {
            return None;
        }
        p.locals += names.len();
        p.returned_copies.extend(copies);
        p.typed.extend(names);
        p.actions.extend(actions);
        p.silent.extend(silent);
        Some(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{input::Inputs, model::AddressMethods};

    #[test]
    fn integer_receiver_preserves_reload_and_rejects_aliases_and_missing_definitions() {
        let mut elf = crate::native::tests::example();
        elf[0x480..0x48b].copy_from_slice(b"Example.dll");
        elf[0x688..0x690].copy_from_slice(&0x80000u64.to_le_bytes());
        let input = Inputs {
            elf,
            metadata: crate::metadata::tests::fixture(31, 4),
        };
        let mut m = Model::load(&input).unwrap();
        m.md.images[0].name = "mscorlib.dll".into();
        let d = &mut m.md.types[0];
        d.byval_type = 0;
        d.name = "Int32".into();
        d.namespace = "System".into();
        d.bitfield = 1;
        d.generic_container = -1;
        let f = &mut m.md.methods[0];
        f.name = "GetHashCode".into();
        f.flags = 6;
        f.generic_container = -1;
        f.return_type = 0;
        f.parameters.clear();
        m.addresses[0] = Some(0x4100);
        m.address_map.insert(0x4100, AddressMethods::Single(0));
        let check = |initial: u32, extra: u32, update: u32, window| {
            let bytes = [
                0xd10083ff, // sub sp,sp,#32
                0xf9000bfe, // str lr,[sp,#16]
                0x52800028, // mov w8,#1
                initial,    // str w8,[sp,#12]
                extra, 0x910033e0, // add x0,sp,#12
                0x9400003a, // bl 0x4100
                0xb9400fe8, // ldr w8,[sp,#12]
                update, 0xb9000fe8, // str w8,[sp,#12]
                0xf9400bfe, // ldr lr,[sp,#16]
                0x910083ff, 0xd65f03c0,
            ]
            .into_iter()
            .flat_map(u32::to_le_bytes)
            .collect::<Vec<_>>();
            let g = Graph::build(0x4000, &bytes, |_| 1, 1).unwrap();
            let mut scan = Scan::default();
            walk(&g, |block, i, state, e| {
                scan.observe(&g, Site { block, i, n: 0 }, state, e, &|_| window, Some(&m))
            });
            scan.mark_overlaps();
            let mut p = Plan::default();
            let result = scan.value_receivers(&g, &mut p, &m, &Analysis::default());
            if result.is_some() {
                assert_eq!(p.action(0x401c, 0), Action::Load(0));
                assert_eq!(p.action(0x4024, 0), Action::SaveScalar(0));
                assert_eq!(p.action(0x4004, 0), Action::Drop);
            } else {
                assert!(p.actions.is_empty() && p.typed.is_empty());
            }
            p.action(0x4018, 0)
        };
        let store = 0xb9000fe8;
        let nop = 0xd503201f;
        let add = 0x11000508;
        assert_eq!(check(store, nop, add, Some(0)), Action::Borrow(0));
        for rejected in [
            check(nop, nop, add, Some(0)),
            check(store, 0x79001fe8, add, Some(0)), // overlapping halfword
            check(store, 0x910033e1, add, Some(0)), // another alias
            check(store, nop, 0x91000508, Some(0)), // X view
            check(store, nop, add, Some(16)),
            check(store, nop, add, None),
        ] {
            assert_eq!(rejected, Action::Keep);
        }
    }
}
