//! A box of a complete, unmodified by-value argument. The managed box
//! stays at the call, even if its result is unused. Preserve other writes.
use super::*;
use crate::graph::V0;

// Only move through full scalar copies of exactly the transferred width.
// Distinct lanes must reach the stores in byte order, not instruction order.
fn origin(g: &Graph, site: Site, view: u8) -> Option<Reg> {
    let mut r = site.reg(g)?;
    let mut v = g.steps[site.i].read(r)?;
    for step in g.steps[..site.i].iter().rev().take(64) {
        if v == Id::from(r) {
            break;
        }
        if step.written(r) != Some(v) {
            continue;
        }
        let ops = &step.ins.operands;
        let expected = if matches!(view, b's' | b'd') {
            "fmov"
        } else {
            "mov"
        };
        if step.ins.mnemonic != expected
            || ops.len() != 2
            || ops.iter().any(|s| s.as_bytes().first() != Some(&view))
        {
            return None;
        }
        r = reg(&ops[1])?;
        v = step.read(r)?;
    }
    (v == Id::from(r)).then_some(r)
}

impl Scan {
    fn box_lanes(
        &self,
        g: &Graph,
        site: Site,
        start: i64,
        width: i64,
        count: u8,
        view: u8,
    ) -> Option<(Reg, Vec<Site>)> {
        let mut first = None;
        let mut sites = Vec::new();
        for k in 0..count {
            let off = start.checked_add(i64::from(k) * width)?;
            let slot = self.slots.get(&off)?;
            let [store] = slot.sites.as_slice() else {
                return None;
            };
            let ins = &g.steps[store.i].ins;
            let mem = ins.memory.as_ref()?;
            if slot.blocked
                || slot.end != off + width
                || slot.view != view
                || store.block != site.block
                || store.i >= site.i
                || store.load(g)
                || mem.writeback
                || mem.base != "sp"
                || mem.index.is_some()
            {
                return None;
            }
            let r = origin(g, *store, view)?;
            if first.get_or_insert(r).checked_add(k) != Some(r) {
                return None;
            }
            sites.push(*store);
        }
        Some((first?, sites))
    }

    pub(super) fn boxed_argument(
        &self,
        g: &Graph,
        plan: &mut Plan,
        m: &Model<'_>,
        id: usize,
        facts: &crate::usage::Facts,
    ) -> Option<()> {
        let &[(site, start)] = self.arguments.as_slice() else {
            return None;
        };
        if site.n != 1
            || !self.pointer_slots.is_empty()
            || !self.unbounded.is_empty()
            || self.outgoing_end.is_some()
            || !self
                .pops
                .iter()
                .all(|(s, _)| s.block != site.block || s.i > site.i)
        {
            return None;
        }
        let call = &g.steps[site.i];
        let Flow::Call(target) = call.ins.flow else {
            return None;
        };
        let helper = m.helpers.get(&target)?;
        if helper.name != "il2cpp_value_box" || helper.args != 2 || !helper.returns {
            return None;
        }
        let class = call.read(0)?;
        let addr = call.read(1)?;
        let &ty = facts.classes.get(&class)?;
        let t = m.info(ty as u32)?;
        if t.by_ref
            || g.uses[class as usize] != 1
            || g.uses[addr as usize] != 1
            || !self.addresses.contains_key(&addr)
        {
            return None;
        }
        let bytes = crate::layout::width(m, t)?;
        let (width, n, view) = if let Some((bits, count)) = m.hfa(ty) {
            (
                i64::from(bits / 8),
                count,
                if bits == 32 { b's' } else { b'd' },
            )
        } else if matches!(t.kind, 8..=11) || crate::infer::enum_storage(m, ty).is_some() {
            (bytes, 1, if bytes == 4 { b'w' } else { b'x' })
        } else {
            return None;
        };
        if !matches!(width, 4 | 8) || width * i64::from(n) != bytes || start % width != 0 {
            return None;
        }
        let (r, sites) = self.box_lanes(g, site, start, width, n, view)?;
        if !(r < 8 || (V0..V0 + 8).contains(&r)) {
            return None;
        }
        let f = m.md.methods.get(id)?;
        if !crate::specialize::register_call(m, f) {
            return None;
        }
        let (_, name, param) = m.params(f).into_iter().find(|(p, _, _)| *p == r)?;
        let p = m.info(param as u32)?;
        if name == "this"
            || p.by_ref
            || p.kind != t.kind
            || p.definition != t.definition
            || p.data != t.data
        {
            return None;
        }
        for store in sites {
            plan.actions
                .insert((g.steps[store.i].ins.pc, store.n), Action::Drop);
        }
        plan.silent.insert(addr);
        plan.boxed_argument = Some((call.ins.pc, name));
        Some(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{helpers::Helper, input::Inputs, usage::Facts};

    #[test]
    fn hfa_lanes_need_exact_copies_order_and_no_alias() {
        fn lanes(a: u32, b: u32, stp: u32, extra: u32) -> Option<Reg> {
            let words = [
                0xd10083ff, a, b, stp, extra, 0x910023e1, 0x94000020, 0x910083ff, 0xd65f03c0,
            ];
            let bytes = words
                .into_iter()
                .flat_map(u32::to_le_bytes)
                .collect::<Vec<_>>();
            let g = Graph::build(0x1000, &bytes, |_| 3, 1).unwrap();
            let mut scan = Scan::default();
            walk(&g, |block, i, state, e| {
                scan.observe(&g, Site { block, i, n: 0 }, state, e, &|_| Some(0), None)
            });
            scan.mark_overlaps();
            let (site, off) = scan.arguments[0];
            scan.box_lanes(&g, site, off, 4, 2, b's').map(|(r, _)| r)
        }
        let copy0 = 0x1e204008; // fmov s8,s0
        let copy1 = 0x1e204029; // fmov s9,s1
        let pair = 0x2d0127e8; // stp s8,s9,[sp,#8]
        let nop = 0xd503201f;
        assert_eq!(lanes(copy0, copy1, pair, nop), Some(V0));
        assert_eq!(lanes(copy0, copy1, 0x2d0123e9, nop), None);
        assert_eq!(lanes(copy0, 0x1e604029, pair, nop), None); // fmov d9,d1
        assert_eq!(lanes(copy0, copy1, pair, 0xb9400be2), None); // readback
        assert_eq!(lanes(copy0, copy1, pair, 0x390033e2), None); // partial write
        assert_eq!(lanes(copy0, copy1, 0xbd000be8, nop), None); // missing lane
    }
    #[test]
    fn boxing_needs_the_declared_type_and_an_exclusive_destination() {
        let mut elf = crate::native::tests::example();
        elf[0x480..0x48b].copy_from_slice(b"Example.dll");
        elf[0x688..0x690].copy_from_slice(&0x0008_0000_u64.to_le_bytes()); // int
        elf[0x698..0x6a0].copy_from_slice(&0x0009_0000_u64.to_le_bytes()); // uint
        let data = Inputs {
            elf,
            metadata: crate::metadata::tests::fixture(31, 4),
        };
        let mut m = Model::load(&data).unwrap();
        let f = &mut m.md.methods[0];
        f.flags = 0x10;
        f.generic_container = -1;
        f.return_type = 0;
        f.parameters[0].type_index = 0; // int
        m.helpers
            .insert(0x1094, Helper::new("il2cpp_value_box", 2, true));
        let plan = |ty: i32, extra: u32, outgoing: Option<u64>| {
            let words = [
                0xd10083ff, 0xb9000be0, 0xf9400040, extra, 0x910023e1, 0x94000020, 0x910083ff,
                0xd65f03c0,
            ];
            let bytes = words
                .into_iter()
                .flat_map(u32::to_le_bytes)
                .collect::<Vec<_>>();
            let g = Graph::build(0x1000, &bytes, |_| 3, 1).unwrap();
            let mut facts = Facts::default();
            facts.classes.insert(g.steps[2].written(0).unwrap(), ty);
            Plan::for_method(
                &g,
                |_| outgoing,
                Some((&m, &Analysis::default())),
                Some(&facts),
                Some(0),
            )
        };
        let nop = 0xd503201f;
        let p = plan(0, nop, Some(0));
        assert!(p.boxed_argument.is_some());
        assert_eq!(p.action(0x1004, 0), Action::Drop);
        for p in [
            plan(1, nop, Some(0)),
            plan(0, 0xb9400be3, Some(0)),
            plan(0, nop, None),
        ] {
            assert!(p.boxed_argument.is_none());
            assert_eq!(p.action(0x1004, 0), Action::Keep);
        }
    }
}
