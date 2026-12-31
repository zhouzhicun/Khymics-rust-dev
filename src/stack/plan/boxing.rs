//! A box of a complete by-value argument or a captured scalar field. The managed box
//! stays at the call, even if its result is unused. Preserve other writes.
mod expressions;
use super::*;
use crate::graph::V0;

// Only move through full scalar copies of exactly the transferred width.
// Distinct lanes must reach the stores in byte order, not instruction order.
pub(super) fn origin(g: &Graph, site: Site, view: u8) -> Option<Reg> {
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

// Use only fixed-width primitive classes resolved from the runtime table.
// The kind distinguishes equal-width types with different boxed identities.
pub(super) fn primitive(name: &str) -> Option<(u8, i64, u8)> {
    Some(match name {
        "Boolean" => (2, 1, b'w'),
        "Char" => (3, 2, b'w'),
        "SByte" => (4, 1, b'w'),
        "Byte" => (5, 1, b'w'),
        "Int16" => (6, 2, b'w'),
        "UInt16" => (7, 2, b'w'),
        "Int32" => (8, 4, b'w'),
        "UInt32" => (9, 4, b'w'),
        "Int64" => (10, 8, b'x'),
        "UInt64" => (11, 8, b'x'),
        "Single" => (12, 4, b's'),
        "Double" => (13, 8, b'd'),
        _ => return None,
    })
}

impl Scan {
    fn primitive_box(
        &self,
        g: &Graph,
        m: &Model<'_>,
        a: &Analysis,
        id: usize,
        name: &str,
        (site, start): (Site, i64),
    ) -> Option<(Site, BoxValue)> {
        let (kind, width, view) = primitive(name)?;
        let slot = self.slots.get(&start)?;
        let [store] = slot.sites.as_slice() else {
            return None;
        };
        let s = &g.steps[store.i];
        let mem = s.ins.memory.as_ref()?;
        if slot.end != start.checked_add(width)?
            || start % width != 0
            || slot.view != view
            || store.block != site.block
            || store.i >= site.i
            || store.load(g)
            || layout(&s.ins) != Some((width, 1))
            || mem.base != "sp"
            || mem.writeback
            || mem.index.is_some()
        {
            return None;
        }
        // A STRB/STRH from W is deliberately blocked for general slot
        // forwarding. For boxing the complete narrow primitive, independently
        // prove isolation before accepting that exact truncation.
        // layout() records each pair lane separately, with at most
        // 16 bytes per lane. Anything ending at start is disjoint.
        if slot.blocked
            && (width >= 4
                || self
                    .slots
                    .range(start.saturating_sub(15)..slot.end)
                    .any(|(&off, other)| off != start && start < other.end))
        {
            return None;
        }
        let f = m.md.methods.get(id)?;
        let exact = |ty: i32| {
            m.info(ty as u32).is_some_and(|t| {
                !t.by_ref && t.kind == kind && crate::layout::width(m, t) == Some(width)
            })
        };
        if let Some(r) = origin(g, *store, view) {
            if !crate::specialize::register_call(m, f) || !(r < 8 || (V0..V0 + 8).contains(&r)) {
                return None;
            }
            let (_, name, ty) = m.params(f).into_iter().find(|(p, _, _)| *p == r)?;
            return (name != "this" && exact(ty)).then_some((*store, BoxValue::Parameter(name)));
        }
        // Keep the original typed field read, even across a call or a
        // mutation. Access resolves the full-width receiver through SSA
        // copies and recognizes statics independently of its register.
        let r = store.reg(g)?;
        let value = s.read(r)?;
        if g.uses[value as usize] != 1 {
            return None;
        }
        let load = g.steps[g.blocks[site.block].ops.start..store.i]
            .iter()
            .rev()
            .take(64)
            .find(|step| step.written(r) == Some(value))?;
        if let Flow::Call(pc) = load.ins.flow {
            let callee = m.unique(pc)?;
            let f = m.md.methods.get(callee)?;
            if m.helpers.contains_key(&pc)
                || f.generic_container >= 0
                || m.typedef(f.declaring_type).generic_container >= 0
                || m.return_mask(callee) != 1u128 << r
                || !exact(f.return_type)
            {
                return None;
            }
            return Some((*store, BoxValue::Snapshot(value, f.return_type)));
        }
        let mem = load.ins.memory.as_ref()?;
        if !mem.base.starts_with('x')
            || mem.index.is_some()
            || mem.writeback
            || layout(&load.ins) != Some((width, 1))
            || load.ins.operands.first()?.as_bytes().first() != Some(&view)
        {
            return None;
        }
        let field = match a.access(m, load, 0, width)? {
            crate::infer::Access::Member(root, field) if !a.spilled_values.contains(&root) => field,
            crate::infer::Access::Static(_, field) => field,
            _ => return None,
        };
        // Do not change the type of an unsigned narrow read from a
        // signed field. Its register representation is not the field type.
        if matches!(
            (kind, load.ins.mnemonic.as_str()),
            (4, "ldrb" | "ldurb") | (6, "ldrh" | "ldurh")
        ) {
            return None;
        }
        exact(field.ty).then_some((*store, BoxValue::Snapshot(value, field.ty)))
    }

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
        a: &Analysis,
        id: usize,
        facts: &crate::usage::Facts,
    ) -> Option<()> {
        if self.arguments.is_empty()
            || self.arguments.len() > 64
            || !self.pointer_slots.is_empty()
            || !self.unbounded.is_empty()
            || self.outgoing_end.is_some()
        {
            return None;
        }
        let mut commit = |pc, store: Site, source, class, addr| {
            plan.actions
                .insert((g.steps[store.i].ins.pc, store.n), Action::Drop);
            plan.silent.insert(addr);
            if let BoxValue::Snapshot(value, ty) = source {
                plan.boxed_types.insert(value, ty);
            }
            plan.boxed_arguments.insert(pc, source);
            plan.boxed_loads.push(class);
        };
        if let &[(site, start)] = self.arguments.as_slice() {
            let (class, addr) = self.box_inputs(g, m, site)?;
            let Some(&(_, base, name)) = facts.default_classes.iter().find(|&&(v, ..)| v == class)
            else {
                return self.box_parameter(g, plan, m, id, facts, (site, start, class, addr));
            };
            let (store, source) = self.primitive_box(g, m, a, id, name, (site, start))?;
            commit(g.steps[site.i].ins.pc, store, source, class, addr);
            if let Some(v) = base
                && g.uses[v as usize] == 1
            {
                plan.boxed_loads.push(v);
            }
            return Some(());
        }
        if facts.default_classes.is_empty() {
            return None;
        }
        // Prove every escaped pointer a private, fully consumed argument.
        // No slot may appear twice, even under different SSA names. Commit
        // only after checking all widths and uses, including shared bases.
        let mut slots = HashSet::new();
        let mut pending = Vec::new();
        let mut bases = HashMap::<Id, u32>::new();
        for &(site, start) in &self.arguments {
            let (class, addr) = self.box_inputs(g, m, site)?;
            let &(_, base, name) = facts.default_classes.iter().find(|&&(v, ..)| v == class)?;
            if !slots.insert(start) {
                return None;
            }
            let (store, source) = self.primitive_box(g, m, a, id, name, (site, start))?;
            if let Some(base) = base {
                *bases.entry(base).or_default() += 1;
            }
            pending.push((g.steps[site.i].ins.pc, store, source, class, addr));
        }
        for (pc, store, source, class, addr) in pending {
            commit(pc, store, source, class, addr);
        }
        plan.boxed_loads.extend(
            bases
                .into_iter()
                .filter_map(|(base, n)| (g.uses[base as usize] == n).then_some(base)),
        );
        Some(())
    }

    fn box_inputs(&self, g: &Graph, m: &Model<'_>, site: Site) -> Option<(Id, Id)> {
        if site.n != 1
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
        if g.uses[class as usize] != 1
            || g.uses[addr as usize] != 1
            || !self.addresses.contains_key(&addr)
        {
            return None;
        }
        Some((class, addr))
    }

    fn box_parameter(
        &self,
        g: &Graph,
        plan: &mut Plan,
        m: &Model<'_>,
        id: usize,
        facts: &crate::usage::Facts,
        (site, start, class, addr): (Site, i64, Id, Id),
    ) -> Option<()> {
        let call = &g.steps[site.i];
        let &ty = facts.classes.get(&class)?;
        let t = m.info(ty as u32)?;
        if t.by_ref {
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
        plan.boxed_arguments
            .insert(call.ins.pc, BoxValue::Parameter(name));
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
        assert!(p.boxed_arguments.len() == 1);
        assert_eq!(p.action(0x1004, 0), Action::Drop);
        for p in [
            plan(1, nop, Some(0)),
            plan(0, 0xb9400be3, Some(0)),
            plan(0, nop, None),
        ] {
            assert!(p.boxed_arguments.is_empty());
            assert_eq!(p.action(0x1004, 0), Action::Keep);
        }
    }

    #[test]
    fn shared_defaults_and_disjoint_box_slots_require_a_complete_proof() {
        let mut elf = crate::native::tests::example();
        elf[0x480..0x48b].copy_from_slice(b"Example.dll");
        elf[0x688..0x690].copy_from_slice(&0x0008_0000_u64.to_le_bytes());
        let data = Inputs {
            elf,
            metadata: crate::metadata::tests::fixture(31, 4),
        };
        let mut m = Model::load(&data).unwrap();
        let f = &mut m.md.methods[0];
        f.flags = 16;
        f.generic_container = -1;
        f.return_type = 0;
        f.parameters[0].type_index = 0;
        m.helpers
            .insert(0x1098, Helper::new("il2cpp_value_box", 2, true));
        let pair = |address, helper, kind, extra| {
            let words = [
                0xd10083ff, 0x2a0003f3, // sub sp,sp,#32; mov w19,w0
                0xb9000bf3, 0xf9400074, 0xf9402680, 0x910023e1, 0x94000020, 0xb9000ff3, 0xf9402680,
                address, helper, extra, 0x910083ff, 0xd65f03c0,
            ];
            let bytes = words
                .into_iter()
                .flat_map(u32::to_le_bytes)
                .collect::<Vec<_>>();
            let g = Graph::build(0x1000, &bytes, |_| 3, 1).unwrap();
            let mut facts = Facts::default();
            for (i, name) in [(4, "Int32"), (8, kind)] {
                facts.default_classes.push((
                    g.steps[i].written(0).unwrap(),
                    g.steps[3].written(20),
                    name,
                ));
            }
            Plan::for_method(
                &g,
                |_| Some(0),
                Some((&m, &Analysis::default())),
                Some(&facts),
                Some(0),
            )
        };
        let next = 0x910033e1;
        let helper = 0x9400001c;
        let nop = 0xd503201f;
        let p = pair(next, helper, "Int32", nop);
        assert_eq!(p.boxed_arguments.len(), 2);
        assert_eq!(p.boxed_loads.len(), 3);
        assert_eq!(p.action(0x1008, 0), Action::Drop);
        assert_eq!(p.action(0x101c, 0), Action::Drop);
        assert_eq!(pair(next, helper, "Int32", 0xaa1403e2).boxed_loads.len(), 2);
        for rejected in [
            pair(0x910023e1, helper, "Int32", nop), // both calls borrow the first slot
            pair(next, helper + 1, "Int32", nop),   // unrelated consumer
            pair(next, helper, "UInt32", nop),      // same size, different boxed type
            pair(next, helper, "Int32", 0xb9400be3), // other stack reader
        ] {
            assert!(rejected.boxed_arguments.is_empty());
            assert!(rejected.boxed_loads.is_empty());
        }
    }

    #[test]
    fn runtime_class_needs_exact_scalar_width_and_an_exclusive_slot() {
        fn plan(kind: u64, name: &'static str, store: u32, extra: u32) -> Plan {
            at(kind, name, store, extra, 8)
        }
        fn at(kind: u64, name: &'static str, store: u32, extra: u32, offset: u32) -> Plan {
            let mut elf = crate::native::tests::example();
            elf[0x480..0x48b].copy_from_slice(b"Example.dll");
            elf[0x688..0x690].copy_from_slice(&(kind << 16).to_le_bytes());
            let data = Inputs {
                elf,
                metadata: crate::metadata::tests::fixture(31, 4),
            };
            let mut m = Model::load(&data).unwrap();
            let f = &mut m.md.methods[0];
            f.flags = 16;
            f.generic_container = -1;
            f.return_type = 0;
            f.parameters[0].type_index = 0;
            m.helpers
                .insert(0x1098, Helper::new("il2cpp_value_box", 2, true));
            let words = [
                0xd10083ff,
                store,
                0xf9400048,
                0xf9400100,
                extra,
                0x910003e1 | offset << 10,
                0x94000020,
                0x910083ff,
                0xd65f03c0,
            ];
            let bytes = words
                .into_iter()
                .flat_map(u32::to_le_bytes)
                .collect::<Vec<_>>();
            let g = Graph::build(0x1000, &bytes, |_| 3, 1).unwrap();
            let mut facts = Facts::default();
            facts.default_classes.push((
                g.steps[3].written(0).unwrap(),
                g.steps[2].written(8),
                name,
            ));
            Plan::for_method(
                &g,
                |_| Some(0),
                Some((&m, &Analysis::default())),
                Some(&facts),
                Some(0),
            )
        }
        let nop = 0xd503201f;
        let word = 0xb9000be0;
        let byte = 0x390023e0;
        for (kind, name, store) in [
            (8, "Int32", word),
            (2, "Boolean", byte),
            (10, "Int64", 0xf90007e0),
            (12, "Single", 0xbd000be0),
        ] {
            let p = plan(kind, name, store, nop);
            assert!(p.boxed_arguments.len() == 1, "{name}");
            assert_eq!(p.action(0x1004, 0), Action::Drop);
            assert_eq!(p.boxed_loads.len(), 2);
        }
        // STRB at +24. STUR Q1 at +8 ends exactly there; +9
        // reaches the byte from the far end of the overlap window.
        let narrow = |store| at(2, "Boolean", 0x390063e0, store, 24);
        assert_eq!(narrow(0x3c8083e1).action(0x1004, 0), Action::Drop);
        assert_eq!(narrow(0x3c8093e1).action(0x1004, 0), Action::Keep);
        let shared = plan(8, "Int32", word, 0xaa0803e2); // mov x2,x8
        assert_eq!(shared.boxed_loads.len(), 1);
        for rejected in [
            plan(8, "Int32", word, 0xaa0003e2), // class also used by MOV
            plan(8, "Int32", word, 0xb9400be3), // readback
            plan(8, "UInt32", word, nop),
            plan(0x2008, "Int32", word, nop), // ref int
            plan(8, "Single", word, nop),
            plan(8, "Int64", word, nop),
            plan(2, "Boolean", word, nop),
            plan(8, "Int32", byte, nop),
            plan(2, "Boolean", byte, 0xb80073e2), // unaligned STUR W2,[SP,#7]
            plan(2, "Byte", byte, nop),
            plan(8, "Object", word, nop),
        ] {
            assert!(rejected.boxed_arguments.is_empty());
            assert_eq!(rejected.action(0x1004, 0), Action::Keep);
            assert!(rejected.boxed_loads.is_empty());
        }
    }
}
