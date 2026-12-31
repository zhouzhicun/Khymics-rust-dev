use super::*;

impl Scan {
    /// A conditional prologue can be bypassed by a fast return. Prove the
    /// entire saved area at once, including the SP lifetime on both paths.
    pub(super) fn wrapped(
        &self,
        g: &Graph,
        plan: &mut Plan,
        cfi: impl FnOnce() -> Option<[Option<i64>; 20]>,
    ) -> Option<()> {
        let sp = self.call_sp?;
        if self.invalid
            || !(-160..0).contains(&sp)
            || sp % 16 != 0
            || self.returns == 0
            || self.pops.is_empty()
            || self.slots.len() > 20
            || !self.unbounded.is_empty()
            || !self.arguments.is_empty()
            || self.highest_escape.is_some()
            || self.outgoing_end.is_some()
            || !self.pointer_slots.is_empty()
        {
            return None;
        }
        let &alloc = self.slots.get(&sp)?.sites.first()?;
        let first = &g.steps[alloc.i];
        let mem = first.ins.memory.as_ref()?;
        if alloc.block == 0
            || alloc.load(g)
            || !mem.writeback
            || mem.post_index
            || first.read(SP) != Some(SP.into())
            || mem.offset != sp
        {
            return None;
        }
        let active = first.written(SP)?;
        // A pop must finish the exit block, or flow directly to a lone
        // RET shared with the unframed path. No intervening block may
        // clobber a restored register or re-enter the prologue.
        for &(pop, after) in &self.pops {
            let block = &g.blocks[pop.block];
            if after != 0 || !g.steps[pop.i].ins.memory.as_ref()?.post_index {
                return None;
            }
            if !terminal(g, pop.block) {
                let [exit] = block.edges.as_slice() else {
                    return None;
                };
                let ops = &g.blocks[*g.index.get(exit)?].ops;
                if ops.len() != 1 || g.steps[ops.start].ins.flow != Flow::Return {
                    return None;
                }
            }
        }
        let offsets = cfi()?;
        offsets[11]?;
        if offsets.iter().flatten().count() != self.slots.len() {
            return None;
        }
        let mut links = HashSet::from([30]);
        let mut saved_lr = None;
        let mut transfers = HashSet::new();
        for (idx, off) in offsets.into_iter().enumerate() {
            let Some(off) = off else { continue };
            let (r, view) = if idx < 12 {
                (19 + idx as Reg, b'x')
            } else {
                (28 + idx as Reg, b'd')
            };
            let slot = self.slots.get(&off)?;
            let (&store, loads) = slot.sites.split_first()?;
            if slot.blocked
                || slot.view != view
                || slot.end != off + 8
                || store.block != alloc.block
                || store.i < alloc.i
                || store.i >= self.first_call?
                || store.load(g)
                || g.steps[store.i].read(r) != Some(r.into())
                || loads.len() != self.pops.len()
            {
                return None;
            }
            if r == 30 {
                saved_lr = Some(store.i);
            }
            for &site in &slot.sites {
                let s = &g.steps[site.i];
                let mem = s.ins.memory.as_ref()?;
                if site.reg(g) != Some(r)
                    || mem.base != "sp"
                    || mem.index.is_some()
                    || site.i != alloc.i && s.read(SP) != Some(active)
                {
                    return None;
                }
                transfers.insert(site.i);
            }
            // Every deallocation restores each register exactly once.
            for (&load, &(pop, _)) in loads.iter().zip(&self.pops) {
                let id = g.steps[load.i].written(r)?;
                if !load.load(g)
                    || load.block != pop.block
                    || load.i > pop.i
                    || g.steps[load.i + 1..g.blocks[load.block].ops.end]
                        .iter()
                        .any(|s| {
                            s.written(r).is_some()
                                || matches!(s.ins.flow, Flow::Call(_) | Flow::CallIndirect)
                        })
                {
                    return None;
                }
                if r == 30 {
                    links.insert(id);
                } else if g.uses[id as usize] != 0 {
                    return None;
                }
            }
        }
        let slots = self
            .slots
            .iter()
            .rev()
            .map(|(&off, slot)| (off, slot, true))
            .collect::<Vec<_>>();
        if uninitialized(g, &slots, &self.pops) != 0 {
            return None;
        }
        // A shared RET may join the incoming LR and the restored one.
        // Do not suppress even a single additional user of either value.
        let mut retired = Vec::new();
        for b in &g.blocks {
            for p in b.phis.iter().filter(|p| p.reg == 30) {
                let last = &g.steps[b.ops.end - 1];
                if last.ins.flow != Flow::Return
                    || last.read(30) != Some(p.id)
                    || g.uses[p.id as usize] != 1
                    || p.args.iter().any(|(_, id)| !links.contains(id))
                {
                    return None;
                }
                retired.push(p.id);
            }
        }
        links.extend(&retired);
        for (i, s) in g.steps.iter().enumerate() {
            if (s.read(SP).is_some() || s.written(SP).is_some()) && !transfers.contains(&i)
                || s.written(SP).is_some() && i != alloc.i && !s.ins.memory.as_ref()?.post_index
                || s.ins.flow == Flow::Return && !links.contains(&s.read(30)?)
                || s.ins.flow != Flow::Return && s.read(30).is_some() && Some(i) != saved_lr
            {
                return None;
            }
        }
        plan.retired_links = retired;
        for slot in self.slots.values() {
            for site in &slot.sites {
                plan.actions
                    .insert((g.steps[site.i].ins.pc, site.n), Action::Drop);
            }
        }
        Some(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const SHARED: [u32; 8] = [
        0xb40000e0, // cbz x0,ret
        0xfc1e0fe8, // str d8,[sp,#-32]!
        0xa9014ffe, // stp lr,x19,[sp,#16]
        0x94000030, // bl
        0xd503201f, // nop
        0xa9414ffe, // ldp lr,x19,[sp,#16]
        0xfc4207e8, // ldr d8,[sp],#32
        0xd65f03c0,
    ];
    fn proof(words: &[u32], d8: Option<i64>, outgoing: Option<u64>) -> Plan {
        let bytes = words
            .iter()
            .flat_map(|w| w.to_le_bytes())
            .collect::<Vec<_>>();
        let g = Graph::build(0x1000, &bytes, |_| 0xff, 0).unwrap();
        let mut scan = Scan::default();
        walk(&g, |block, i, s, e| {
            scan.observe(&g, Site { block, i, n: 0 }, s, e, &|_| outgoing, None)
        });
        scan.mark_overlaps();
        let mut plan = Plan::default();
        let mut offsets = [None; 20];
        offsets[0] = Some(-8);
        offsets[11] = Some(-16);
        offsets[12] = d8;
        scan.wrapped(&g, &mut plan, || Some(offsets));
        plan
    }

    #[test]
    fn conditional_frame_with_shared_and_separate_returns() {
        let p = proof(&SHARED, Some(-32), Some(0));
        assert_eq!(p.actions.len(), 6);
        assert_eq!(p.retired_links.len(), 1);
        let mut split = SHARED.to_vec();
        split[0] = 0xb4000100;
        split.push(0xd65f03c0);
        let p = proof(&split, Some(-32), Some(0));
        assert_eq!(p.actions.len(), 6);
        assert!(p.retired_links.is_empty());
    }

    #[test]
    fn every_save_needs_exact_unwind_slot_and_no_argument_alias() {
        for (slot, args) in [
            (None, Some(0)),
            (Some(-24), Some(0)),
            (Some(-32), None),
            (Some(-32), Some(8)),
        ] {
            assert!(proof(&SHARED, slot, args).actions.is_empty());
        }
    }

    #[test]
    fn reject_escaping_sp_partial_overlap_or_live_restore() {
        for (i, w) in [
            (4, 0x910003e9), // mov x9,sp
            (4, 0xb90017e0), // str w0,[sp,#20]
            (4, 0xf9400fe0), // ldr x0,[sp,#24]
            (5, 0xa94153fe), // mismatched destination x20
            (6, 0xfc4107e8), // wrong pop size
            (6, 0xaa1303e0), // mov x0,x19
            (6, 0xaa1e03e0), // mov x0,x30
        ] {
            let mut changed = SHARED.to_vec();
            if i == 6 && w >> 24 == 0xaa {
                changed[0] = 0xb4000100;
                changed.insert(i, w);
            } else {
                changed[i] = w;
            }
            let p = proof(&changed, Some(-32), Some(0));
            assert!(p.actions.is_empty() && p.retired_links.is_empty(), "{w:x}");
        }
    }
}
