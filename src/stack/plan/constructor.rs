//! A complete, private value-type constructor receiver returned in registers.
//! Keep the real constructor call, including all argument evaluation. A
//! matching load is the constructed value, never the zero written before BL.
use super::*;
use crate::graph::{MEM, V0};

#[derive(Clone, Copy)]
struct ReturnLayout {
    first: Reg,
    view: u8,
    width: i64,
    count: u8,
}

impl ReturnLayout {
    fn get(m: &Model<'_>, caller: usize, ty: i32, bytes: i64) -> Option<Self> {
        let layout = if let Some((bits, count)) = m.hfa(ty) {
            m.hfa_members(ty)?;
            Self {
                first: V0,
                view: match bits {
                    32 => b's',
                    64 => b'd',
                    _ => return None,
                },
                width: i64::from(bits / 8),
                count,
            }
        } else {
            Self {
                first: 0,
                view: b'x',
                width: 8,
                count: match bytes {
                    8 => 1,
                    16 => 2,
                    _ => return None,
                },
            }
        };
        let mask = ((1u128 << layout.count) - 1) << layout.first;
        (m.return_mask(caller) == mask && layout.width * i64::from(layout.count) == bytes)
            .then_some(layout)
    }

    fn read(
        self,
        g: &Graph,
        site: Site,
        off: i64,
        ret: &crate::graph::Step,
        mask: &mut u8,
    ) -> Option<()> {
        let step = &g.steps[site.i];
        let (width, count) = layout(&step.ins)?;
        if width != self.width
            || off < 0
            || off % width != 0
            || site.n >= count
            || step.ins.operands[site.n].as_bytes().first() != Some(&self.view)
        {
            return None;
        }
        let lane = u8::try_from(off / width).ok()?;
        if lane >= self.count || *mask & (1 << lane) != 0 || site.reg(g)? != self.first + lane {
            return None;
        }
        let r = self.first + lane;
        let value = step.written(r)?;
        if ret.read(r)? != value || g.uses[value as usize] != 1 {
            return None;
        }
        *mask |= 1 << lane;
        Some(())
    }
}

impl Scan {
    pub(super) fn constructed_return(
        &self,
        g: &Graph,
        p: &mut Plan,
        m: &Model<'_>,
        a: &Analysis,
        caller: usize,
    ) -> Option<()> {
        let &[(site, start)] = self.arguments.as_slice() else {
            return None;
        };
        let &[(pop, 0)] = self.pops.as_slice() else {
            return None;
        };
        if site.n != 0
            || start >= 0
            || self.call_sp? > start
            || self.returns != 1
            || pop.block != site.block
            || pop.i <= site.i
            || !self.pointer_slots.is_empty()
            || !self.unbounded.is_empty()
            || self.outgoing_end.is_some()
        {
            return None;
        }
        let block = &g.blocks[site.block];
        let ret = &g.steps[block.ops.end - 1];
        let call = &g.steps[site.i];
        let Flow::Call(pc) = call.ins.flow else {
            return None;
        };
        let receiver = call.read(0)?;
        if !self.addresses.contains_key(&receiver)
            || g.uses[receiver as usize] != 1
            || ret.ins.flow != Flow::Return
            || !block.edges.is_empty()
            || m.helpers.contains_key(&pc)
            || a.specialized.contains_key(&call.ins.pc)
        {
            return None;
        }
        let method = m.unique(pc)?;
        let md = m.md.methods.get(method)?;
        let d = m.md.types.get(md.declaring_type as usize)?;
        let ret_ty = m.md.methods.get(caller)?.return_type;
        let t = m.info(ret_ty as u32)?;
        let result = m.info(md.return_type as u32)?;
        if md.name != ".ctor"
            || md.flags & 0x3c57 != 0x1806
            || md.generic_container != -1
            || md.parameters.is_empty()
            || md.parameters.len() > 6
            || d.generic_container != -1
            || d.bitfield & 3 != 1
            || d.flags & 0x18 != 8
            || t.by_ref
            || t.kind != 0x11
            || t.definition != Some(md.declaring_type)
            || result.by_ref
            || result.kind != 1
            || m.addresses[method] != Some(pc)
            || !crate::specialize::register_call(m, md)
            || !md.parameters.iter().all(|arg| {
                m.info(arg.type_index as u32)
                    .is_some_and(|x| !x.by_ref && matches!(x.kind, 8..=13))
            })
            || m.abi_inputs(md).any(|(r, _, _)| call.read(r).is_none())
        {
            return None;
        }
        let bytes = crate::layout::width(m, t)?;
        let abi = ReturnLayout::get(m, caller, ret_ty, bytes)?;
        let end = start.checked_add(bytes)?;
        if !matches!(bytes, 8 | 16) || start % 8 != 0 || end > 0 {
            return None;
        }
        self.complete_return(g, p, site, start, abi)?;
        let local = p.locals;
        p.locals += 1;
        p.typed.insert(local, ret_ty);
        p.silent.insert(receiver);
        p.record = Some(HashMap::from([
            (site.i, RecordOp::Construct { method, local }),
            (block.ops.end - 1, RecordOp::Return(local)),
        ]));
        Some(())
    }

    // One complete zero initializer and one complete reload, with the
    // constructor's memory version on each outgoing lane. A pair may
    // include LR in the other half; prove that save independently.
    fn complete_return(
        &self,
        g: &Graph,
        p: &mut Plan,
        site: Site,
        start: i64,
        abi: ReturnLayout,
    ) -> Option<()> {
        let call = &g.steps[site.i];
        let block = &g.blocks[site.block];
        let ret = &g.steps[block.ops.end - 1];
        let bytes = abi.width * i64::from(abi.count);
        let end = start.checked_add(bytes)?;
        let mut zero = 0u8;
        let mut loaded = 0u8;
        let mut saves = vec![];
        let mut seen = HashSet::new();
        for (&off, slot) in &self.slots {
            if off >= end || slot.end <= start {
                if slot.blocked || !seen.insert(self.preserved(g, slot)?) {
                    return None;
                }
                saves.push((off, slot, true));
                continue;
            }
            if off < start || slot.end > end {
                return None;
            }
            for &access in &slot.sites {
                let s = &g.steps[access.i];
                let mem = s.ins.memory.as_ref()?;
                if access.block != site.block || mem.base != "sp" || mem.index.is_some() {
                    return None;
                }
                if access.load(g) {
                    if !matches!(s.ins.mnemonic.as_str(), "ldp" | "ldr" | "ldur")
                        || access.i <= site.i
                        || mem.writeback
                        || s.read(MEM)? != call.written(MEM)?
                    {
                        return None;
                    }
                    abi.read(g, access, off - start, ret, &mut loaded)?;
                } else {
                    if !matches!(s.ins.mnemonic.as_str(), "str" | "stur" | "stp")
                        || access.i >= site.i
                        || mem.post_index
                        || s.ins.operands[access.n] != "xzr"
                        || layout(&s.ins)?.0 != 8
                        || (off - start) % 8 != 0
                        || off + 8 > end
                        || s.written(MEM)? != call.read(MEM)?
                    {
                        return None;
                    }
                    let bit = 1 << ((off - start) / 8);
                    if zero & bit != 0 {
                        return None;
                    }
                    zero |= bit;
                }
            }
        }
        saves.reverse();
        if !seen.contains(&30)
            || zero != (1 << (bytes / 8)) - 1
            || loaded != (1 << abi.count) - 1
            || uninitialized(g, &saves, &self.pops) != 0
        {
            return None;
        }
        for slot in self.slots.values() {
            for access in &slot.sites {
                p.actions
                    .insert((g.steps[access.i].ins.pc, access.n), Action::Drop);
            }
        }
        Some(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn accepts(words: &[u32], abi: ReturnLayout) -> bool {
        let bytes = words
            .iter()
            .flat_map(|w| w.to_le_bytes())
            .collect::<Vec<_>>();
        let returns = ((1 << abi.count) - 1) << abi.first;
        let g = Graph::build(0x1000, &bytes, |_| 1, returns).unwrap();
        let mut scan = Scan::default();
        walk(&g, |block, i, state, e| {
            scan.observe(&g, Site { block, i, n: 0 }, state, e, &|_| Some(0), None)
        });
        scan.mark_overlaps();
        let &(site, start) = scan.arguments.first().unwrap();
        let mut p = Plan::default();
        let ok = scan.complete_return(&g, &mut p, site, start, abi).is_some();
        assert_eq!(ok, !p.actions.is_empty());
        ok
    }

    #[test]
    fn constructor_result_must_reload_all_abi_lanes_in_order() {
        let layout = ReturnLayout {
            first: V0,
            view: b's',
            width: 4,
            count: 4,
        };
        let mut words = [
            0xd10083ff, 0xf9000bfe, 0x910003e0, 0xa9007fff, 0x94000020, 0xd503201f, 0x2d4007e0,
            0x2d410fe2, 0xf9400bfe, 0x910083ff, 0xd65f03c0,
        ];
        assert!(accepts(&words, layout));
        for (i, replacement) in [
            (3, 0xf90003ff), // only half initialized
            (3, 0xa90007ff), // nonzero second word
            (5, 0xf90003ff), // overwrote constructor output
            (5, 0x94000020), // intervening call
            (5, 0xb94003e8), // another reader
            (6, 0x2d4003e1), // lane swap
            (7, 0xd503201f), // partial reload
            (8, 0xf94007fe), // LR overlaps receiver
        ] {
            let old = std::mem::replace(&mut words[i], replacement);
            assert!(!accepts(&words, layout), "{replacement:x}");
            words[i] = old;
        }
    }

    #[test]
    fn a_word_return_may_share_the_initial_pair_with_saved_lr() {
        let layout = ReturnLayout {
            first: 0,
            view: b'x',
            width: 8,
            count: 1,
        };
        let mut words = [
            0xa9bf7ffe, 0x910023e0, 0x94000020, 0xf94007e0, 0xd503201f, 0xf84107fe, 0xd65f03c0,
        ];
        assert!(accepts(&words, layout));
        words[4] = 0xaa0003e8; // leaked a second use
        assert!(!accepts(&words, layout));
    }
}
