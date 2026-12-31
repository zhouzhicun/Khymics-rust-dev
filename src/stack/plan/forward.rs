//! Preserve a managed result at its original call, and pass a copy at the
//! consumer. A conditional receiver check may skip only the second call.
use super::*;
use crate::graph::MEM;

fn transfer(
    g: &Graph,
    p: &Plan,
    (from, src): (Site, i64),
    (to, dst): (Site, i64),
) -> Option<[usize; 2]> {
    if from.n != 8
        || to.n >= 8
        || !(3..=16).contains(&to.i.checked_sub(from.i)?)
        || src.abs_diff(dst) < 32
    {
        return None;
    }
    let mut start = from.i + 1;
    if from.block != to.block {
        if g.blocks[to.block].preds != [from.block]
            || g.blocks[to.block].ops.start != start + 1
            || g.steps[start].ins.mnemonic != "cbz"
        {
            return None;
        }
        start += 1;
    }
    let mut pair = [None; 2];
    for (i, s) in g.steps.iter().enumerate().take(to.i).skip(start) {
        let n = match s.ins.word & 0xffc0_03e0 {
            0xad40_03e0 => 0,
            0xad00_03e0 => 1,
            _ if matches!(s.ins.mnemonic.as_str(), "mov" | "add") && s.written(SP).is_none() => {
                continue;
            }
            _ => return None,
        };
        if p.get(&s.ins.pc) != Some(&[src, dst][n]) || pair[n].replace(i).is_some() {
            return None;
        }
    }
    let [Some(li), Some(si)] = pair else {
        return None;
    };
    let l = g.steps.get(li)?;
    let s = g.steps.get(si)?;
    let mem = g.steps[from.i].written(MEM)?;
    if li >= si
        || l.read(MEM) != Some(mem)
        || s.read(MEM) != Some(mem)
        || g.steps[to.i].read(MEM) != Some(s.written(MEM)?)
    {
        return None;
    }
    for n in 0..2 {
        let id = l.written(reg(&l.ins.operands[n])?)?;
        if g.uses[id as usize] != 1 || s.read(reg(&s.ins.operands[n])?) != Some(id) {
            return None;
        }
    }
    Some([li, si])
}

impl Scan {
    pub(super) fn forwarded(
        &mut self,
        g: &Graph,
        m: &Model<'_>,
        a: &Analysis,
        p: &mut Plan,
    ) -> Option<()> {
        let sp = self.call_sp?;
        if !(2..=512).contains(&self.arguments.len())
            || !self.arguments.len().is_multiple_of(2)
            || self.outgoing_end.is_some()
            || !self.pointer_slots.is_empty()
        {
            return None;
        }
        let mut transfers = HashSet::new();
        let mut calls = HashSet::new();
        let mut pending = vec![];
        for &[(from, src), (to, dst)] in self.arguments.as_chunks::<2>().0 {
            if !(sp..=-32).contains(&src) || !(sp..=-32).contains(&dst) || (src | dst) & 7 != 0 {
                return None;
            }
            let pair = transfer(g, p, (from, src), (to, dst))?;
            for site in [from, to] {
                let pc = g.steps[site.i].ins.pc;
                if !calls.insert(site.i)
                    || a.specialized.contains_key(&pc)
                    || a.indirect_values.contains_key(&pc)
                {
                    return None;
                }
            }
            let producer = &g.steps[from.i];
            let consumer = &g.steps[to.i];
            let signature = |site: Site| {
                let Flow::Call(t) = g.steps[site.i].ins.flow else {
                    return None;
                };
                let f = &m.md.methods[m.unique(t)?];
                if m.helpers.contains_key(&t)
                    || f.name == ".ctor"
                    || f.generic_container >= 0
                    || m.param_mask(f) & (1 << 7) != 0
                    || m.params(f).iter().any(|(r, label, ty)| {
                        if *r >= 64 {
                            return true;
                        }
                        if label == "this" || (site.i == to.i && *r == to.n as Reg) {
                            return false;
                        }
                        let Some(t) = m.info(*ty as u32) else {
                            return true;
                        };
                        t.by_ref
                            || !(matches!(t.kind, 2..=14 | 0x18 | 0x19 | 0x1c)
                                || crate::infer::reference(m, t)
                                    && crate::layout::closed_element(m, t)
                                || m.hfa(*ty).is_some()
                                || m.pair_size(*ty).is_some())
                    })
                {
                    return None;
                }
                Some(f)
            };
            let ty = signature(from)?.return_type;
            let info = m.info(ty as u32)?;
            let r = to.n as Reg;
            let target = signature(to)?;
            let result = m.info(target.return_type as u32)?;
            if result.by_ref || result.kind != 1 {
                return None;
            }
            let (_, _, arg) = m
                .params(target)
                .into_iter()
                .find(|(reg, label, _)| *reg == r && label != "this")?;
            let param = m.info(arg as u32)?;
            if info.kind != param.kind
                || info.data != param.data
                || param.by_ref
                || m.hfa(ty).is_some()
                || crate::layout::indirect_size(m, info) != Some(32)
                || producer
                    .written(0)
                    .is_some_and(|id| g.uses[id as usize] != 0)
            {
                return None;
            }
            let id = consumer.read(r)?;
            pending.push((producer.ins.pc, consumer.ins.pc, r, id, ty));
            transfers.extend(pair);
        }
        if self
            .unbounded
            .iter()
            .any(|i| !calls.contains(i) && !borrow::register_only(&g.steps[*i], m, a))
        {
            return None;
        }
        // All observations of all four lanes must belong to proved copies,
        // including any later reuse of either buffer by another call pair.
        let offsets = self
            .arguments
            .iter()
            .flat_map(|&(_, base)| [base, base + 16])
            .collect::<HashSet<_>>();
        for &off in &offsets {
            let slot = self.slots.get(&off)?;
            if slot.blocked
                || slot.view != b'q'
                || slot.end != off + 16
                || slot.sites.iter().any(|s| {
                    !transfers.contains(&s.i) || p.action(g.steps[s.i].ins.pc, s.n) != Action::Keep
                })
            {
                return None;
            }
        }
        for off in offsets {
            self.slots.get_mut(&off).unwrap().blocked = true;
        }
        for i in transfers {
            for n in 0..2 {
                p.actions.insert((g.steps[i].ins.pc, n), Action::Drop);
            }
        }
        for (from, to, r, id, ty) in pending {
            if g.uses[id as usize] == 1 && self.addresses.contains_key(&id) {
                self.live.remove(&id);
            }
            p.returned_copies.insert(from, p.locals);
            p.copied_args.insert((to, r), p.locals);
            p.typed.insert(p.locals, ty);
            p.locals += 1;
        }
        Some(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    const WORDS: [u32; 10] = [
        0xd10103ff, // sub sp,sp,#64
        0x910083e8, // add x8,sp,#32
        0x94000100, // producer
        0xb40000b4, // cbz x20,epilogue
        0xad4107e0, // ldp q0,q1,[sp,#32]
        0x910003e1, // mov x1,sp
        0xad0007e0, // stp q0,q1,[sp]
        0x94000100, // consumer
        0x910103ff, // epilogue
        0xd65f03c0,
    ];
    fn check(words: &[u32], change: impl FnOnce(&mut Graph, &mut Plan)) -> bool {
        let code = words
            .iter()
            .flat_map(|w| w.to_le_bytes())
            .collect::<Vec<_>>();
        let mut g = Graph::build(0x1000, &code, |_| 0x03, 0).unwrap();
        let mut p = Plan::new(&g, |_| Some(0));
        let mut scan = Scan::default();
        walk(&g, |block, i, state, e| {
            scan.observe(&g, Site { block, i, n: 0 }, state, e, &|_| Some(0), None)
        });
        change(&mut g, &mut p);
        let [from, to] = scan.arguments[..] else {
            return false;
        };
        transfer(&g, &p, from, to).is_some()
    }
    #[test]
    fn preserve_result_even_when_consumer_is_guarded() {
        assert!(check(&WORDS, |_, _| {}));
        let mut simple = WORDS.to_vec();
        simple.remove(3);
        assert!(check(&simple, |_, _| {}));
        assert!(!check(&WORDS, |g, _| g.blocks[1].preds.push(2)));
    }
    #[test]
    fn require_complete_private_transfer_in_original_order() {
        for (i, word) in [
            (4, 0xad4087e0), // source starts at sp+16
            (4, 0xad4103e0), // repeated lane
            (6, 0xad0003e1), // reversed lanes
            (6, 0xad0087e0), // destination starts at sp+16
            (6, 0x6d0007e0), // truncated to pair of D registers
            (6, 0xad000fe0), // q3 instead of q1
            (1, 0x910003e8), // alias of destination
            (1, 0x910083e7), // ordinary argument, no x8 result
        ] {
            let mut words = WORDS;
            words[i] = word;
            assert!(!check(&words, |_, _| {}), "{word:x}");
        }
        assert!(!check(&WORDS, |g, _| {
            let id = g.steps[4].written(32).unwrap();
            g.uses[id as usize] += 1;
        }));
        assert!(!check(&WORDS, |g, _| {
            g.steps[6].inputs.retain(|&(r, _)| r != MEM);
        }));
        for word in [0x94000100, 0xf90003e3, 0xad4107e0] {
            let mut words = WORDS.to_vec();
            words[3] += 32;
            words.insert(5, word);
            assert!(!check(&words, |_, _| {}));
        }
    }
}
