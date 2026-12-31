//! Preserve a managed result at its original call, and pass a copy at the
//! consumer. A conditional receiver check may skip only the second call.
use super::*;
use crate::graph::MEM;

// A PC-relative page load cannot read either frame buffer. It remains at
// its original position. Follow the exact address definition within this
// block, rejecting writes, writeback and any indexing via another register.
fn page_load(g: &Graph, start: usize, index: usize, memory: Id) -> bool {
    let step = &g.steps[index];
    if step.ins.word & 0xffc0_0000 != 0xf940_0000
        || step.written(MEM).is_some()
        || step.read(MEM) != Some(memory)
    {
        return false;
    }
    let base = ((step.ins.word >> 5) & 31) as Reg;
    let Some(id) = step.read(base) else {
        return false;
    };
    base != SP
        && g.steps[start..index]
            .iter()
            .any(|s| s.ins.mnemonic == "adrp" && s.written(base) == Some(id))
}

fn transfer(
    g: &Graph,
    p: &Plan,
    (from, src): (Site, i64),
    (to, dst): (Site, i64),
    bytes: i64,
) -> Option<Vec<usize>> {
    // A by-value call may consume its producer's X8 destination directly.
    // Neither a field projection nor a second physical copy is involved.
    if src == dst {
        let memory = g.steps[from.i].written(MEM)?;
        if from.n != 8
            || to.n >= 8
            || !(17..=255).contains(&bytes)
            || src & 3 != 0
            || src.checked_add(bytes)? > 0
            || from.block != to.block
            || !(1..=32).contains(&to.i.checked_sub(from.i)?)
            || g.steps[to.i].read(MEM) != Some(memory)
            || g.steps[from.i + 1..to.i].iter().any(|s| {
                !matches!(
                    s.ins.mnemonic.as_str(),
                    "mov" | "movz" | "movn" | "add" | "fmov"
                ) || s.ins.flow != Flow::Next
                    || s.written(SP).is_some()
                    || s.written(MEM).is_some()
                    || s.read(MEM).is_some()
            })
        {
            return None;
        }
        return Some(Vec::new());
    }
    if from.n != 8
        || to.n >= 8
        || !(3..=32).contains(&to.i.checked_sub(from.i)?)
        || !(32..=224).contains(&bytes)
        || bytes % 32 != 0
        || src.abs_diff(dst) < bytes as u64
        || src.checked_add(bytes)? > 0
        || dst.checked_add(bytes)? > 0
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
    // Match each independently scheduled pair by byte offset. The load
    // must supply both exact SSA values to its store, in the same order.
    let mut items = Vec::new();
    let mut loads = [None; 7];
    let mut stored = 0u8;
    let mut memory = g.steps[from.i].written(MEM)?;
    for (i, s) in g.steps.iter().enumerate().take(to.i).skip(start) {
        let load = match s.ins.word & 0xffc0_03e0 {
            0xad40_03e0 => true,
            0xad00_03e0 => false,
            _ if matches!(s.ins.mnemonic.as_str(), "mov" | "add" | "fmov" | "adrp")
                && s.written(SP).is_none()
                && s.written(MEM).is_none() =>
            {
                continue;
            }
            _ if page_load(g, start, i, memory) => continue,
            _ => return None,
        };
        let offset = p
            .get(&s.ins.pc)?
            .checked_sub(if load { src } else { dst })?;
        if !(0..bytes).contains(&offset) || offset % 32 != 0 || s.read(MEM) != Some(memory) {
            return None;
        }
        let k = (offset / 32) as usize;
        let first = reg(&s.ins.operands[0])?;
        let second = reg(&s.ins.operands[1])?;
        if first == second {
            return None;
        }
        if load {
            if loads[k]
                .replace([s.written(first)?, s.written(second)?])
                .is_some()
            {
                return None;
            }
        } else {
            let ids = loads[k]?;
            if stored & (1 << k) != 0
                || ids != [s.read(first)?, s.read(second)?]
                || ids.iter().any(|&id| g.uses[id as usize] != 1)
            {
                return None;
            }
            memory = s.written(MEM)?;
            stored |= 1 << k;
        }
        items.push(i);
    }
    (stored == (1 << (bytes / 32)) - 1 && g.steps[to.i].read(MEM) == Some(memory)).then_some(items)
}

// A struct of nested vectors can have fewer than five direct fields,
// but exceed the four-element homogeneous aggregate limit. Check that
// all the storage is accounted for by tightly packed single-precision
// scalars or independently recognized HFAs, including field offsets.
fn indirect_bytes(m: &Model<'_>, ty: i32) -> Option<i64> {
    let info = m.info(ty as u32)?;
    if let Some(n) = crate::layout::indirect_size(m, info) {
        return Some(i64::from(n));
    }
    let size = crate::layout::width(m, info)?;
    if info.kind != 0x11
        || !(32..=224).contains(&size)
        || !crate::layout::complete_value(m, info, size)
    {
        return None;
    }
    let mut offset = 16;
    for f in crate::layout::fields(m, ty)?
        .iter()
        .filter(|f| !f.is_static)
    {
        let t = m.info(f.ty as u32)?;
        let lanes = match t.kind {
            12 => 1,
            0x11 => {
                let (32, n) = m.hfa(f.ty)? else {
                    return None;
                };
                i64::from(n)
            }
            _ => return None,
        };
        if t.by_ref || f.offset != offset || f.width != 4 * lanes {
            return None;
        }
        offset += f.width;
    }
    (offset == size + 16).then_some(size)
}

// A by-value enum uses one integer register when its backing storage
// and register assignment are both known. This proves only that the
// call cannot read a frame copy through the outgoing argument window.
// Keep the general stack slot and borrow analyses independent.
fn independent(s: &crate::graph::Step, m: &Model<'_>, a: &Analysis) -> bool {
    if borrow::register_only(s, m, a) {
        return true;
    }
    let Flow::Call(t) = s.ins.flow else {
        return false;
    };
    if m.helpers.contains_key(&t) || a.specialized.contains_key(&s.ins.pc) {
        return false;
    }
    let Some(id) = m.unique(t) else { return false };
    let f = &m.md.methods[id];
    let scalar = |idx: i32| {
        m.info(idx as u32).is_some_and(|ty| {
            !ty.by_ref
                && (matches!(ty.kind, 1..=14 | 0x1c)
                    || crate::infer::enum_storage(m, idx).is_some()
                    || crate::infer::reference(m, ty) && crate::layout::closed_element(m, ty))
        })
    };
    crate::specialize::register_call(m, f)
        && scalar(f.return_type)
        && f.parameters.iter().all(|p| scalar(p.type_index))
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
        let mut offsets = HashSet::new();
        let mut pending = vec![];
        for &[(from, src), (to, dst)] in self.arguments.as_chunks::<2>().0 {
            if src < sp || dst < sp || (src != dst && (src | dst) & 7 != 0) {
                return None;
            }
            if from.n != 8 || to.n >= 8 {
                return None;
            }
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
            // The returned value of the consumer is emitted normally. Exclude
            // a second hidden result area and all pointer or by-ref returns.
            if result.by_ref
                || !(matches!(result.kind, 1..=14 | 0x1c)
                    || crate::infer::reference(m, result)
                        && crate::layout::closed_element(m, result))
            {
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
                || producer
                    .written(0)
                    .is_some_and(|id| g.uses[id as usize] != 0)
            {
                return None;
            }
            let bytes = indirect_bytes(m, ty)?;
            let pair = transfer(g, p, (from, src), (to, dst), bytes)?;
            if src == dst {
                // No other frame access may observe even a single byte,
                // including a pair crossing into the buffer from below.
                if self
                    .slots
                    .range(src.saturating_sub(15)..src.checked_add(bytes)?)
                    .any(|(_, slot)| slot.end > src)
                {
                    return None;
                }
            } else {
                for base in [src, dst] {
                    offsets.extend((0..bytes).step_by(16).map(|offset| base + offset));
                }
            }
            let id = consumer.read(r)?;
            pending.push((producer.ins.pc, consumer.ins.pc, r, id, ty));
            transfers.extend(pair);
        }
        if self
            .unbounded
            .iter()
            .any(|i| !calls.contains(i) && !independent(&g.steps[*i], m, a))
        {
            return None;
        }
        // Every access to any part of either buffer must be a proved
        // transfer, including later reuse by another pair of calls.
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
        check_size(words, 32, change)
    }
    fn check_size(words: &[u32], bytes: i64, change: impl FnOnce(&mut Graph, &mut Plan)) -> bool {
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
        transfer(&g, &p, from, to, bytes).is_some()
    }
    #[test]
    fn same_buffer_must_survive_to_the_by_value_call() {
        let sequence = [
            0xd10103ff, // sub sp,sp,#64
            0x910033e8, // add x8,sp,#12
            0x94000100, // producer
            0x910033e1, // add x1,sp,#12
            0xaa1303e0, // receiver
            0x94000100, // consumer
            0x910103ff, // add sp,sp,#64
            0xd65f03c0,
        ];
        assert!(check_size(&sequence, 52, |_, _| {}));
        assert!(!check_size(&sequence, 56, |_, _| {})); // runs into caller frame
        assert!(!check_size(&sequence, 16, |_, _| {})); // direct result
        for (n, word) in [
            (3, 0x910043e1), // interior address
            (4, 0xf9000be3), // overwrites a result word
            (4, 0xf9400be3), // reads a result word
            (3, 0x94000012), // intervening call
        ] {
            let mut changed = sequence;
            changed[n] = word;
            assert!(!check_size(&changed, 52, |_, _| {}), "{word:x}");
        }
        assert!(!check_size(&sequence, 52, |g, _| g.steps[5]
            .inputs
            .retain(|&(r, _)| r != MEM)));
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

    const WIDE: [u32; 11] = [
        0xd10203ff, // sub sp,sp,#128
        0x910103e8, // add x8,sp,#64
        0x94000100, // producer
        0xad4207e0, // ldp q0,q1,[sp,#64]
        0x910003e1, // mov x1,sp
        0xad0007e0, // stp q0,q1,[sp]
        0xad430be0, // ldp q0,q2,[sp,#96]
        0xad010be0, // stp q0,q2,[sp,#32]
        0x94000100, // consumer
        0x910203ff, // add sp,sp,#128
        0xd65f03c0,
    ];
    #[test]
    fn complete_wide_copy_proves_each_lane_and_each_memory_version() {
        assert!(check_size(&WIDE, 64, |_, _| {}));
        let mut reordered = WIDE;
        reordered.swap(3, 6);
        reordered.swap(5, 7);
        assert!(check_size(&reordered, 64, |_, _| {}));
        for size in [0, 16, 32, 48, 96, 256] {
            assert!(!check_size(&WIDE, size, |_, _| {}));
        }
        for (i, word) in [
            (1, 0x910083e8), // source overlaps destination
            (5, 0xad0107e0), // both stores target second half
            (6, 0xad420be0), // load first half twice
            (7, 0xad0103e2), // swapped lanes
            (7, 0xf90003e2), // narrow store
            (7, 0xad010be2), // same register twice
            (7, 0x94000100), // intervening call
        ] {
            let mut changed = WIDE;
            changed[i] = word;
            assert!(!check_size(&changed, 64, |_, _| {}), "{word:x}");
        }
        for i in [3, 5, 6, 7, 8] {
            assert!(!check_size(&WIDE, 64, |g, _| g.steps[i]
                .inputs
                .retain(|&(r, _)| r != MEM)));
        }
        assert!(!check_size(&WIDE, 64, |g, _| {
            let id = g.steps[6].written(34).unwrap();
            g.uses[id as usize] += 1;
        }));
    }

    #[test]
    fn only_static_page_loads_can_interleave_frame_copy() {
        let insert = |commands: &[u32]| {
            let mut words = WIDE.to_vec();
            words.splice(6..6, commands.iter().copied());
            check_size(&words, 64, |_, _| {})
        };
        let page = 0x90000008; // adrp x8
        let load = 0xf9400108; // ldr x8,[x8]
        assert!(insert(&[page, load]));
        assert!(!insert(&[load]));
        assert!(!insert(&[page, 0x910003e8, load])); // x8 changed to sp
        assert!(!insert(&[page, 0xf94003e8])); // load directly from sp
        assert!(!insert(&[page, 0xf9000101])); // store into page
        assert!(!insert(&[page, 0xf8408509])); // post index
    }
}
