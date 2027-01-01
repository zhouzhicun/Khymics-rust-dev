//! Trace an indirect result through a chain of private stack copies. An
//! instance receiver borrows the last location, a by-value argument consumes
//! it. Keep the original call (including any exceptions) at its own PC.
use super::*;
use crate::arm64::Op;
use crate::graph::Step;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
struct Region {
    start: i64,
    bytes: i64,
    ty: i32,
}
impl Region {
    fn overlaps(self, start: i64, end: i64) -> bool {
        self.start < end && start < self.start + self.bytes
    }
    fn fits(self, floor: i64) -> bool {
        self.start >= floor && self.start <= -self.bytes && self.start % 4 == 0
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Role {
    Return,
    Receiver,
    Value(Reg),
}

fn role(m: &Model<'_>, s: &Step, r: Reg, start: i64) -> Option<(Region, Role)> {
    let Flow::Call(t) = s.ins.flow else {
        return None;
    };
    let id = m.unique(t)?;
    let f = &m.md.methods[id];
    let d = m.typedef(f.declaring_type);
    if m.helpers.contains_key(&t)
        || m.addresses[id] != Some(t)
        || f.flags & 0x2407 != 6
        || f.generic_container != -1
        || d.generic_container != -1
        || f.name.starts_with('.')
        || m.info(f.return_type as u32)?.by_ref
    {
        return None;
    }
    let (ty, role) = if r == 8 {
        (f.return_type, Role::Return)
    } else {
        let (_, receiver, ty) = m.abi_inputs(f).find(|&(slot, _, _)| slot == r)?;
        s.read(r)?;
        (
            ty,
            if receiver {
                Role::Receiver
            } else {
                Role::Value(r)
            },
        )
    };
    let t = m.info(ty as u32)?;
    let def = m.typedef(t.definition?);
    if t.kind != 0x11
        || t.by_ref
        || def.flags & 7 != 1
        || def.generic_container != -1
        || def.declaring_type != -1
    {
        return None;
    }
    let bytes = i64::from(crate::layout::indirect_size(m, t)?);
    if bytes % 4 != 0 || crate::layout::reference_offset(m, ty, bytes)?.is_some() {
        return None;
    }
    Some((
        Region {
            start,
            bytes,
            ty: def.byval_type,
        },
        role,
    ))
}

// The existing outgoing-stack query conservatively returns unknown for an
// indirect argument or an HFA overflow. Bound the one supported spill
// (a final HFA), and reserve a GPR for the hidden MethodInfo pointer.
pub(super) fn window(m: &Model<'_>, s: &Step, a: &Analysis) -> Option<i64> {
    if borrow::register_only(s, m, a) {
        return Some(0);
    }
    let Flow::Call(t) = s.ins.flow else {
        return None;
    };
    let f = &m.md.methods[m.unique(t)?];
    if m.helpers.contains_key(&t)
        || a.specialized.contains_key(&s.ins.pc)
        || f.generic_container != -1
        || m.typedef(f.declaring_type).generic_container != -1
        || m.param_mask(f) & (1 << 7) != 0
    {
        return None;
    }
    let mut bytes = 0;
    for (r, receiver, ty) in m.abi_inputs(f) {
        if receiver {
            continue;
        }
        if bytes != 0 {
            return None;
        }
        let info = m.info(ty as u32)?;
        if info.by_ref {
            return None;
        }
        if r >= 64 {
            let (w, n) = m.hfa(ty)?;
            bytes = (i64::from(w / 8) * i64::from(n) + 7) & !7;
        } else if !(matches!(info.kind, 2..=14 | 0x1c)
            || crate::infer::reference(m, info) && crate::layout::closed_element(m, info)
            || crate::infer::enum_storage(m, ty).is_some()
            || m.hfa(ty).is_some()
            || m.pair_size(ty).is_some()
            || crate::layout::indirect_size(m, info).is_some())
        {
            return None;
        }
    }
    Some(bytes)
}

// Prove a bitwise copy, including mixed Q/W tails. Non-stack instructions
// can be interleaved but the entire packet must be in one basic block.
// Every loaded SSA value has exactly one store and the same byte position.
type Transfer = (Region, usize, Vec<(u64, usize)>);
fn packet(g: &Graph, p: &Plan, start: usize, end: usize, src: Region) -> Option<Transfer> {
    let mut dest = None;
    let mut loaded = HashMap::new();
    let mut transferred = Vec::new();
    let mut coverage = 0u64;
    if !(20..=252).contains(&src.bytes) || src.bytes % 4 != 0 {
        return None;
    }
    let full = (1u64 << (src.bytes / 4)) - 1;
    for i in start..end.min(start + 40) {
        let s = &g.steps[i];
        let ins = &s.ins;
        if ins.flow != Flow::Next
            || s.written(SP).is_some()
            || matches!(ins.op, Op::Atomic | Op::Opaque)
        {
            return None;
        }
        let Some(&off) = p.get(&ins.pc) else { continue };
        let mem = ins.memory.as_ref()?;
        if mem.writeback || mem.post_index || mem.index.is_some() {
            return None;
        }
        let (width, count) = layout(ins)?;
        for n in 0..count {
            let name = &ins.operands[n];
            let view = *name.as_bytes().first()?;
            let r = reg(name)?;
            let addr = off + n as i64 * width;
            if p.action(ins.pc, n) != Action::Keep
                || !matches!(
                    (view, width),
                    (b'q', 16) | (b'w' | b's', 4) | (b'x' | b'd', 8)
                )
            {
                return None;
            }
            if ins.op == Op::Load {
                let byte = addr - src.start;
                let id = s.written(r)?;
                if byte < 0 || byte + width > src.bytes || byte % 4 != 0 || g.uses[id as usize] != 1
                {
                    return None;
                }
                let mask = ((1u64 << (width / 4)) - 1) << (byte / 4);
                if coverage & mask != 0 || loaded.insert(id, (view, width, byte)).is_some() {
                    return None;
                }
                coverage |= mask;
            } else if ins.op == Op::Store {
                let (v, len, byte) = loaded.remove(&s.read(r)?)?;
                let to = Region {
                    start: addr - byte,
                    ..src
                };
                if v != view
                    || len != width
                    || src.overlaps(to.start, to.start + to.bytes)
                    || dest.replace(to).is_some_and(|old| old != to)
                {
                    return None;
                }
            } else {
                return None;
            }
            transferred.push((ins.pc, n));
        }
        if coverage == full && loaded.is_empty() {
            return Some((dest?, i, transferred));
        }
    }
    None
}

type StateMap = HashMap<Region, usize>;
fn enter(g: &Graph, exits: &[StateMap], block: usize) -> Option<StateMap> {
    let pred = &g.blocks[block].preds;
    // A loop header and any unprocessed predecessor kill all facts.
    // No definition from a previous iteration reaches this entry.
    if block == 0 || pred.iter().any(|&b| b >= block) {
        return Some(HashMap::new());
    }
    let (&first, rest) = pred.split_first()?;
    let mut state = exits.get(first)?.clone();
    for &parent in rest {
        let known = exits.get(parent)?;
        state.retain(|r, k| known.get(r) == Some(k));
    }
    Some(state)
}

#[derive(Default)]
struct Proof {
    bindings: Vec<(usize, Role, usize)>,
    transfers: HashSet<(u64, usize)>,
    regions: HashSet<Region>,
    types: Vec<i32>,
}

impl Scan {
    pub(super) fn staged(
        &mut self,
        g: &Graph,
        m: &Model<'_>,
        a: &Analysis,
        p: &mut Plan,
    ) -> Option<()> {
        if !(2..=64).contains(&self.arguments.len())
            || g.steps.len() > 2048
            || g.blocks.len() > 256
            || !self.arguments.iter().any(|(s, _)| s.n == 8)
            || !p.returned_copies.is_empty()
            || !self.pointer_slots.is_empty()
            || self.outgoing_end.is_some()
        {
            return None;
        }
        let sp = self.call_sp?;
        if self.pops.iter().any(|(site, _)| {
            !terminal(g, site.block)
                || g.steps[site.i + 1..g.blocks[site.block].ops.end]
                    .iter()
                    .any(|s| matches!(s.ins.flow, Flow::Call(_) | Flow::CallIndirect))
        }) || g
            .steps
            .iter()
            .any(|s| matches!(s.ins.op, Op::Atomic | Op::Opaque))
        {
            return None;
        }
        let mut floor = sp;
        let mut spills = Vec::new();
        for &i in &self.unbounded {
            let width = window(m, &g.steps[i], a)?;
            if width > 0 {
                spills.push(i);
            }
            floor = floor.max(sp.checked_add(width)?);
        }
        let mut external = Vec::new();
        let mut calls = BTreeMap::<usize, Vec<_>>::new();
        for &(site, start) in &self.arguments {
            let s = &g.steps[site.i];
            let pc = s.ins.pc;
            if a.specialized.contains_key(&pc)
                || a.indirect_values.contains_key(&pc)
                || a.buffered_delegates.contains_key(&pc)
                || p.action(pc, site.n) != Action::Keep
            {
                return None;
            }
            // A known libm output pointer can only write the declared
            // scalar. Keep the call and its memory traffic unless disjoint.
            if let Flow::Call(t) = s.ins.flow
                && let Some(h) = m.helpers.get(&t)
                && let Some(math) = h.math
                && site.n < usize::from(h.args)
                && matches!(
                    math.op,
                    crate::helpers::libm::Operation::Split
                        | crate::helpers::libm::Operation::SinCos
                )
            {
                let end = start.checked_add(if math.single { 4 } else { 8 })?;
                if start < sp || end > 0 {
                    return None;
                }
                external.push((start, end));
                continue;
            }
            let (r, kind) = role(m, s, site.n as Reg, start)?;
            let args = calls.entry(site.i).or_default();
            if !r.fits(floor)
                || args
                    .iter()
                    .any(|(v, _): &(Region, Role)| v.overlaps(start, start + r.bytes))
                || kind == Role::Return
                    && s.outputs
                        .iter()
                        .any(|&(r, id)| r != crate::graph::MEM && g.uses[id as usize] != 0)
            {
                return None;
            }
            args.push((r, kind));
        }
        let mut proof = Proof::default();
        let mut exits = Vec::new();
        for (bi, block) in g.blocks.iter().enumerate() {
            let mut state = enter(g, &exits, bi)?;
            let mut i = block.ops.start;
            while i < block.ops.end {
                let s = &g.steps[i];
                if let Some(bindings) = calls.get(&i) {
                    for &(area, kind) in bindings {
                        let local = match kind {
                            Role::Return => {
                                let k = p.locals + proof.types.len();
                                proof.types.push(area.ty);
                                state.retain(|r, _| {
                                    !r.overlaps(area.start, area.start + area.bytes)
                                });
                                state.insert(area, k);
                                k
                            }
                            Role::Receiver => *state.get(&area)?,
                            Role::Value(_) => state.remove(&area)?,
                        };
                        proof.regions.insert(area);
                        proof.bindings.push((i, kind, local));
                    }
                } else if let Some(&start) = p.get(&s.ins.pc) {
                    let (width, count) = layout(&s.ins)?;
                    if let Some(&src) = state
                        .keys()
                        .find(|r| r.overlaps(start, start + width * count as i64))
                    {
                        let (dst, end, actions) = packet(g, p, i, block.ops.end, src)?;
                        if !dst.fits(floor) {
                            return None;
                        }
                        let local = state.remove(&src)?;
                        state.retain(|r, _| !r.overlaps(dst.start, dst.start + dst.bytes));
                        state.insert(dst, local);
                        proof.transfers.extend(actions);
                        proof.regions.insert(dst);
                        i = end;
                    }
                }
                i += 1;
            }
            exits.push(state);
        }
        if proof.types.is_empty()
            || (p.locals..p.locals + proof.types.len()).any(|k| {
                !proof
                    .bindings
                    .iter()
                    .any(|&(_, role, id)| k == id && role != Role::Return)
            })
            || external
                .iter()
                .any(|&(a, b)| proof.regions.iter().any(|r| r.overlaps(a, b)))
        {
            return None;
        }
        // Account for every other access to the bytes, including narrow
        // aliases from unrelated blocks. Allow only unobserved zero stores
        // from prologue initialization, before the first producer.
        let first = *calls.keys().next()?;
        let zeros = g.steps[..first]
            .iter()
            .filter_map(|s| {
                let w = s.ins.word;
                (w & !31 == 0x6f00e400)
                    .then(|| s.written(crate::graph::V0 + (w & 31) as Reg))
                    .flatten()
            })
            .collect::<HashSet<_>>();
        let mut blocked = Vec::new();
        for (&off, slot) in &self.slots {
            if !proof.regions.iter().any(|r| r.overlaps(off, slot.end)) {
                continue;
            }
            if slot.blocked {
                return None;
            }
            for site in &slot.sites {
                let step = &g.steps[site.i];
                let key = (step.ins.pc, site.n);
                if proof.transfers.contains(&key) {
                    continue;
                }
                let zero = matches!(step.ins.operands[site.n].as_str(), "wzr" | "xzr")
                    || slot.view == b'q' && zeros.contains(&step.read(site.reg(g)?)?);
                if site.i >= first
                    || site.load(g)
                    || !zero
                    || p.action(key.0, key.1) != Action::Keep
                    || !proof
                        .regions
                        .iter()
                        .any(|r| r.start <= off && r.start + r.bytes >= slot.end)
                {
                    return None;
                }
                proof.transfers.insert(key);
            }
            blocked.push(off);
        }
        for off in blocked {
            self.slots.get_mut(&off).unwrap().blocked = true;
        }
        for key in proof.transfers {
            p.actions.insert(key, Action::Drop);
        }
        for ty in proof.types {
            p.typed.insert(p.locals, ty);
            p.locals += 1;
        }
        for (i, kind, k) in proof.bindings {
            let step = &g.steps[i];
            let pc = step.ins.pc;
            let r = match kind {
                Role::Return => {
                    p.returned_copies.insert(pc, k);
                    8
                }
                Role::Receiver => {
                    p.actions.insert((pc, 0), Action::Borrow(k));
                    0
                }
                Role::Value(r) => {
                    p.copied_args.insert((pc, r), k);
                    r
                }
            };
            if let Some(id) = step.read(r)
                && g.uses[id as usize] == 1
                && self.addresses.contains_key(&id)
            {
                self.live.remove(&id);
            }
        }
        if let [i] = spills.as_slice()
            && external.is_empty()
        {
            self.hfa_snapshot(g, m, p, *i);
        }
        Some(())
    }
}

// A final floating aggregate may spill even when integer registers remain.
// Once the frame has been proven private, capture each scalar at its store.
// Use typed locals so intervening argument evaluation cannot repeat a read.
impl Scan {
    fn hfa_snapshot(&mut self, g: &Graph, m: &Model<'_>, p: &mut Plan, i: usize) -> Option<()> {
        let s = &g.steps[i];
        let Flow::Call(t) = s.ins.flow else {
            return None;
        };
        let f = &m.md.methods[m.unique(t)?];
        let index = f.parameters.len().checked_sub(1)?;
        let (u8::MAX, false, ty) = m.abi_inputs(f).last()? else {
            return None;
        };
        let (bits, n) = m.hfa(ty)?;
        let info = m.info(ty as u32)?;
        if info.kind != 0x11 || p.arguments.contains_key(&(s.ins.pc, index)) {
            return None;
        }
        let names = m.writable_hfa_members(ty, true)?;
        let step = i64::from(bits / 8);
        let (view, kind) = match bits {
            32 => (b's', 12),
            64 => (b'd', 13),
            _ => return None,
        };
        let fields = crate::layout::fields(m, ty)?;
        let block = g.blocks.partition_point(|b| b.ops.end <= i);
        let mut assignments = Vec::new();
        let mut captures = Vec::new();
        let base = self.call_sp?;
        for lane in 0..n {
            let offset = i64::from(lane) * step;
            let site = outgoing::producer(g, block, i, offset, step)?;
            let start = base + offset;
            let slot = self.slots.get(&start)?;
            let store = &g.steps[site.i];
            let r = site.reg(g)?;
            let id = store.read(r)?;
            if slot.sites.len() != 1
                || slot.blocked
                || slot.view != view
                || slot.end != start + step
                || p.action(store.ins.pc, site.n) != Action::Keep
            {
                return None;
            }
            // Only an exact scalar producer is safe to assign numerically.
            // A Q-lane, an integer bit pattern or a raw load is not proof.
            let def = g.steps[g.blocks[block].ops.start..site.i]
                .iter()
                .rev()
                .take(64)
                .find(|s| s.written(r) == Some(id))?;
            if def.ins.operands.first()?.as_bytes().first() != Some(&view)
                || !matches!(
                    def.ins.mnemonic.as_str(),
                    "fmul"
                        | "fadd"
                        | "fsub"
                        | "fdiv"
                        | "fneg"
                        | "fabs"
                        | "fsqrt"
                        | "fmadd"
                        | "fmsub"
                )
            {
                return None;
            }
            let field = fields
                .iter()
                .find(|v| !v.is_static && v.offset == 16 + offset && v.width == step)?;
            if m.info(field.ty as u32)?.kind != kind {
                return None;
            }
            let local = p.locals + lane as usize;
            captures.push((start, (store.ins.pc, site.n), local, field.ty));
            assignments.push(format!("{} = __stack{local}", names.get(lane as usize)?));
        }
        for (start, site, k, ty) in captures {
            self.slots.get_mut(&start).unwrap().blocked = true;
            p.actions.insert(site, Action::SaveScalar(k));
            p.typed.insert(k, ty);
            p.locals += 1;
        }
        p.arguments.insert(
            (s.ins.pc, index),
            format!("new {} {{ {} }}", m.ty(ty), assignments.join(", ")),
        );
        Some(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    // Private 36-byte record moved as two Q lanes plus one trailing W.
    const MIXED: [u32; 9] = [
        0xd10243ff, // sub sp,sp,#144
        0x3cc083e0, // ldur q0,[sp,#8]
        0x3cc183e1, // ldur q1,[sp,#24]
        0xb9402be8, // ldr w8,[sp,#40]
        0xd503201f, // nop
        0xad0187e0, // stp q0,q1,[sp,#48]
        0xb90053e8, // str w8,[sp,#80]
        0x910243ff, // add sp,sp,#144
        0xd65f03c0,
    ];

    fn graph(words: &[u32]) -> Graph {
        let code = words
            .iter()
            .flat_map(|n| n.to_le_bytes())
            .collect::<Vec<_>>();
        Graph::build(0x1000, &code, |_| 0, 0).unwrap()
    }

    fn check(words: &[u32], edit: impl FnOnce(&mut Graph, &mut Plan)) -> Option<Transfer> {
        let mut g = graph(words);
        let mut p = Plan::new(&g, |_| Some(0));
        // Only the memory map is relevant here. No pre-existing promotions.
        p.actions.clear();
        edit(&mut g, &mut p);
        packet(
            &g,
            &p,
            1,
            g.blocks[0].ops.end,
            Region {
                start: -136,
                bytes: 36,
                ty: 1,
            },
        )
    }

    #[test]
    fn mixed_tail_is_covered_once_at_the_correct_position() {
        let (dst, end, ops) = check(&MIXED, |_, _| {}).unwrap();
        assert_eq!(
            dst,
            Region {
                start: -96,
                bytes: 36,
                ty: 1
            }
        );
        assert_eq!((end, ops.len()), (6, 6));
        let mut reordered = MIXED;
        reordered.swap(1, 3);
        reordered.swap(5, 6);
        assert_eq!(check(&reordered, |_, _| {}).unwrap().0, dst);
    }

    #[test]
    fn incomplete_or_aliased_packets_are_not_promoted() {
        for (at, word) in [
            (1, 0x3cc183e0), // q0 overlaps q1
            (3, 0xb94027e8), // trailing load overlaps second Q
            (4, 0x94000050), // intervening call
            (4, 0xb9002bff), // partial clobber
            (5, 0xad0183e1), // reversed lanes
            (5, 0xad0087e0), // destination overlaps source
            (6, 0xb90057e8), // misplaced tail
            (6, 0xd503201f), // no tail
        ] {
            let mut words = MIXED;
            words[at] = word;
            assert!(check(&words, |_, _| {}).is_none(), "{at}: {word:x}");
        }
        assert!(
            check(&MIXED, |g, _| {
                let id = g.steps[1].written(crate::graph::V0).unwrap();
                g.uses[id as usize] += 1;
            })
            .is_none()
        );
        assert!(
            check(&MIXED, |g, p| {
                p.actions.insert((g.steps[5].ins.pc, 1), Action::Drop);
            })
            .is_none()
        );
    }

    #[test]
    fn joins_keep_only_the_same_origin_and_backedges_kill_it() {
        let g = graph(&[0xb4000060, 0xd503201f, 0x14000002, 0xd503201f, 0xd65f03c0]);
        assert_eq!(g.blocks.len(), 4);
        let r = Region {
            start: -96,
            bytes: 36,
            ty: 7,
        };
        let facts = StateMap::from([(r, 3)]);
        let mut exits = vec![facts.clone(); 3];
        assert_eq!(enter(&g, &exits, 3), Some(facts.clone()));
        exits[1].insert(r, 4);
        assert!(enter(&g, &exits, 3).unwrap().is_empty());
        exits[1] = StateMap::from([(Region { ty: 8, ..r }, 3)]);
        assert!(enter(&g, &exits, 3).unwrap().is_empty());
        exits[1].clear();
        assert!(enter(&g, &exits, 3).unwrap().is_empty());
        let mut cyclic = g;
        cyclic.blocks[3].preds.push(3);
        exits[1] = facts;
        assert!(enter(&cyclic, &exits, 3).unwrap().is_empty());
    }

    #[test]
    fn spill_window_and_half_open_regions() {
        let r = Region {
            start: -96,
            bytes: 36,
            ty: 1,
        };
        assert!(r.fits(-96));
        assert!(!r.fits(-92));
        assert!(!Region { start: -94, ..r }.fits(-144));
        assert!(!Region { start: -32, ..r }.fits(-144));
        assert!(!r.overlaps(-112, -96));
        assert!(!r.overlaps(-60, -56));
        assert!(r.overlaps(-61, -60));
        assert!(r.overlaps(-104, -92));
    }
}
