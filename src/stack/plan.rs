mod borrow;
mod boxing;
mod call_memory;
mod closed;
mod constructor;
mod dynamic;
mod footprint;
mod forward;
mod incoming;
mod locals;
mod math;
mod outgoing;
mod packets;
mod receivers;
mod record;
mod results;
mod staged;
pub(crate) use record::RecordOp;
#[cfg(test)]
mod tests_unwind;
mod unwind;
mod views;
mod wrapped;
use super::{Effect, State, layout, walk};
use crate::arm64::{Flow, register_bits};
use crate::graph::{Graph, Id, Reg, SP, reg};
use crate::{infer::Analysis, model::Model};
use std::collections::{BTreeMap, HashMap, HashSet, VecDeque};

#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub(crate) enum Action {
    #[default]
    Keep,
    Drop,
    Borrow(usize),
    Save(usize),
    SaveWord(usize),
    BoxInput(&'static str),
    SaveScalar(usize),
    BoxPart(usize, usize),
    MathCall,
    MathLoad {
        pc: u64,
        role: &'static str,
    },
    Load(usize),
    Result {
        local: usize,
        field: u32,
        null_test: bool,
    },
    Argument {
        call: u64,
        parameter: u8,
        kind: u8,
        private: bool,
    },
}

pub(crate) enum BoxValue {
    Parameter(String),
    Snapshot(Id, i32),
}

#[derive(Default)]
pub(crate) struct Plan {
    slots: HashMap<u64, i64>,
    pub(crate) scalar_input: Option<Id>,
    pub(crate) record: Option<HashMap<usize, RecordOp>>,
    pub(crate) captures: HashMap<usize, Option<(usize, Id, i64)>>,
    pub(crate) box_fields: HashMap<usize, Vec<String>>,
    pub(crate) box_joins: HashMap<u64, u64>,
    pub(crate) boxed_arguments: HashMap<u64, BoxValue>,
    pub(crate) boxed_types: HashMap<Id, i32>,
    pub(crate) boxed_loads: Vec<Id>,
    pub(crate) incoming: HashMap<Id, String>,
    pub(crate) arguments: HashMap<(u64, usize), String>,
    actions: HashMap<(u64, usize), Action>,
    silent: HashSet<Id>,
    locals: usize,
    pub(crate) returned_copies: HashMap<u64, usize>,
    pub(crate) copied_args: HashMap<(u64, Reg), usize>,
    pub(crate) typed: HashMap<usize, i32>,
    pub(crate) scalar_slots: HashMap<usize, &'static str>,
    pub(crate) retired_links: Vec<Id>,
    pub(crate) reference_loads: HashSet<Id>,
    pub(crate) borrowed_loads: HashMap<Id, i32>,
}
impl Plan {
    pub(crate) fn word_locals(&self) -> HashSet<usize> {
        self.actions
            .values()
            .filter_map(|a| match a {
                Action::SaveWord(k) => Some(*k),
                _ => None,
            })
            .collect()
    }
    pub(crate) fn get(&self, pc: &u64) -> Option<&i64> {
        self.slots.get(pc)
    }
    pub(crate) fn action(&self, pc: u64, element: usize) -> Action {
        self.actions
            .get(&(pc, element))
            .copied()
            .unwrap_or_default()
    }
    pub(crate) fn silent(&self, id: Id) -> bool {
        self.silent.contains(&id)
    }
    pub(crate) fn locals(&self) -> usize {
        self.locals
    }

    /// The callback bounds outgoing stack arguments in bytes, starting at
    /// the caller's current SP. Unknown signatures include indirect calls.
    #[cfg(test)]
    pub(crate) fn new(g: &Graph, outgoing: impl Fn(u64) -> Option<u64>) -> Self {
        Self::build(g, outgoing, None)
    }
    pub(crate) fn build(
        g: &Graph,
        outgoing: impl Fn(u64) -> Option<u64>,
        managed: Option<(&Model<'_>, &Analysis)>,
    ) -> Self {
        Self::build_with_facts(g, outgoing, managed, None)
    }
    pub(crate) fn build_with_facts(
        g: &Graph,
        outgoing: impl Fn(u64) -> Option<u64>,
        managed: Option<(&Model<'_>, &Analysis)>,
        facts: Option<&crate::usage::Facts>,
    ) -> Self {
        Self::for_method(g, outgoing, managed, facts, None)
    }
    pub(crate) fn for_method(
        g: &Graph,
        outgoing: impl Fn(u64) -> Option<u64>,
        managed: Option<(&Model<'_>, &Analysis)>,
        facts: Option<&crate::usage::Facts>,
        id: Option<usize>,
    ) -> Self {
        let mut plan = Self::default();
        let mut scan = Scan::default();
        walk(g, |block, i, state, e| {
            if let Some(slot) = e.local {
                plan.slots.insert(g.steps[i].ins.pc, slot);
            }
            scan.observe(
                g,
                Site { block, i, n: 0 },
                state,
                e,
                &outgoing,
                managed.map(|(m, _)| m),
            );
        });
        scan.finish(g, &mut plan, managed, facts, id);
        plan
    }
}

#[derive(Clone, Copy)]
struct Site {
    block: usize,
    i: usize,
    n: usize,
}
impl Site {
    fn reg(self, g: &Graph) -> Option<Reg> {
        reg(&g.steps[self.i].ins.operands[self.n])
    }
    fn unread_link_save(self, g: &Graph) -> bool {
        let store = &g.steps[self.i];
        let block = &g.blocks[self.block];
        // Graph only removes a direct call's fallthrough after proving it
        // cannot return. A call at the end of a truncated range has an edge.
        block.edges.is_empty()
            && matches!(g.steps[block.ops.end - 1].ins.flow, Flow::Call(_))
            && !self.load(g)
            && self.reg(g) == Some(30)
            && store.read(30) == Some(30)
            && store.ins.operands[self.n] == "x30"
            && store.ins.memory.as_ref().is_some_and(|m| m.base == "sp")
    }

    fn borrowed(self, g: &Graph) -> bool {
        matches!(g.steps[self.i].ins.flow, Flow::Call(_) | Flow::CallIndirect)
    }
    fn load(self, g: &Graph) -> bool {
        g.steps[self.i].ins.mnemonic.starts_with("ld")
    }
}
struct Slot {
    end: i64,
    view: u8,
    blocked: bool,
    sites: Vec<Site>,
}

#[derive(Default)]
struct Scan {
    slots: BTreeMap<i64, Slot>,
    // Pure frame address definitions and their input IDs. A value that also
    // feeds any other computation (including a phi) must stay materialized.
    addresses: HashMap<Id, Id>,
    live: HashSet<Id>,
    invalid: bool,
    indexed: bool,
    unbounded: Vec<usize>,
    arguments: Vec<(Site, i64)>,
    incoming: Vec<(Site, i64, Id)>,
    highest_escape: Option<i64>,
    pointer_slots: Vec<(i64, i64, Site)>,
    outgoing_end: Option<i64>,
    first_call: Option<usize>,
    call_sp: Option<i64>,
    pops: Vec<(Site, i64)>,
    returns: usize,
}

// A single D8..D15 save can leave eight bytes of alignment padding.
// Check both the exact register slot and the LR anchor against the
// unwind information common to all calls, not just the entry prologue.
fn padded_vector_save(
    r: Reg,
    view: u8,
    start: i64,
    link: Option<i64>,
    row: &[Option<i64>; 20],
) -> bool {
    matches!((r, view), (40..=47, b'd'))
        && link.is_some()
        && row[11] == link
        && row[12 + usize::from(r - 40)] == Some(start)
}

// A restored frame can also end in an external direct or indirect tail
// branch. Conditional exits with an in-method successor are not epilogues.
fn terminal(g: &Graph, b: usize) -> bool {
    let block = &g.blocks[b];
    match g.steps[block.ops.end - 1].ins.flow {
        Flow::Return => true,
        Flow::Jump(t) => !g.index.contains_key(&t),
        Flow::JumpIndirect => block.edges.is_empty(),
        _ => false,
    }
}

// X8 may carry an indirect aggregate result even when absent from the
// ordinary argument mask. Only exclude it for a proven scalar or void
// result, or a known non-returning runtime helper.
fn direct_result(m: &Model<'_>, target: u64) -> bool {
    if let Some(helper) = m.helpers.get(&target) {
        return helper.noreturn();
    }
    m.unique(target)
        .and_then(|id| m.info(m.md.methods[id].return_type as u32))
        .is_some_and(|t| !t.by_ref && matches!(t.kind, 1..=14 | 0x18 | 0x19 | 0x1c))
}

impl Scan {
    // Resolve an indexed read only for the unwind-slot overlap check. Its
    // original addressing expression, including reads below the current
    // SP, must remain in the lifted program. No forwarding or promotion.
    fn indexed_read(g: &Graph, site: Site, state: &State) -> Option<i64> {
        let step = &g.steps[site.i];
        let ins = &step.ins;
        let mem = ins.memory.as_ref()?;
        if mem.writeback || mem.post_index || !ins.mnemonic.starts_with("ld") {
            return None;
        }
        let (width, 1) = layout(ins)? else {
            return None;
        };
        let start = state.get(&mem.base)?;
        let r = reg(mem.index.as_deref()?)?;
        let id = step.read(r)?;
        let def = g.steps[..site.i]
            .iter()
            .rev()
            .take(64)
            .find(|op| op.written(r) == Some(id))?;
        if !matches!(def.ins.mnemonic.as_str(), "movz" | "movn") {
            return None;
        }
        let mut values = crate::fold::Constants::default();
        // An unshifted MOVZ records bits without requesting a new
        // textual expression. Query the recorded value, not the formatter.
        values.fold(def, r);
        let index = u64::try_from(values.bits(id)?).ok()?;
        let (addr, _) = mem.address(start as u64, index);
        let addr = addr as i64;
        // Keep the range within a small signed displacement. Do not use
        // unsigned wraparound or distant addresses as isolation evidence.
        (addr.abs_diff(start) <= 65536 && addr.checked_add(width)? <= 0).then_some(addr)
    }

    fn observe(
        &mut self,
        g: &Graph,
        site: Site,
        state: &State,
        e: &Effect,
        outgoing: &impl Fn(u64) -> Option<u64>,
        model: Option<&Model<'_>>,
    ) {
        let s = &g.steps[site.i];
        let ins = &s.ins;
        let derived = |r: Reg| r <= SP && state.derived & (1u32 << r) != 0;
        let base = ins.memory.as_ref().and_then(|m| reg(&m.base));
        let call = matches!(ins.flow, Flow::Call(_) | Flow::CallIndirect);
        let Some(sp) = state.offsets[SP as usize] else {
            self.invalid = true;
            return;
        };
        if ins.mnemonic == ".word" || s.written(SP).is_some() && e.assignment.is_none() {
            self.invalid = true;
        }
        if let Some((SP, after)) = e.assignment
            && after > sp
        {
            self.pops.push((site, after));
        }
        if call {
            if self.first_call.is_none() {
                self.first_call = Some(site.i);
                self.call_sp = Some(sp);
            } else if self.call_sp != Some(sp) {
                self.call_sp = None;
            }
            let size = if let Flow::Call(t) = ins.flow {
                outgoing(t)
            } else {
                None
            };
            match size {
                None => self.unbounded.push(site.i),
                Some(0) => {}
                Some(size) => {
                    self.outgoing_end = Some(
                        sp.saturating_add_unsigned(size)
                            .max(self.outgoing_end.unwrap_or(i64::MIN)),
                    )
                }
            }
            // Do not let a dead scratch value in X8 poison the whole
            // frame when unrelated predecessors merge at a scalar call.
            for r in 0..=8 {
                if derived(r) {
                    if r == 8
                        && s.read(r).is_none()
                        && let Flow::Call(target) = ins.flow
                        && model.is_some_and(|m| direct_result(m, target))
                    {
                        continue;
                    }
                    if let Some(offset) = state.offsets[r as usize] {
                        self.arguments.push((
                            Site {
                                n: r as usize,
                                ..site
                            },
                            offset,
                        ));
                        self.highest_escape =
                            Some(offset.max(self.highest_escape.unwrap_or(i64::MIN)));
                    } else {
                        self.invalid = true;
                    }
                }
            }
        }
        let block = &g.blocks[site.block];
        let last = block.ops.end == site.i + 1;
        if last && terminal(g, site.block) {
            self.returns += 1;
            self.invalid |= sp != 0;
        } else if last
            && sp != 0
            && (ins.flow == Flow::JumpIndirect && block.switch.is_none()
                || block.edges.iter().any(|pc| !g.index.contains_key(pc)))
        {
            // An unresolved jump with a live frame may have unseen readers.
            self.invalid = true;
        }
        // A stack address copied to another local still makes application
        // slots observable. Keep the actual store and restrict optimization
        // to the disjoint ABI save area. Any reload or partial alias of this
        // pointer invalidates even that proof (checked after the full walk).
        let mut data_base = false;
        if ins.mnemonic.starts_with("st") {
            for (n, operand) in ins
                .operands
                .iter()
                .take_while(|o| !o.starts_with('['))
                .enumerate()
            {
                let Some(r) = reg(operand).filter(|&r| derived(r)) else {
                    continue;
                };
                data_base = true;
                let Some((dst, ptr)) = e.local.zip(state.offsets[r as usize]) else {
                    self.invalid = true;
                    return;
                };
                if !(sp..0).contains(&ptr) || !matches!(layout(ins), Some((8, _))) {
                    self.invalid = true;
                    return;
                }
                self.pointer_slots
                    .push((dst + 8 * n as i64, ptr, Site { n, ..site }));
            }
        }
        if let Some(mem) = &ins.memory {
            if !self.invalid
                && base.is_some_and(derived)
                && e.address.is_none()
                && !mem.index.as_deref().and_then(reg).is_some_and(derived)
                && let Some(start) = Self::indexed_read(g, site, state)
            {
                self.indexed = true;
                self.access(g, site, start);
                self.slots.get_mut(&start).unwrap().blocked = true;
                return;
            }
            self.invalid |= base.is_some_and(derived) && e.address.is_none()
                || mem.index.as_deref().and_then(reg).is_some_and(derived)
                || e.address.is_some_and(|a| a < 0) && e.local.is_none();
        }
        let pure = e.assignment.is_some()
            && (e.local.is_some()
                || matches!(ins.mnemonic.as_str(), "add" | "sub" | "mov" | "orr"));
        let source = if pure {
            base.or_else(|| ins.operands.get(1).and_then(|o| reg(o)))
        } else {
            None
        };
        if let Some((r, _)) = e.assignment
            && let Some(out) = s.written(r)
            && let Some(input) = source.and_then(|r| s.read(r))
        {
            self.addresses.insert(out, input);
        }
        for &(r, id) in &s.inputs {
            // The synthetic SP input of an unresolved exit records frame
            // balance. It does not pass a stack address to the target.
            if !derived(r) || r == SP && ins.flow == Flow::JumpIndirect {
                continue;
            }
            if !call
                && !data_base
                && !(base == Some(r) && e.address.is_some())
                && !(ins.memory.is_none() && e.assignment.is_some())
            {
                self.invalid = true;
            }
            if !data_base && (source == Some(r) || base == Some(r) && e.local.is_some()) {
                continue;
            }
            if !data_base
                && base == Some(r)
                && let Some(offset) = e.address.filter(|&a| a >= 0)
            {
                // Preserve this address unless every lane is an incoming
                // formal. Decide only after all writes and escapes are known.
                self.incoming.push((site, offset, id));
            } else {
                self.live.insert(id);
            }
        }
        if let Some(start) = e.local {
            self.access(g, site, start);
        }
    }

    fn access(&mut self, g: &Graph, site: Site, start: i64) {
        let ins = &g.steps[site.i].ins;
        let (width, count) = layout(ins).unwrap();
        let duplicate = site.load(g) && count == 2 && site.reg(g) == (Site { n: 1, ..site }).reg(g);
        for (n, name) in ins.operands.iter().take(count).enumerate() {
            let site = Site { n, ..site };
            let Some(place) = crate::semantic::memory::Address::frame(start).lane(width, n) else {
                self.invalid = true;
                return;
            };
            let begin = place.address.offset;
            let end = place.end;
            let view = name.as_bytes()[0];
            let slot = self.slots.entry(begin).or_insert_with(|| Slot {
                end,
                view,
                blocked: false,
                sites: vec![],
            });
            slot.blocked |= slot.end != end
                || slot.view != view
                || duplicate
                || register_bits(name).map(i64::from) != Some(width * 8)
                || site.load(g) && site.reg(g).is_none();
            slot.end = slot.end.max(end);
            slot.sites.push(site);
        }
    }

    fn mark_overlaps(&mut self) {
        // Mark *both* participants, including the smaller contained range.
        let mut high = i64::MIN;
        let mut slots = self.slots.iter_mut().peekable();
        while let Some((&start, slot)) = slots.next() {
            slot.blocked |= start < high
                || slots.peek().is_some_and(|(next, _)| slot.end > **next)
                || self.outgoing_end.is_some_and(|limit| start < limit);
            high = high.max(slot.end);
        }
    }

    fn finish(
        mut self,
        g: &Graph,
        plan: &mut Plan,
        managed: Option<(&Model<'_>, &Analysis)>,
        facts: Option<&crate::usage::Facts>,
        id: Option<usize>,
    ) {
        if self.invalid {
            if let Some((m, _)) = managed {
                dynamic::restores(g, m, plan);
            }
            return;
        }
        if !self.incoming.is_empty() {
            self.incoming_arguments(g, plan, managed.map(|p| p.0).zip(id));
        }
        self.mark_overlaps();
        if self.indexed {
            if self.returns > 0
                && let Some((m, a)) = managed
            {
                self.unwind_saves(g, m, plan, a, facts);
            }
            return;
        }
        if let (Some((m, a)), Some(id), Some(facts)) = (managed, id, facts)
            && !facts.fixed_specs.is_empty()
            && self.closed_constructor(g, plan, m, a, id, facts).is_some()
        {
            return;
        }
        if let Some((m, _)) = managed {
            self.math_outputs(g, plan, m);
        }
        if let (Some((m, a)), Some(id)) = (managed, id)
            && self.constructed_return(g, plan, m, a, id).is_some()
        {
            return;
        }
        if let Some((m, a)) = managed
            && self.value_receivers(g, plan, m, a).is_some()
        {
            self.retire_addresses(g, plan);
            return;
        }
        if let (Some((m, a)), Some(id)) = (managed, id)
            && self.scalar_receiver(g, plan, m, a, id).is_some()
        {
            return;
        }
        if let (Some(id), Some((m, a)), Some(facts)) = (id, managed, facts)
            && self.boxed_argument(g, plan, m, a, id, facts).is_none()
            && (!facts.default_classes.is_empty() || !facts.class_slots.is_empty())
        {
            self.boxed_expressions(g, plan, m, a, id, facts)
                .or_else(|| self.boxed_records(g, plan, m, a, id, facts));
        }
        if !self.slots.is_empty()
            && let Some((m, a)) = managed
        {
            self.outgoing_scalars(g, plan, m, a);
        }
        if self.returns == 0
            && g.blocks.len() == 1
            && self.slots.len() == 2
            && let Some((m, a)) = managed
        {
            self.unwind_saves(g, m, plan, a, facts);
        }
        // Resolve complete register signatures before treating the whole
        // outgoing argument window as a possible reader of the frame.
        if !self.unbounded.is_empty()
            && self.highest_escape.is_none()
            && !self.slots.is_empty()
            && let Some((m, a)) = managed
            && self
                .unbounded
                .iter()
                .all(|&i| borrow::register_only(&g.steps[i], m, a))
        {
            self.unbounded.clear();
        }
        // Even a call whose outgoing arguments fit in registers can return
        // an alias of an input. An unbounded stack argument window could
        // expose the copied pointer itself. Neither permits this rule.
        if !self.pointer_slots.is_empty()
            && (!self.unbounded.is_empty() || self.highest_escape.is_some())
        {
            if let Some((m, a)) = managed {
                self.unwind_saves(g, m, plan, a, facts);
            }
            return;
        }
        for (p, ptr, _) in &self.pointer_slots {
            let Some(slot) = self.slots.get(p) else {
                return;
            };
            self.highest_escape = Some((*ptr).max(self.highest_escape.unwrap_or(i64::MIN)));
            if slot.blocked || slot.sites.iter().any(|s| s.load(g)) {
                // A copied frame pointer can alias application data. Even
                // after the call becomes register-only, retain the separate
                // unwind proof for dead, plain nonvolatile reloads. Never
                // use it to elide stores or promote application slots.
                if let Some((m, _)) = managed
                    && let Some(offsets) = self.frame_offsets(g, m)
                {
                    self.dead_restores(g, plan, &offsets);
                }
                return;
            }
        }
        if let Some((m, a)) = managed {
            self.forwarded(g, m, a, plan);
            self.result_fields(g, m, a, plan);
            self.staged(g, m, a, plan);
        }
        if let Some((m, _)) = managed
            && self.wrapped(g, plan, || self.frame_offsets(g, m)).is_some()
        {
            self.retire_addresses(g, plan);
            return;
        }
        // Keep calls in the same definite-assignment dataflow as local loads.
        // Even an out call may throw before writing to the slot.
        let borrowed = managed.and_then(|(m, a)| self.borrowed(g, m, a, facts));
        if borrowed.is_some() {
            for &(site, start) in &self.arguments {
                self.slots.get_mut(&start).unwrap().sites.push(site);
            }
        }
        let mut candidates = vec![];
        let mut views = None;
        let incoming: HashSet<_> = plan.incoming.keys().copied().collect();
        let collect_views = || {
            views::Views::with_formals(g, managed.map(|(m, _)| m), id, |v| incoming.contains(&v))
        };
        let mut boundary = 0;
        let mut saved = 0u128;
        let frame = std::cell::OnceCell::new();
        let mut link = None;
        let private_only =
            borrowed.is_none() && (!self.unbounded.is_empty() || self.highest_escape.is_some());
        // Both boxing paths verify the actual type width, match every
        // payload lane to a private store and reject overlapping accesses.
        // Once every pointer is such a bounded read, an alignment gap no
        // longer exposes the saves on either side. Verify the stack window
        // independently, including the hidden MethodInfo argument.
        let boxes_only = !plan.boxed_arguments.is_empty()
            && self.pointer_slots.is_empty()
            && self.arguments.len() == plan.boxed_arguments.len()
            && self
                .arguments
                .iter()
                .all(|(s, _)| plan.boxed_arguments.contains_key(&g.steps[s.i].ins.pc))
            && self
                .unbounded
                .iter()
                .all(|&i| managed.is_some_and(|(m, a)| borrow::register_only(&g.steps[i], m, a)));
        for (&start, slot) in self.slots.iter().rev() {
            if slot.blocked {
                continue;
            }
            if let [site] = slot.sites[..] {
                // A cold exception path may allocate its own frame immediately
                // before a known non-returning call. No exit needs this LR.
                if !private_only && site.unread_link_save(g) {
                    plan.actions
                        .insert((g.steps[site.i].ins.pc, site.n), Action::Drop);
                }
                continue;
            }
            if borrowed
                .as_ref()
                .is_some_and(|types| types.contains_key(&start))
            {
                candidates.push((start, slot, false));
                continue;
            }
            let save = self.preserved(g, slot);
            if private_only && boxes_only {
                if save.is_some() {
                    candidates.push((start, slot, true));
                }
                continue;
            }
            if private_only {
                // Only the contiguous ABI save area at the top of the frame
                // can be disjoint from an unknown outgoing argument window.
                // Require a complete LR save in that area as an anchor.
                let Some(r) = save else { break };
                if saved & (1u128 << r) != 0 {
                    break;
                }
                // A solitary LR or D store can occupy the low half of an aligned
                // 16-byte save unit. A real access in the high half (even a
                // one-off store skipped above) precludes treating it as padding.
                if slot.end != boundary {
                    if start % 16 != 0
                        || slot.end + 8 != boundary
                        || self.slots.range(slot.end..boundary).next().is_some()
                        || !slot
                            .sites
                            .iter()
                            .all(|s| layout(&g.steps[s.i].ins) == Some((8, 1)))
                    {
                        break;
                    }
                    if r != 30
                        && (slot.view != b'd'
                            || self.outgoing_end.is_some_and(|end| end > start)
                            || !frame
                                .get_or_init(|| self.frame_offsets(g, managed?.0))
                                .as_ref()
                                .is_some_and(|row| {
                                    padded_vector_save(r, slot.view, start, link, row)
                                }))
                    {
                        break;
                    }
                }
                if r == 30 {
                    link = Some(start);
                }
                boundary = start;
                saved |= 1u128 << r;
            }
            // A W store still needs explicit truncation. SIMD temporaries
            // require a private frame and a proof for each SSA producer/use.
            if save.is_none() {
                let lossless = slot.view == b'x'
                    || (matches!(slot.view, b's' | b'd' | b'q' | b'w')
                        && self.highest_escape.is_none()
                        && self.unbounded.is_empty()
                        && views.get_or_insert_with(collect_views).matches(g, slot));
                if !lossless || !slot.sites.iter().any(|s| s.load(g)) {
                    continue;
                }
            }
            candidates.push((start, slot, save.is_some()));
        }
        if private_only
            && !boxes_only
            && (saved & (1 << 30) == 0 || self.highest_escape.is_some_and(|p| p >= boundary))
        {
            // A local can share a 16-byte allocation with LR. When there
            // is no contiguous save area, use a separate byte-range proof.
            // Keep all application slots, even below this boundary.
            if let Some((m, a)) = managed {
                self.unwind_saves(g, m, plan, a, facts);
            }
            let floor = managed
                .and_then(|(m, _)| self.read_floor(g, m))
                .unwrap_or(i64::MIN);
            candidates.clear();
            for (&start, slot) in self.slots.range(..floor).rev() {
                if slot.sites.len() > 1
                    && !slot.blocked
                    && slot.end <= floor
                    && self.preserved(g, slot).is_some()
                {
                    candidates.push((start, slot, true));
                }
            }
        }
        // A full word of local data may occupy the high half of the next
        // aligned unit. The contiguous scan cannot cross this gap. Try the
        // complete unwind proof, never just the dead-reload fallback.
        if private_only
            && !boxes_only
            && saved & (1 << 30) != 0
            && self.highest_escape.is_none_or(|p| p < boundary)
            && self.padded_candidate(g, boundary)
            && let Some((m, a)) = managed
            && let Some(offsets) = frame.get_or_init(|| self.frame_offsets(g, m))
        {
            self.padded_saves(g, m, a, plan, offsets, facts);
        }
        // The prefix proof tolerates unknown *lengths* starting above
        // a private slot. A bounded footprint can also certify holes
        // between multiple borrows and the outgoing argument window.
        if private_only && let Some((m, a)) = managed {
            let end = self.private_prefix(g, m, a).unwrap_or(i64::MIN);
            let exclusions = self.footprint(g, m, a, facts);
            for (&start, slot) in self.slots.iter().rev() {
                let extra = slot.end > end;
                if extra
                    && (!matches!(slot.view, b's' | b'd' | b'w')
                        || !exclusions
                            .as_ref()
                            .is_some_and(|frame| frame.disjoint(start, slot.end))
                        || slot
                            .sites
                            .iter()
                            .any(|s| plan.action(g.steps[s.i].ins.pc, s.n) != Action::Keep))
                {
                    continue;
                }
                if !slot.blocked
                    && slot.sites.len() > 1
                    && slot.sites.iter().any(|s| s.load(g))
                    && self.preserved(g, slot).is_none()
                    // A conditional prologue may fail the whole-function
                    // save proof. Its incoming ABI values are not locals.
                    && !slot.sites.iter().any(|&s| {
                        let step = &g.steps[s.i];
                        step.ins.memory.as_ref().is_some_and(|mem| mem.writeback)
                            || !s.load(g) && s.reg(g).is_some_and(|r| {
                                matches!(r, 19..=30 | 40..=47) && step.read(r) == Some(Id::from(r))
                            })
                    })
                    && matches!(slot.view, b'w' | b's' | b'd' | b'q' | b'x')
                    && (slot.view == b'x'
                        || views
                            .get_or_insert_with(collect_views)
                            .matches(g, slot))
                {
                    candidates.push((start, slot, false));
                }
            }
            candidates.sort_unstable_by_key(|(p, _, _)| std::cmp::Reverse(*p));
        }
        for chunk in candidates.chunks(128) {
            let bad = uninitialized(g, chunk, &self.pops);
            for (index, (start, slot, drop)) in chunk.iter().enumerate() {
                if bad & (1u128 << index) != 0 {
                    continue;
                }
                if !drop
                    && borrowed.is_none()
                    && let Some(kind) = views.as_ref().and_then(|v| v.scalar(g, slot))
                {
                    plan.scalar_slots.insert(plan.locals, kind);
                }
                let ty = borrowed.as_ref().and_then(|types| types.get(start));
                if let Some(&ty) = ty {
                    plan.typed.insert(plan.locals, ty);
                }
                for &site in &slot.sites {
                    let action = if *drop {
                        Action::Drop
                    } else if ty.is_some() && site.borrowed(g) {
                        let id = g.steps[site.i].read(site.n as Reg).unwrap();
                        if g.uses[id as usize] == 1 && self.addresses.contains_key(&id) {
                            plan.silent.insert(id);
                        }
                        Action::Borrow(plan.locals)
                    } else if site.load(g) {
                        if let Some(&ty) = ty
                            && let Some(id) = site.reg(g).and_then(|r| g.steps[site.i].written(r))
                        {
                            plan.reference_loads.insert(id);
                            plan.borrowed_loads.insert(id, ty);
                        }
                        Action::Load(plan.locals)
                    } else if slot.view == b'w' {
                        Action::SaveWord(plan.locals)
                    } else {
                        Action::Save(plan.locals)
                    };
                    plan.actions
                        .insert((g.steps[site.i].ins.pc, site.n), action);
                }
                if !drop {
                    plan.locals += 1;
                }
            }
        }
        if !self.unbounded.is_empty()
            && let Some((m, a)) = managed
            && self.highest_escape.is_none()
            && self.pointer_slots.is_empty()
            && let Some(sp) = self.call_sp.filter(|sp| *sp < 0 && sp % 16 == 0)
            && self
                .unbounded
                .iter()
                .any(|&i| packets::window(m, a, &g.steps[i]).is_some())
        {
            let views = views.get_or_insert_with(collect_views);
            if !plan.scalar_slots.is_empty() {
                views.forwarded_scalars(g, plan);
            }
            self.float_packets(g, m, a, plan, views, sp);
        }
        if let (Some((m, a)), Some(facts), Some(id)) = (managed, facts, id)
            && !facts.fixed_specs.is_empty()
        {
            if self.arguments.len() >= 3 {
                self.borrowed_record(g, plan, m, facts, id);
            } else if self.arguments.len() == 1 && borrowed.is_none() {
                self.borrowed_fields(g, plan, m, a, facts, id);
            }
        }
        self.retire_addresses(g, plan);
    }

    // A borrowed argument may have been replaced with a managed local.
    // Propagate address liveness only after its final use has been retired.
    fn retire_addresses(&mut self, g: &Graph, plan: &mut Plan) {
        self.live.retain(|id| !plan.silent.contains(id));
        for b in &g.blocks {
            for phi in &b.phis {
                self.live.extend(phi.args.iter().map(|&(_, id)| id));
            }
        }
        let mut pending = self.live.iter().copied().collect::<Vec<_>>();
        while let Some(id) = pending.pop() {
            if let Some(&parent) = self.addresses.get(&id)
                && self.live.insert(parent)
            {
                pending.push(parent);
            }
        }
        plan.silent
            .extend(self.addresses.keys().filter(|id| !self.live.contains(id)));
    }

    // il2cpp_value_box copies from the unboxed payload in X1. The
    // payload length may be unknown: conservatively reserve the entire
    // suffix starting at the first byte. Never infer size from a preceding
    // store, which might only have initialized one field.
    fn read_floor(&self, g: &Graph, m: &Model<'_>) -> Option<i64> {
        if !self.unbounded.is_empty()
            || self.outgoing_end.is_some()
            || !self.pointer_slots.is_empty()
        {
            return None;
        }
        let mut floor = None;
        for &(site, start) in &self.arguments {
            let s = &g.steps[site.i];
            let Flow::Call(target) = s.ins.flow else {
                return None;
            };
            let h = m.helpers.get(&target)?;
            if h.name != "il2cpp_value_box"
                || h.args != 2
                || !h.returns
                || site.n != 1
                || s.read(1).is_none()
                || start >= 0
            {
                return None;
            }
            floor = Some(start.min(floor.unwrap_or(0)));
        }
        floor
    }

    // A D8..D15 entry spill can share an aligned unit with application
    // data. Require a bounded outgoing window before checking the entire
    // unwind row, live stack arguments and overlap in padded_saves.
    fn padded_candidate(&self, g: &Graph, boundary: i64) -> bool {
        let Some(start) = boundary.checked_sub(16) else {
            return false;
        };
        let Some(slot) = self.slots.get(&start) else {
            return false;
        };
        if slot.blocked || slot.end != start + 8 {
            return false;
        }
        match (slot.view, self.preserved(g, slot)) {
            (b'x', Some(19..=29)) => true,
            (b'd', Some(40..=47)) if self.unbounded.is_empty() => {
                self.fixed_frame(g) || self.vector_push(g, slot, start)
            }
            _ => false,
        }
    }

    // A pre-indexed STR can reserve the entire frame. Require matching
    // writeback by the corresponding LDR and no intermediate SP changes.
    fn vector_push(&self, g: &Graph, slot: &Slot, start: i64) -> bool {
        let [save, restore] = slot.sites.as_slice() else {
            return false;
        };
        let [(pop, 0)] = self.pops.as_slice() else {
            return false;
        };
        if save.i != 0
            || pop.i != restore.i
            || self.call_sp != Some(start)
            || start >= 0
            || start % 16 != 0
            || !self.pointer_slots.is_empty()
        {
            return false;
        }
        let push = g.steps[save.i].ins.word;
        let pull = g.steps[restore.i].ins.word;
        let imm = |w: u32| i64::from((w as i32) << 11 >> 23);
        push & 0xffe00fe0 == 0xfc000fe0
            && pull & 0xffe00fe0 == 0xfc4007e0
            && imm(push) == start
            && imm(pull).checked_neg() == Some(start)
            && g.steps
                .iter()
                .enumerate()
                .skip(1)
                .all(|(i, s)| i == restore.i || s.written(SP).is_none())
    }

    // Recognize a single entry-register store and one terminal restore in
    // every returning block. No other load may observe the saved state.
    fn preserved(&self, g: &Graph, slot: &Slot) -> Option<Reg> {
        let (&store, loads) = slot.sites.split_first()?;
        let r = store.reg(g)?;
        let entry = &g.steps[store.i];
        if store.block != 0
            || store.load(g)
            || entry.read(r) != Some(Id::from(r))
            || self.first_call.is_some_and(|i| i <= store.i)
            || entry.ins.memory.as_ref()?.base != "sp"
            || !matches!((r, slot.view), (19..=30, b'x') | (40..=47, b'd' | b'q'))
            || loads.len() != self.returns
        {
            return None;
        }
        let mut previous = None;
        for &site in loads {
            let s = &g.steps[site.i];
            let last = &g.steps[g.blocks[site.block].ops.end - 1];
            let id = s.written(r)?;
            let used_to_return = r == 30
                && (last.ins.flow == Flow::Return
                    || last.ins.flow == Flow::JumpIndirect
                        && last.read(crate::graph::MEM).is_some()
                        && last.ins.operands.first().and_then(|v| reg(v)) != Some(30))
                && last.read(r) == Some(id);
            if previous == Some(site.block)
                || !site.load(g)
                || site.reg(g) != Some(r)
                || !terminal(g, site.block)
                || g.uses[id as usize] != u32::from(used_to_return)
                || g.steps[site.i + 1..g.blocks[site.block].ops.end]
                    .iter()
                    .any(|after| {
                        after.written(r).is_some()
                            || matches!(after.ins.flow, Flow::Call(_) | Flow::CallIndirect)
                    })
            {
                return None;
            }
            previous = Some(site.block);
        }
        Some(r)
    }
}

#[derive(Default, Clone, Copy)]
struct Events {
    loads: u128,
    stores: u128,
    kills: u128,
}

/// Definite assignment is a must property. Seed the first path, intersect
/// subsequent paths and never assume a loop executes. A post-index load reads
/// before the pop, which invalidates even a later reallocation at the same SP.
fn uninitialized(g: &Graph, slots: &[(i64, &Slot, bool)], pops: &[(Site, i64)]) -> u128 {
    missing_definitions::<false>(g, slots, pops)
}

// For a private scalar receiver we can run the same definite-assignment
// query with every pure zero treated as a kill. Merely ignoring zero stores
// would miss a late zero that overwrites a nonzero definition.
fn missing_definitions<const KILL_ZEROS: bool>(
    g: &Graph,
    slots: &[(i64, &Slot, bool)],
    pops: &[(Site, i64)],
) -> u128 {
    // Summarize only real transfers, in machine order. Loop backedges
    // recompute masks, never rescan all instructions in the block.
    let mut events = Vec::new();
    for (n, (_, slot, _)) in slots.iter().enumerate() {
        let bit = 1u128 << n;
        for &site in &slot.sites {
            let event = if site.load(g) || site.borrowed(g) {
                Events {
                    loads: bit,
                    ..Events::default()
                }
            } else if KILL_ZEROS
                && matches!(g.steps[site.i].ins.operands[site.n].as_str(), "wzr" | "xzr")
            {
                Events {
                    kills: bit,
                    ..Events::default()
                }
            } else {
                Events {
                    stores: bit,
                    ..Events::default()
                }
            };
            events.push((site.i, false, site.block, event));
        }
    }
    for &(site, sp) in pops {
        let keep = slots.partition_point(|&(start, _, _)| start >= sp);
        if keep < slots.len() {
            events.push((
                site.i,
                true,
                site.block,
                Events {
                    kills: u128::MAX << keep,
                    ..Events::default()
                },
            ));
        }
    }
    events.sort_unstable_by_key(|&(i, pop, _, _)| (i, pop));
    let mut bad = 0;
    let mut summary = vec![Events::default(); g.blocks.len()];
    for (_, _, block, event) in events {
        let e = &mut summary[block];
        let before_store = event.loads & !e.stores;
        bad |= before_store & e.kills;
        e.loads |= before_store;
        e.stores = (e.stores | event.stores) & !event.kills;
        e.kills |= event.kills;
    }
    let mut entries = vec![None; g.blocks.len()];
    entries[0] = Some(0u128);
    let mut pending = VecDeque::from([0]);
    let mut queued = vec![false; g.blocks.len()];
    while let Some(b) = pending.pop_front() {
        queued[b] = false;
        let entry = entries[b].unwrap();
        let e = &summary[b];
        bad |= e.loads & !entry;
        let initialized = (entry & !e.kills) | e.stores;
        for pc in &g.blocks[b].edges {
            let Some(&next) = g.index.get(pc) else {
                continue;
            };
            let merged = entries[next].map_or(initialized, |old| old & initialized);
            if entries[next] != Some(merged) {
                entries[next] = Some(merged);
                if !queued[next] {
                    pending.push_back(next);
                    queued[next] = true;
                }
            }
        }
    }
    bad
}
