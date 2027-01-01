//! RuntimeHelpers.RunClassConstructor implements the same once-only test.
//! Require a runtime-confirmed flag displacement and the exact class value
//! on both paths. Never move a user load across the initialization call.
use crate::{
    arm64::{Flow, Op},
    graph::{Graph, Id, MEM, Step, reg},
    infer::Analysis,
    model::Model,
    usage::Facts,
};
use std::collections::{HashMap, HashSet};
mod cycles;
mod reload;
mod terminal;

#[derive(Default)]
pub(crate) struct Initializers {
    pub(crate) terminal: Option<usize>,
    pub(crate) loads: HashSet<usize>,
    pub(crate) heads: HashSet<usize>,
    pub(crate) expanded_arms: HashSet<usize>,
    pub(crate) consumed: HashSet<Id>,
    pub(crate) retired_phis: Vec<Id>,
    pub(crate) area_copies: HashMap<usize, u16>,
    pub(crate) defaults: HashMap<usize, &'static str>,
    // Call step -> (validated wrapper address, original SSA pointer).
    pub(crate) guarded: HashMap<usize, (u64, Id)>,
}
pub(crate) fn initializers(
    g: &Graph,
    m: &Model<'_>,
    facts: &Facts,
    analysis: &Analysis,
    method: usize,
    addresses: HashMap<Id, u32>,
    (folded, has_entry_guard, metadata, stack): (
        &HashSet<u64>,
        bool,
        &crate::semantic::Metadata,
        &crate::stack::Plan,
    ),
) -> Initializers {
    let caller = m.md.methods[method].declaring_type;
    let known = |pc| {
        m.helpers
            .get(&pc)
            .is_some_and(|h| h.name == "il2cpp_runtime_class_init" && h.args == 1 && !h.returns)
    };
    let mut origins = Addresses::collect(
        g,
        facts,
        addresses,
        crate::infer::statics_offset(m.md.version),
    );
    origins.account_types(metadata.implicit_types());
    origins.account_preserved(g, stack, known);
    let mut plan = recognize(
        g,
        facts,
        origins,
        m.class_init_offset,
        known,
        (
            |id| analysis.class(id),
            |s: &Step, bytes| {
                reload::source(analysis, m, s, bytes).or_else(|| {
                    if has_entry_guard && bytes == 8 {
                        reload::literal(g, facts, s)
                    } else {
                        None
                    }
                })
            },
        ),
        // The recovered invocation is materialized at its first load.
        // The later, subsumed reads no longer separate the flag and test.
        |step, bytes| {
            // A paired read is safe only when the *whole* access was proved.
            if step.ins.mnemonic == "ldp" {
                return analysis.static_reads.contains_key(&step.ins.pc);
            }
            // A register index can address an arbitrary byte. Only a
            // verified managed array element is disjoint from class state.
            if step.ins.memory.as_ref().is_some_and(|m| m.index.is_some()) {
                return matches!(
                    analysis.access(m, step, 0, bytes),
                    Some(crate::infer::Access::Index { .. })
                );
            }
            folded.contains(&step.ins.pc)
                || analysis.static_reads.contains_key(&step.ins.pc)
                || pointer(step).is_some_and(|(_, base, off)| {
                    Some(off) == crate::infer::statics_offset(m.md.version)
                        && facts.class_slots.contains_key(&base)
                })
                || match analysis.access(m, step, 0, bytes) {
                    Some(crate::infer::Access::Nested(..)) => step.ins.op == Op::Load,
                    Some(crate::infer::Access::Member(receiver, _)) => {
                        step.ins.op == Op::Load
                            || analysis
                                .ty(receiver)
                                .and_then(|t| m.info(t as u32))
                                .is_some_and(|t| crate::infer::reference(m, t))
                    }
                    Some(crate::infer::Access::Static(_, _)) => true,
                    Some(crate::infer::Access::Length(_) | crate::infer::Access::Index { .. }) => {
                        step.ins.op == Op::Load
                    }
                    _ => analysis
                        .static_leaf(m, step, 0, bytes, caller, facts)
                        .is_some(),
                }
        },
    );
    if let Some(offset) = m.class_init_offset
        && m.info(m.md.methods[method].return_type as u32)
            .is_some_and(|t| t.kind == 1 && !t.by_ref)
        && let Some((head, load, id)) = terminal::prove(
            g,
            facts,
            offset,
            |pc| known(pc) && m.unique(pc).is_none(),
            |id| analysis.class(id),
        )
    {
        plan.terminal = Some(head);
        plan.heads.insert(head);
        plan.loads.insert(load);
        plan.consumed.insert(id);
    }
    plan.wrappers(g, &m.guarded_initializers);
    plan.defaults(g, facts, &m.helpers);
    plan
}

impl Initializers {
    // A class argument may also feed an inlined cctor flag test. Count
    // that use only for an already validated wrapper. Retain both pointer
    // reads on any escape, including phi inputs and shared table bases.
    fn defaults(
        &mut self,
        g: &Graph,
        facts: &Facts,
        helpers: &HashMap<u64, crate::helpers::Helper>,
    ) {
        if facts.default_classes.is_empty() {
            return;
        }
        let mut pending: HashMap<_, _> = facts
            .default_classes
            .iter()
            .map(|&(id, base, ty)| (id, (base, ty, 0u32)))
            .collect();
        let mut calls = Vec::new();
        for (i, s) in g.steps.iter().enumerate() {
            let Flow::Call(t) = s.ins.flow else {
                continue;
            };
            let Some(arg) = s.read(0) else {
                continue;
            };
            let guarded = self.guarded.get(&i);
            let &(entry, source) = guarded.unwrap_or(&(t, arg));
            let Some((_, _, uses)) = pending.get_mut(&source) else {
                continue;
            };
            let Some(h) = helpers.get(&entry) else {
                continue;
            };
            if h.args != 1
                || h.returns
                || !matches!(
                    h.name,
                    "il2cpp_runtime_class_init" | "il2cpp_codegen_runtime_class_init_guarded"
                )
            {
                continue;
            }
            *uses += 1 + u32::from(guarded.is_some());
            calls.push((i, source, arg));
        }
        let mut bases = HashMap::<Id, u32>::new();
        for (i, id, arg) in calls {
            let (base, ty, uses) = pending[&id];
            if g.uses[id as usize] != uses {
                continue;
            }
            self.defaults.insert(i, ty);
            if arg != id {
                self.consumed.insert(arg);
            }
            if self.consumed.insert(id)
                && let Some(src) = base
            {
                *bases.entry(src).or_default() += 1;
            }
        }
        self.consumed.extend(
            bases
                .into_iter()
                .filter_map(|(src, count)| (g.uses[src as usize] == count).then_some(src)),
        );
    }

    /// Reconstruct a validated guarded helper from its inlined fast path.
    /// No managed type is guessed and the slow call is not unconditional:
    /// the replacement invokes the exact wrapper with the same class or
    /// MethodInfo, preserving initialization and any exception it may raise.
    fn wrappers(&mut self, g: &Graph, entries: &HashMap<(u64, u32), u64>) {
        if entries.is_empty() {
            return;
        }
        for (i, window) in g.blocks.windows(3).enumerate() {
            let [head, arm, join] = window else {
                unreachable!()
            };
            if !(1..=2).contains(&arm.ops.len())
                || head.ops.len() < 2
                || self.heads.contains(&i)
                || head.edges != [join.start, arm.start]
                || arm.edges != [join.start]
                || arm.preds != [i]
                || !arm.phis.is_empty()
                || join.preds.len() != 2
            {
                continue;
            }
            let site = arm.ops.end - 1;
            let call = &g.steps[site];
            let Flow::Call(slow) = call.ins.flow else {
                continue;
            };
            let test = &g.steps[head.ops.end - 1];
            let index = head.ops.end - 2;
            let load = &g.steps[index];
            let w = load.ins.word;
            let Some(&entry) = entries.get(&(slow, w & 0xfffffc00)) else {
                continue;
            };
            let reg = (w & 31) as u8;

            let returns = match w & 0xffc00000 {
                0x39400000 if test.ins.word & 0xfff80000 == 0x37000000 => true,
                0xf9400000 if test.ins.word >> 24 == 0xb5 => true,
                0xb9400000 if test.ins.word >> 24 == 0x35 => false,
                _ => continue,
            };
            // A void cctor wrapper does not rely on the fast edge's X0.
            // Returning wrappers still require their original argument in X0.
            let arg = match &g.steps[arm.ops.clone()] {
                [call] => call.read(0),
                [copy, call] if !returns => copied_argument(g, copy, call),
                _ => None,
            };
            let Some(arg) = arg else { continue };
            if test.ins.flow != Flow::Conditional(join.start)
                || reg == 31
                || test.ins.word & 31 != u32::from(reg)
                || load.read(((w >> 5) & 31) as u8) != Some(arg)
                || !load
                    .written(reg)
                    .is_some_and(|v| test.read(reg) == Some(v) && g.uses[v as usize] == 1)
                || call.read(MEM).is_none()
                || call.read(MEM) != load.read(MEM)
            {
                continue;
            }
            // The fast result is the input pointer. Both wrappers return
            // that same pointer. Keep the original slow-edge phi copy.
            let mut live = join.phis.iter().filter(|p| p.reg != MEM);
            let mut output = None;
            if let Some(p) = live.next() {
                if !returns
                    || p.reg != 0
                    || p.args.len() != 2
                    || live.next().is_some()
                    || !p.args.contains(&(Some(i), arg))
                {
                    continue;
                }
                let Some(value) = call.written(0) else {
                    continue;
                };
                if !p.args.contains(&(Some(i + 1), value)) {
                    continue;
                }
                output = Some(value);
            }
            if call
                .outputs
                .iter()
                .any(|&(r, v)| r != MEM && g.uses[v as usize] != u32::from(Some(v) == output))
            {
                continue;
            }
            self.heads.insert(i);
            self.loads.insert(index);
            self.guarded.insert(site, (entry, arg));
            // The layout budget also loses the two edges of a copy arm.
            if site != arm.ops.start {
                self.expanded_arms.insert(i);
            }
        }
    }
}

// ORR X0, XZR, Xm (MOV X0, Xm). Do not look through a W move, shift,
// alternate destination or a copy that survives into another use.
fn copied_argument(g: &Graph, copy: &Step, call: &Step) -> Option<Id> {
    let word = copy.ins.word;
    if word & !0x1f0000 != 0xaa0003e0 {
        return None;
    }
    let id = copy.written(0)?;
    if g.uses[id as usize] != 1 || call.read(0) != Some(id) {
        return None;
    }
    copy.read(((word >> 16) & 31) as u8)
}

// Equality of a displayed type name is insufficient. In particular the
// runtime type of an arbitrary object is not its declared class.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Location {
    Fixed(u64),
    Relative(Id, i64),
}
#[derive(Clone, Copy, PartialEq, Eq)]
struct Slot {
    location: Location,
    ty: i32,
}
#[derive(Default, Clone)]
struct Addresses {
    has_back_edge: bool,
    preserved: HashMap<usize, usize>,
    cyclic: HashSet<Id>,
    // A class or storage address can have several kinds of uses: an
    // ordinary field access, a barrier, a guard, or an incoming phi edge.
    // Only the sum of all justified uses may retire its definition.
    classes: HashMap<Id, Slot>,
    storage: HashMap<Id, Id>,
    // A joined area has no unique class SSA parent. Its incoming edges
    // are accounted separately, even if both carry the very same value.
    joined_storage: HashMap<Id, Slot>,
    statics: Option<i64>,
    covered: HashMap<Id, u32>,
}

pub(crate) fn pointer(s: &Step) -> Option<(Id, Id, i64)> {
    let m = s.ins.memory.as_ref()?;
    let dst = s.ins.operands.first()?;
    if !matches!(s.ins.mnemonic.as_str(), "ldr" | "ldur")
        || !dst.starts_with('x')
        || m.writeback
        || m.post_index
        || m.index.is_some()
    {
        return None;
    }
    Some((s.written(reg(dst)?)?, s.read(reg(&m.base)?)?, m.offset))
}

impl Addresses {
    fn collect(g: &Graph, f: &Facts, addresses: HashMap<Id, u32>, statics: Option<i64>) -> Self {
        let mut a = Self {
            statics,
            covered: addresses,
            ..Self::default()
        };
        if f.classes.is_empty() {
            return a;
        }
        for (i, b) in g.blocks.iter().enumerate() {
            // Every predecessor must independently supply the very same
            // metadata address. Never infer a slot from a displayed name.
            for p in &b.phis {
                if p.reg < 31
                    && let Some(&(_, x)) = p.args.first()
                    && let Some(&slot) = a.classes.get(&x)
                    && p.args
                        .iter()
                        .all(|(pred, y)| pred.is_some() && a.classes.get(y) == Some(&slot))
                {
                    a.classes.insert(p.id, slot);
                } else if p.reg < 31
                    && let Some(&(_, x)) = p.args.first()
                    && let Some(slot) = a.area_slot(x)
                    && p.args
                        .iter()
                        .all(|(pred, arg)| pred.is_some() && a.area_slot(*arg) == Some(slot))
                {
                    a.joined_storage.insert(p.id, slot);
                } else if p.reg < 31
                    && !a.has_back_edge
                    && p.args.iter().any(|&(pred, _)| pred.is_some_and(|j| j >= i))
                {
                    a.has_back_edge = true;
                }
            }
            for i in b.ops.clone() {
                let s = &g.steps[i];
                let Some((dst, base, offset)) = pointer(s) else {
                    continue;
                };
                if let Some(&ty) = f.classes.get(&dst) {
                    let location = f
                        .class_slots
                        .get(&dst)
                        .copied()
                        .map_or(Location::Relative(base, offset), Location::Fixed);
                    a.classes.insert(dst, Slot { location, ty });
                } else if statics == Some(offset) && a.classes.contains_key(&base) {
                    a.storage.insert(dst, base);
                    if a.retired(g, dst) {
                        a.cover(base, 1)
                    }
                }
            }
        }
        a
    }
    // Project only the flag test. The emitted arm still executes the
    // idempotent class initializer and propagates any thrown exception.
    fn account_preserved(
        &mut self,
        g: &Graph,
        stack: &crate::stack::Plan,
        known: impl Fn(u64) -> bool,
    ) {
        if self.classes.is_empty() {
            return;
        }
        let demand = std::cell::OnceCell::new();
        for (index, blocks) in g.blocks.windows(3).enumerate() {
            let [head, arm, join] = blocks else {
                unreachable!()
            };
            if !(3..=32).contains(&arm.ops.len())
                || head.edges != [join.start, arm.start]
                || arm.edges != [join.start]
                || arm.preds != [index]
                || !join.phis.iter().any(|p| p.reg != MEM)
                || !join.phis.iter().all(|p| {
                    p.reg == MEM || (crate::graph::V0..crate::graph::V0 + 32).contains(&p.reg)
                })
            {
                continue;
            }
            let steps = &g.steps[arm.ops.clone()];
            let Some(call) = arm
                .ops
                .clone()
                .find(|&j| matches!(g.steps[j].ins.flow,Flow::Call(pc) if known(pc)))
            else {
                continue;
            };
            if let Some(transfers) = demand
                .get_or_init(|| crate::semantic::preservation::Demand::new(g, stack))
                .transfers(g, stack, index, steps)
                && transfers.len() + 1 == steps.len()
            {
                self.preserved.insert(index, call);
            }
        }
    }
    // Each typed call consumes exactly one descriptor use. Only a
    // proven canonical slot may disappear. An object header can imply
    // the same class tag but its load can throw, so it remains live.
    fn account_types(&mut self, readers: impl IntoIterator<Item = (Id, i32)>) {
        for (id, ty) in readers {
            if let Some(slot) = self.classes.get(&id)
                && slot.ty == ty
                && matches!(slot.location, Location::Fixed(_))
            {
                self.cover(id, 1);
            }
        }
    }
    fn area_slot(&self, id: Id) -> Option<Slot> {
        self.storage
            .get(&id)
            .and_then(|k| self.classes.get(k))
            .or_else(|| self.joined_storage.get(&id))
            .copied()
    }

    // The static area belongs to a distinct allocation. An ordinary read
    // of the area cannot update the cctor flag in Il2CppClass, even when
    // the field shape has not been recovered. It remains in the same block
    // and is never credited as a covered field read.
    fn scheduled_static_read(&self, s: &Step) -> bool {
        let Some(m) = s.ins.memory.as_ref() else {
            return false;
        };
        s.ins.op == Op::Load
            && s.ins.flow == Flow::Next
            && !m.writeback
            && !m.post_index
            && m.index.is_none()
            && m.offset >= 0
            && s.written(MEM).is_none()
            && reg(&m.base)
                .and_then(|r| s.read(r))
                .and_then(|id| self.area_slot(id))
                .is_some_and(|slot| matches!(slot.location, Location::Fixed(_)))
    }

    // On a fully initialized fast edge the class metadata slot already
    // holds its canonical value. Re-reading the same slot after invoking
    // the idempotent helper also supplies the right class on the slow edge.
    // Only bypass the fast-edge copy if this phi feeds a single, direct
    // static-area read. Keep that read, the reload and the join value live.
    fn live_static_base(&self, g: &Graph, join: usize, id: Id) -> bool {
        g.uses[id as usize] == 1
            && !self.covered.contains_key(&id)
            && !self.cyclic.contains(&id)
            && g.blocks[join].ops.clone().take(8).any(|pos| {
                pointer(&g.steps[pos]).is_some_and(|(dst, base, off)| {
                    base == id && Some(off) == self.statics && self.storage.get(&dst) == Some(&id)
                })
            })
    }

    // Walk uses in reverse CFG order. Only forward, grounded joins enter
    // these tables. A direct storage load has one more edge to its class.
    fn retire_join(&mut self, g: &Graph, phi: &crate::graph::Phi) -> bool {
        if self.cyclic.contains(&phi.id)
            || !self.retired(g, phi.id)
            || !(self.classes.contains_key(&phi.id) || self.joined_storage.contains_key(&phi.id))
        {
            return false;
        }
        for &(_, arg) in &phi.args {
            self.cover(arg, 1);
            if let Some(&class) = self.storage.get(&arg)
                && self.retired(g, arg)
            {
                self.cover(class, 1);
            }
        }
        true
    }

    // A slow arm may reload several canonical pointers into different
    // registers. Each output and every non-memory join must be independently
    // dead after field/guard lowering. Never swallow a user load or a store.
    fn private_reloads(&self, g: &Graph, i: usize, slot: Slot, reload: &[Step]) -> bool {
        let join = &g.blocks[i + 2];
        if reload.is_empty() || join.preds.len() != 2 {
            return false;
        }
        let mut seen = false;
        for p in join.phis.iter().filter(|p| p.reg != MEM) {
            if p.args.len() != 2
                || !self.retired(g, p.id)
                || !(self.classes.contains_key(&p.id) || self.joined_storage.contains_key(&p.id))
                || !p.args.iter().any(|(pred, _)| *pred == Some(i))
                || !p.args.iter().any(|(pred, _)| *pred == Some(i + 1))
            {
                return false;
            }
            seen = true;
        }
        seen && reload.iter().all(|s| {
            let Some((id, _, _)) = pointer(s) else {
                return false;
            };
            let origin = self
                .classes
                .get(&id)
                .copied()
                .or_else(|| self.area_slot(id));
            origin.is_some_and(|source| {
                source == slot || matches!(source.location, Location::Fixed(_))
            }) && self.retired(g, id)
                && g.uses[id as usize] > 0
        })
    }

    /// The fast edge of an init guard can feed its own header through
    /// a second phi. Require a grounded initial slot, the exact back edge
    /// and only already recovered static reads from the merge. Also check
    /// the slow reload, helper, flag and edge identities before retirement.
    fn loop_slot(&self, g: &Graph, i: usize, klass: Id, condition: Id) -> Option<Slot> {
        let head = &g.blocks[i];
        let mut regs = g.blocks[i + 2].phis.iter().filter(|p| p.reg != MEM);
        let joined = regs.next()?;
        // Static field lowering can consume a storage pointer before the
        // two cyclic class phis have been grounded. Credit only loads
        // rooted directly in the merge and with every result use covered.
        let storage = g.blocks[i + 2]
            .ops
            .clone()
            .take(8)
            .filter(|&pos| {
                pointer(&g.steps[pos]).is_some_and(|(dst, base, off)| {
                    base == joined.id && Some(off) == self.statics && self.retired(g, dst)
                })
            })
            .count() as u32;
        if regs.next().is_some()
            || g.uses[joined.id as usize] != 1 + storage
            || g.uses[condition as usize] != 1
            || g.uses[klass as usize] != 3
            || self.covered.contains_key(&klass)
            || self.covered.contains_key(&joined.id)
        {
            return None;
        }
        let header = head.phis.iter().find(|p| p.id == klass)?;
        let mut entry = None;
        let mut back = false;
        for &(pred, value) in &header.args {
            let pred = pred?;
            if pred < i {
                let slot = *self.classes.get(&value)?;
                if entry.is_some_and(|s| s != slot) {
                    return None;
                }
                entry = Some(slot);
            } else if pred >= i + 2 && value == joined.id {
                back = true;
            } else {
                return None;
            }
        }
        entry.filter(|_| back)
    }

    fn cover(&mut self, id: Id, count: u32) {
        *self.covered.entry(id).or_default() += count;
    }
    fn retired(&self, g: &Graph, id: Id) -> bool {
        self.covered.get(&id) == Some(&g.uses[id as usize])
    }
}

// The flag belongs to Il2CppClass itself. Ordinary accesses to a
// managed instance, a separate static field area, or the current stack
// frame cannot update it. Leave those instructions in the original head.
fn scheduled(s: &Step, field: &impl Fn(&Step, i64) -> bool) -> bool {
    if matches!(s.ins.mnemonic.as_str(), "ldp" | "stp") {
        let Some((bytes, 2)) = crate::stack::layout(&s.ins) else {
            return false;
        };
        return s.ins.memory.as_ref().is_some_and(|m| {
            m.base == "sp" && m.offset >= 0 && m.index.is_none() && !m.writeback && !m.post_index
        }) || (s.ins.mnemonic == "ldp" && field(s, bytes));
    }
    if !matches!(
        s.ins.mnemonic.as_str(),
        "str"
            | "stur"
            | "strb"
            | "sturb"
            | "strh"
            | "sturh"
            | "ldr"
            | "ldur"
            | "ldrb"
            | "ldurb"
            | "ldrh"
            | "ldurh"
    ) {
        return false;
    }
    let Some(mem) = &s.ins.memory else {
        return false;
    };
    let Some((bytes, 1)) = crate::stack::layout(&s.ins) else {
        return false;
    };
    !mem.writeback
        && !mem.post_index
        && ((mem.base == "sp" && mem.index.is_none() && mem.offset >= 0) || field(s, bytes))
}

// Clang can hoist the completed-state read across ordinary calculations
// and into the immediate predecessor of two different guards. We leave
// every managed effect and the init helper at its original location.
fn flag(
    g: &Graph,
    block: usize,
    offset: i64,
    facts: &Facts,
    field: &impl Fn(&Step, i64) -> bool,
) -> Option<(usize, Id, Id, bool)> {
    let head = &g.blocks[block];
    let test = &g.steps[head.ops.end - 1];
    let dst = test.ins.operands.first().filter(|r| r.starts_with('w'))?;
    let r = reg(dst)?;
    let id = test.read(r)?;
    if test.ins.mnemonic != "cbnz" {
        return None;
    }
    // Never cross an alternate entry or a back edge. The shared parent
    // ends in a branch, not a store or a call. Both the flag and the
    // class used by the helper must be the exact SSA values.
    let chain = std::iter::successors(Some(block), |&i| {
        let b = &g.blocks[i];
        let &[p] = b.preds.as_slice() else {
            return None;
        };
        let parent = &g.blocks[p];
        (b.phis.is_empty()
            && p < i
            && !parent.ops.is_empty()
            && matches!(g.steps[parent.ops.end - 1].ins.flow, Flow::Conditional(_)))
        .then_some(p)
    });
    let mut expanded = false;
    for index in chain
        .take(8)
        .flat_map(|i| {
            let ops = &g.blocks[i].ops;
            (ops.start..ops.end - 1).rev()
        })
        .take(24)
    {
        let s = &g.steps[index];
        if s.written(r) == Some(id) {
            let m = s.ins.memory.as_ref()?;
            if !matches!(s.ins.mnemonic.as_str(), "ldr" | "ldur")
                || s.ins.operands.first() != Some(dst)
                || m.offset != offset
                || m.writeback
                || m.post_index
                || m.index.is_some()
            {
                return None;
            }
            let distant = index < head.ops.start
                && !head.preds.iter().any(|&p| g.blocks[p].ops.contains(&index));
            return Some((index, s.read(reg(&m.base)?)?, id, expanded || distant));
        }
        // Folding the guard can put the literal selection in the same
        // arm as the call. Give that arm the usual expanded budget.
        let load = pointer(s);
        expanded |=
            load.is_some_and(|(id, _, off)| off == 0 && facts.selected_strings.contains(&id));
        expanded |= matches!(s.ins.mnemonic.as_str(), "ldp" | "stp")
            && s.ins.memory.as_ref().is_some_and(|m| m.base == "sp");
        // No call, barrier, or unproved memory alias may intervene.
        let pure = s.ins.flow == Flow::Next
            && s.ins.memory.is_none()
            && s.read(MEM).is_none()
            && s.written(MEM).is_none()
            && matches!(
                s.ins.op,
                Op::Copy
                    | Op::Address
                    | Op::Add
                    | Op::Sub
                    | Op::Mul
                    | Op::Div
                    | Op::Logical
                    | Op::Shift
                    | Op::Bitfield
                    | Op::Extend
                    | Op::Compare
                    | Op::Select
                    | Op::Float
                    | Op::Vector
                    | Op::VectorShift
                    | Op::BitManipulation
            );
        if !pure
            && !load.is_some_and(|(id, _, off)| {
                facts.slots.contains_key(&id)
                    || facts.derefs.contains_key(&id)
                    || off == 0 && facts.selected_strings.contains(&id)
            })
            && !(s.ins.op == Op::Load
                && s.ins
                    .operands
                    .first()
                    .filter(|r| r.starts_with(['s', 'd']))
                    .and_then(|r| reg(r))
                    .and_then(|r| s.written(r))
                    .is_some_and(|id| facts.derefs.contains_key(&id)))
            && !scheduled(s, field)
        {
            return None;
        }
    }
    None
}

// A phi is a usable proof of cctor completion only when every path
// entering the join saw the success flag or returned normally from the
// matching helper and reloaded the same fixed class slot. Keep the proof
// local to that SSA value. Do not mark an entire type as initialized.
pub(crate) fn completed_at_join(
    g: &Graph,
    join: usize,
    phi: &crate::graph::Phi,
    facts: &Facts,
    ty: i32,
    offset: Option<i64>,
    init: impl Fn(u64) -> bool,
) -> bool {
    let Some(i) = join.checked_sub(2) else {
        return false;
    };
    let [head, arm, end, ..] = &g.blocks[i..] else {
        return false;
    };
    if end.preds.len() != 2
        || phi.args.len() != 2
        || head.ops.is_empty()
        || head.edges != [end.start, arm.start]
        || arm.preds != [i]
        || arm.edges != [end.start]
        || !arm.phis.is_empty()
        || g.steps[head.ops.end - 1].ins.flow != Flow::Conditional(end.start)
    {
        return false;
    }
    let arg = |index| {
        phi.args
            .iter()
            .find(|(pred, _)| *pred == Some(index))
            .map(|p| p.1)
    };
    let (Some(fast), Some(slow), Some(offset)) = (arg(i), arg(i + 1), offset) else {
        return false;
    };
    if facts
        .class_slots
        .get(&fast)
        .is_none_or(|slot| facts.class_slots.get(&slow) != Some(slot))
        || facts.classes.get(&fast) != Some(&ty)
        || facts.classes.get(&slow) != Some(&ty)
    {
        return false;
    }
    let [call, load] = &g.steps[arm.ops.clone()] else {
        return false;
    };
    matches!(call.ins.flow,Flow::Call(pc) if init(pc))
        && call.read(0) == Some(fast)
        && pointer(load).is_some_and(|(dst, _, _)| dst == slow)
        && flag(g, i, offset, facts, &|_, _| false).is_some_and(|(_, klass, _, _)| klass == fast)
}

fn recognize(
    g: &Graph,
    facts: &Facts,
    a: Addresses,
    offset: Option<i64>,
    init: impl Fn(u64) -> bool,
    (class, read): (
        impl Fn(Id) -> Option<i32>,
        impl Fn(&Step, i64) -> Option<reload::Source>,
    ),
    field: impl Fn(&Step, i64) -> bool,
) -> Initializers {
    let scan = |input| scan(g, facts, input, offset, &init, (&class, &read), &field);
    if offset.is_some()
        && a.has_back_edge
        && !a.classes.is_empty()
        && let Some(speculative) = a.with_cycles(g, &class)
        && let Some(mut result) = scan(speculative)
    {
        // Some two-phi loops are already covered by a local proof.
        // A new plan may spend only the additional flag and phi copies.
        let local = scan(a).expect("ordinary scan has no assumptions");
        let retired: HashSet<_> = result.retired_phis.iter().copied().collect();
        if !local.retired_phis.iter().all(|phi| retired.contains(phi))
            || !result.heads.is_superset(&local.heads)
            || !result.consumed.is_superset(&local.consumed)
        {
            return local;
        }
        result
            .expanded_arms
            .extend(result.heads.difference(&local.heads));
        return result;
    }
    scan(a).expect("the ordinary guard scan assumes no cyclic uses")
}

fn scan(
    g: &Graph,
    facts: &Facts,
    mut a: Addresses,
    offset: Option<i64>,
    init: impl Fn(u64) -> bool,
    (class, read): (
        impl Fn(Id) -> Option<i32>,
        impl Fn(&Step, i64) -> Option<reload::Source>,
    ),
    field: impl Fn(&Step, i64) -> bool,
) -> Option<Initializers> {
    let mut proof = Initializers::default();
    // Visit later guards first. A use of a joined pointer counts only
    // after the downstream access has been fully accounted for.
    for i in (0..g.blocks.len()).rev() {
        let Some(offset) = offset.filter(|_| !a.classes.is_empty()) else {
            break;
        };
        // A class phi can join paths other than the guard diamond, for
        // example a conditional call followed by reloading the same slot.
        // Propagate coverage only after every consumer was proved.
        if let Some(next) = g.blocks.get(i + 1) {
            for phi in &next.phis {
                if a.retire_join(g, phi) {
                    if a.joined_storage.contains_key(&phi.id) {
                        // Charge only the declaration and two names per edge.
                        // The layout pass may use this only after selecting
                        // the shape of the enclosing control flow.
                        let saved = "dynamic __x0_0;".len() + phi.args.len() * 2 * "__x0_0".len();
                        let credit = proof.area_copies.entry(i + 1).or_default();
                        *credit = credit.saturating_add(u16::try_from(saved).unwrap_or(u16::MAX));
                    }
                    proof.retired_phis.push(phi.id);
                }
            }
        }
        let [head, arm, join, ..] = &g.blocks[i..] else {
            continue;
        };
        // A cold arm may end in B to a later, shared continuation.
        // The regular reload proof assumes an adjacent join. For a
        // distant target accept only a private helper and a direct B,
        // requiring identical register inputs on the two edges.
        let Some(&target) = head.edges.first() else {
            continue;
        };
        let distant = target != join.start;
        if head.edges != [target, arm.start]
            || arm.edges.last() != Some(&target)
            || arm.preds != [i]
            || !arm.phis.is_empty()
            || !(1..=6).contains(&arm.ops.len()) && !a.preserved.contains_key(&i)
            || head.ops.is_empty()
            || g.steps[head.ops.end - 1].ins.flow != Flow::Conditional(target)
            || distant
                && (target < join.start
                    || arm.edges != [target]
                    || g.index.get(&target).is_none_or(|&j| {
                        g.blocks[j].phis.iter().any(|p| {
                            let arg = |b| p.args.iter().find(|a| a.0 == Some(b)).map(|a| a.1);
                            p.reg != MEM && (arg(i).is_none() || arg(i) != arg(i + 1))
                        })
                    }))
        {
            continue;
        }
        let scheduled = |step: &Step, size| field(step, size) || a.scheduled_static_read(step);
        let Some((index, klass, condition, expanded)) = flag(g, i, offset, facts, &scheduled)
        else {
            continue;
        };
        let cycle = if a.classes.contains_key(&klass) {
            None
        } else {
            a.loop_slot(g, i, klass, condition)
        };
        let Some(slot) = a.classes.get(&klass).copied().or(cycle) else {
            continue;
        };
        let mut ops = if let Some(&call) = a.preserved.get(&i) {
            &g.steps[call..=call]
        } else {
            &g.steps[arm.ops.clone()]
        };
        if let [copy, rest @ ..] = ops
            && copy.ins.mnemonic == "mov"
        {
            if rest.first().and_then(|call| copied_argument(g, copy, call)) != Some(klass) {
                continue;
            }
            ops = rest;
        } else if ops[0].read(0) != Some(klass) {
            continue;
        }
        let [call, reload @ ..] = ops else { continue };
        let Flow::Call(pc) = call.ins.flow else {
            continue;
        };
        if !init(pc)
            || call.read(0).and_then(&class) != Some(slot.ty)
            || call
                .outputs
                .iter()
                .any(|&(r, v)| r != MEM && g.uses[v as usize] != 0)
        {
            continue;
        }
        if distant {
            if cycle.is_some() || !matches!(reload, [b] if b.ins.flow == Flow::Jump(target)) {
                continue;
            }
        } else if cycle.is_none() && a.preserved.contains_key(&i) {
            proof.expanded_arms.insert(i);
        } else if cycle.is_none()
            && arm.edges == [join.start]
            && a.private_reloads(g, i, slot, reload)
        {
            // The reverse walk has already charged all incoming values.
            // Multiple retired joins also remove parallel copies on both
            // edges, just as a managed reload removes its fast-edge copy.
            let mut regs = join.phis.iter().filter(|p| p.reg != MEM);
            if let Some(first) = regs.next() {
                if regs.next().is_some() {
                    proof.expanded_arms.insert(i);
                } else if first
                    .args
                    .iter()
                    .any(|&(pred, arg)| pred == Some(i) && a.storage.get(&arg) == Some(&klass))
                {
                    // A single direct reload belongs to the initializer
                    // itself. Only count copies outside that diamond.
                    proof.area_copies.remove(&(i + 2));
                }
            }
        } else if cycle.is_none()
            && !reload.is_empty()
            && a.reload(g, i, slot, ops, &read).is_some()
        {
            // Retain the helper, its reads, any null check and the slow
            // incoming value. Only the flag branch becomes redundant.
            proof.expanded_arms.insert(i);
        } else {
            if arm.edges != [join.start] {
                continue;
            }
            let mut regs = join.phis.iter().filter(|p| p.reg != MEM);
            match (regs.next(), reload) {
                (None, []) if cycle.is_none() => {}
                (Some(phi), [read, ..])
                    if regs.next().is_none() && join.preds.len() == 2 && phi.args.len() == 2 =>
                {
                    let Some((after, _, _)) = pointer(read) else {
                        continue;
                    };
                    let arm_arg =
                        |pred| phi.args.iter().find(|(p, _)| *p == Some(pred)).map(|p| p.1);
                    let (Some(fast), Some(slow)) = (arm_arg(i), arm_arg(i + 1)) else {
                        continue;
                    };
                    if a.classes.get(&after) != Some(&slot) || g.uses[after as usize] != 1 {
                        continue;
                    }
                    // A second guard may have a user load on the slow path.
                    // Prove its flag and helper both read this merge, but do
                    // not consume either operation or force its branch.
                    let observed_by_guard = || {
                        (i + 2..g.blocks.len().saturating_sub(1)).take(8).any(|j| {
                            let arm = &g.blocks[j + 1];
                            if arm.preds != [j] || arm.ops.is_empty() || g.blocks[j].ops.is_empty()
                            {
                                return false;
                            }
                            let helper = &g.steps[arm.ops.start];
                            helper.read(0) == Some(phi.id)
                                && matches!(helper.ins.flow, Flow::Call(pc) if init(pc))
                                && flag(g, j, offset, facts, &field).is_some_and(
                                    |(load, id, cond, _)| {
                                        !proof.loads.contains(&load)
                                            && id == phi.id
                                            && g.uses[cond as usize] == 1
                                    },
                                )
                        })
                    };
                    match reload {
                        [_] if cycle.is_some() && fast == klass && slow == after => {
                            // Only the back edge and proven storage reads use the merge.
                            // The header phi will account for its incoming uses
                            // when the reverse walk reaches the predecessor.
                            a.classes.insert(klass, slot);
                            a.cover(klass, 1);
                            a.cover(after, 1);
                            proof.retired_phis.push(phi.id);
                        }
                        [_] if fast == klass
                            && slow == after
                            && a.classes.get(&phi.id) == Some(&slot)
                            && a.retired(g, phi.id) =>
                        {
                            // Both incoming edges were covered when visiting the join.
                        }
                        [_] if fast == klass
                            && slow == after
                            && matches!(slot.location, Location::Fixed(_))
                            && a.classes.get(&phi.id) == Some(&slot)
                            && (a.live_static_base(g, i + 2, phi.id)
                                || (a.covered.get(&phi.id).copied().unwrap_or_default() + 2
                                    == g.uses[phi.id as usize]
                                    && observed_by_guard())) =>
                        {
                            // Keep the second guard and all mutable field reads,
                            // including a possible reload after a reentrant call.
                            // The first slow edge reloads this same canonical class.
                            a.cover(klass, 1);
                        }
                        _ => continue,
                    }
                }
                _ => continue,
            }
        }
        // The class argument is consumed once per helper. Count the
        // flag address only once, after the last use of the loaded word.
        a.cover(klass, 1);
        a.cover(condition, 1);
        if a.retired(g, condition) {
            a.cover(klass, 1);
            proof.loads.insert(index);
            if expanded {
                proof.expanded_arms.insert(i);
            }
        }
        proof.heads.insert(i);
    }
    // A single unaccounted use invalidates the whole tentative plan.
    if !a.cyclic.is_empty() {
        if !a.cyclic.iter().all(|&id| a.retired(g, id)) {
            return None;
        }
        proof.retired_phis.extend(&a.cyclic);
    }
    proof.consumed = a
        .covered
        .into_iter()
        .filter_map(|(id, count)| (count == g.uses[id as usize]).then_some(id))
        .collect();
    Some(proof)
}

#[cfg(test)]
mod tests;
