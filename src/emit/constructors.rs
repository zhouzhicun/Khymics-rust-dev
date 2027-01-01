//! A managed initializer requires an exact owner and an unconditional
//! call on the original receiver. A derived allocation is stronger evidence
//! only if its own constructor is a verified forwarding thunk.
mod capture;
mod copied;
mod delegation;
mod forwarded;
mod initializers;
mod inline;
mod reference;
mod spill;
use super::*;
use crate::metadata::MethodDef;
use crate::stack::Action;
pub(super) use inline::Forward;

fn instance(m: &Model<'_>, f: &MethodDef) -> bool {
    f.name == ".ctor"
        && f.flags & 0x450 == 0
        && f.generic_container == -1
        && m.info(f.return_type as u32)
            .is_some_and(|t| !t.by_ref && t.kind == 1)
}

fn direct_base(m: &Model<'_>, child: u32, target: &MethodDef) -> Option<()> {
    if child == target.declaring_type || !instance(m, target) {
        return None;
    }
    let derived = m.md.types.get(child as usize)?;
    let owner = target.declaring_type as usize;
    let base = m.md.types.get(owner)?;
    let parent = m.info(derived.parent_type as u32)?;
    let declared = m.info(base.byval_type as u32)?;
    // ELEMENT_TYPE_OBJECT has no definition on the TypeInfo; compare
    // its registered identity against the declaring type's byval_type.
    if derived.bitfield & 1 != 0
        || derived.flags & 0x20 != 0
        || base.flags & 0x120 != 0
        || base.generic_container != -1
        || parent.by_ref
        || declared.by_ref
        || !matches!(parent.kind, 0x12 | 0x1c)
        || parent.kind != declared.kind
        || parent.data != declared.data
        || (parent.kind == 0x12 && parent.definition != Some(target.declaring_type))
        || (parent.kind == 0x1c && parent.data != u64::from(target.declaring_type))
    {
        return None;
    }
    visible_base(m, child, target)
}

fn visible_base(m: &Model<'_>, child: u32, target: &MethodDef) -> Option<()> {
    let owner = target.declaring_type as usize;
    match target.flags & 7 {
        4..=6 => Some(()),
        2 | 3 if m.image_of_type.get(owner)? == m.image_of_type.get(child as usize)? => Some(()),
        _ => None,
    }
}

fn null_context(word: u32) -> bool {
    matches!(word, 0xaa1f03e1 | 0x2a1f03e1 | 0xd2800001 | 0x52800001)
}
fn copy(word: u32) -> bool {
    word == 0xd503201f || word & 0x7fe0_ffe0 == 0x2a00_03e0 || null_context(word)
}

// A skipped constructor must contain only a transfer to its parent,
// optionally clearing MethodInfo first. A bare B is valid only if the destination
// cannot observe any incoming MethodInfo.
fn forwarding_target(m: &Model<'_>, id: usize, context_dead: bool) -> Option<u64> {
    let (pc, body) = m.body(id, 2).ok()?;
    if m.unique(pc) != Some(id) {
        return None;
    }
    let hidden = m.md.methods.get(id)?.parameters.len() as u32 + 1;
    let clears = |w: u32| hidden <= 7 && w & 31 == hidden && null_context((w & !31) | 1);
    let (pc, last) = match body.as_chunks::<4>() {
        ([tail], []) if context_dead => (pc, tail),
        ([first, tail], []) if clears(u32::from_le_bytes(*first)) => (pc + 4, tail),
        _ => return None,
    };
    match crate::arm64::decode(u32::from_le_bytes(*last), pc).flow {
        Flow::Jump(addr) => Some(addr),
        _ => None,
    }
}

fn empty_thunk(m: &Model<'_>, id: usize, addr: u64) -> Option<()> {
    (forwarding_target(m, id, false)? == addr).then_some(())
}

// All elided frames must preserve the complete argument list. Only
// forwarded_arguments can authorize a nonempty list: it independently
// proves the one-register ABI and exact argument types at the call site.
fn same_signature(m: &Model<'_>, a: &MethodDef, b: &MethodDef) -> bool {
    a.parameters.len() == b.parameters.len()
        && a.parameters.iter().zip(&b.parameters).all(|(x, y)| {
            let (Some(l), Some(r)) = (m.info(x.type_index as u32), m.info(y.type_index as u32))
            else {
                return false;
            };
            !l.by_ref
                && !r.by_ref
                && l.kind == r.kind
                && l.definition == r.definition
                && l.data == r.data
        })
}

fn inlined_parent(
    m: &Model<'_>,
    mut child: u32,
    target: &MethodDef,
    addr: u64,
    context_dead: bool,
) -> Option<()> {
    let mut expected = None;
    for _ in 0..8 {
        let derived = m.md.types.get(child as usize)?;
        let owner = m.info(derived.parent_type as u32)?.definition?;
        let d = m.md.types.get(owner as usize)?;
        if d.method_count > 512 {
            return None;
        }
        let start = d.method_start as usize;
        let end = d.method_start.checked_add(d.method_count)? as usize;
        let mut matches =
            m.md.methods
                .get(start..end)?
                .iter()
                .enumerate()
                .filter(|(_, f)| f.name == ".ctor" && same_signature(m, f, target));
        let (index, f) = matches.next()?;
        if matches.next().is_some() || f.declaring_type != owner {
            return None;
        }
        direct_base(m, child, f)?;
        let id = start + index;
        if expected.is_some_and(|pc| m.unique(pc) != Some(id) || m.addresses[id] != Some(pc)) {
            return None;
        }
        let next = forwarding_target(m, id, context_dead)?;
        // Optimizers can thread several tail jumps to the same final
        // ancestor. Still check each skipped constructor independently.
        if next == addr && direct_base(m, owner, target).is_some() {
            return Some(());
        }
        expected = (next != addr).then_some(next);
        child = owner;
    }
    None
}

// A sequence of register-only tail thunks ending in RET has no
// externally observable constructor effects. Prove every link against
// its immediate parent, including the exact method registration. Read
// at most three instructions per method. Return the number of forwarding
// jumps so declaration staging can distinguish a chain from a bare RET.
fn empty_chain(m: &Model<'_>, mut id: usize, mut addr: u64) -> Option<usize> {
    const RET: u32 = 0xd65f03c0;
    for depth in 0..8 {
        let f = m.md.methods.get(id)?;
        if m.unique(addr) != Some(id)
            || m.addresses.get(id)? != &Some(addr)
            || !instance(m, f)
            || !f.parameters.is_empty()
        {
            return None;
        }
        let read = |pc| {
            Some(u32::from_le_bytes(
                m.native.bytes_at(pc, 4)?.try_into().ok()?,
            ))
        };
        let mut pc = addr;
        let mut word = read(pc)?;
        if matches!(word, 0xd503245f | 0xd50324df) {
            pc = pc.checked_add(4)?;
            word = read(pc)?;
        }
        if word == RET {
            return Some(depth);
        }
        if null_context(word) {
            pc = pc.checked_add(4)?;
            word = read(pc)?;
        }
        let Flow::Jump(parent) = crate::arm64::decode(word, pc).flow else {
            return None;
        };
        let (start, body) = m.body(id, 3).ok()?;
        if start != addr || body.len() as u64 != pc - addr + 4 {
            return None;
        }
        id = m.unique(parent)?;
        direct_base(m, f.declaring_type, m.md.methods.get(id)?)?;
        addr = parent;
    }
    None
}

impl Writer<'_> {
    // A constructor may contain field initializers *before* its base
    // call. Do not hoist them or move an effectful call into the header.
    // When a complete parent chain has no effects, C#'s
    // implicit base() is sufficient. No hidden argument is consumed.
    pub(super) fn empty_base(&self, s: &Step, addr: u64, target: usize) -> bool {
        let m = self.model;
        let caller = &m.md.methods[self.id];
        let callee = &m.md.methods[target];
        if !callee.parameters.is_empty()
            || !instance(m, caller)
            || !instance(m, callee)
            || s.read(0).map(|id| self.analysis.root(id)) != Some(0)
            || m.unique(addr) != Some(target)
            || m.addresses.get(target) != Some(&Some(addr))
            || s.outputs
                .iter()
                .any(|&(r, v)| r != MEM && self.g.uses[v as usize] != 0)
        {
            return false;
        }
        let child = caller.declaring_type;
        if empty_chain(m, target, addr).is_none() {
            return false;
        }
        if direct_base(m, child, callee).is_some() {
            return true;
        }
        if m.typedef(callee.declaring_type).generic_container >= 0 {
            return self
                .fixed_parent_context(s)
                .and_then(|spec| self.closed_parent(child, addr, spec))
                .is_some();
        }
        // Every skipped frame is a pure transfer. The ultimate target's
        // entire chain was checked above, so it cannot read X1 either.
        inlined_parent(m, child, callee, addr, true).is_some()
    }

    // Managed call masks do not include MethodInfo. Recover its last
    // definition only along an unbroken straight-line suffix of this block.
    fn fixed_parent_context(&self, call: &Step) -> Option<u32> {
        if self.g.steps.get(self.at)?.ins.pc != call.ins.pc
            || self.g.index.contains_key(&call.ins.pc)
        {
            return None;
        }
        for step in self.g.steps[..self.at].iter().rev().take(24) {
            if step.ins.flow != Flow::Next {
                return None;
            }
            if let Some(id) = step.written(1) {
                if !self.facts.fixed_specs.contains(&id) || self.g.uses[id as usize] != 0 {
                    return None;
                }
                return self.facts.specs.get(&id).copied();
            }
            if self.g.index.contains_key(&step.ins.pc) {
                break;
            }
        }
        None
    }

    // Match the original SSA definitions, including through X-register
    // saves. Only accept one-slot integer or reference arguments, so the
    // hidden context is unambiguously in X(arity+1).
    fn forwarded_arguments(&self, s: &Step, callee: &MethodDef) -> Option<String> {
        let m = self.model;
        let caller = &m.md.methods[self.id];
        let single = |idx: i32| {
            let t = m.info(idx as u32)?;
            (!t.by_ref
                && (matches!(t.kind, 2..=11 | 14 | 0x12 | 0x1c)
                    || (matches!(t.kind, 0x15 | 0x1d)
                        && crate::infer::reference(m, t)
                        && crate::layout::closed_element(m, t))))
            .then_some(t)
        };
        let mut args = Vec::with_capacity(callee.parameters.len());
        for (i, param) in callee.parameters.iter().enumerate() {
            let src = self.analysis.root(s.read((i + 1) as Reg)?) as usize;
            if !(1..=7).contains(&src)
                || !caller
                    .parameters
                    .get(..src)?
                    .iter()
                    .all(|p| single(p.type_index).is_some())
            {
                return None;
            }
            let input = single(self.argument_types[src]?)?;
            let t = single(param.type_index)?;
            if input.kind != t.kind
                || (t.kind == 0x12 && t.definition? != input.definition?)
                || (matches!(t.kind, 0x15 | 0x1d) && t.data != input.data)
            {
                return None;
            }
            args.push(self.values[src].as_str());
        }
        Some(args.join(", "))
    }

    // ELEMENT_TYPE_OBJECT omits a definition. Compare both registered
    // identities rather than matching a type name or an arbitrary .ctor.
    pub(super) fn object_ctor(&self, ty: crate::native::TypeInfo, s: &Step, id: usize) -> bool {
        let m = self.model;
        let f = &m.md.methods[id];
        let d = m.typedef(f.declaring_type);
        ty.kind == 0x1c
            && !ty.by_ref
            && ty.data == u64::from(f.declaring_type)
            && d.generic_container == -1
            && d.parent_type == -1
            && d.bitfield & 1 == 0
            && m.info(d.byval_type as u32)
                .is_some_and(|t| t.kind == ty.kind && !t.by_ref && t.data == ty.data)
            && instance(m, f)
            && f.parameters.is_empty()
            && f.flags & 7 == 6
            && matches!(s.ins.flow,Flow::Call(addr) if m.unique(addr)==Some(id) && m.addresses[id]==Some(addr))
    }

    // Generic sharing makes the code address insufficient. The hidden
    // MethodInfo must name precisely this constructor and all registered
    // type arguments of the immediate parent, in declaration order.
    fn closed_parent(&self, child: u32, addr: u64, spec: u32) -> Option<()> {
        let m = self.model;
        let target = m.unique(addr)?;
        let derived = m.typedef(child);
        let parent = m.info(derived.parent_type as u32)?;
        let ctor = self.closed_constructor(parent, target, spec)?;
        if child == ctor.declaring_type || derived.bitfield & 1 != 0 || derived.flags & 0x20 != 0 {
            return None;
        }
        visible_base(m, child, ctor)
    }

    fn closed_constructor(
        &self,
        actual: crate::native::TypeInfo,
        target: usize,
        spec: u32,
    ) -> Option<&MethodDef<'_>> {
        let m = self.model;
        if m.native.method_spec(spec)? as usize != target {
            return None;
        }
        let ctor = &m.md.methods[target];
        let owner = m.typedef(ctor.declaring_type);
        let container =
            m.md.generic_containers
                .get(owner.generic_container as usize)?;
        if !instance(m, ctor)
            || owner.flags & 0x120 != 0
            || owner.bitfield & 1 != 0
            || actual.by_ref
            || actual.kind != 0x15
            || actual.definition != Some(ctor.declaring_type)
            || container.is_method
            || container.owner != ctor.declaring_type
            || !crate::layout::closed_element(m, actual)
            || m.native.owner_arguments(spec, container.parameter_count)?
                != m.native
                    .class_arguments(actual, container.parameter_count)?
        {
            return None;
        }
        Some(ctor)
    }

    fn private_frame_transfer(&self, s: &Step) -> bool {
        matches!(s.ins.mnemonic.as_str(), "stp" | "str" | "ldp" | "ldr")
            && s.ins
                .memory
                .as_ref()
                .is_some_and(|m| m.base == "sp" && m.index.is_none())
            && crate::stack::layout(&s.ins).is_some_and(|(_, n)| {
                (0..n).all(|j| self.stack.action(s.ins.pc, j) == Action::Drop)
            })
    }

    pub(super) fn base_initializer(
        &self,
        guard: Option<&crate::guard::Guard>,
    ) -> Option<(usize, String)> {
        let m = self.model;
        let caller = m.md.methods.get(self.id)?;
        let entry = self.g.blocks.first()?;
        if !instance(m, caller) || !entry.preds.is_empty() {
            return None;
        }
        if guard.is_none()
            && let Some(delegating) = self.delegating_tail()
        {
            return Some(delegating);
        }
        // A verified metadata fast path may precede the initializer. No
        // business effect is allowed in the head and no third predecessor
        // may execute the constructor again. Check the emitted head too.
        let entry = if let Some(guard) = guard {
            let join = self.g.blocks.get(2)?;
            if join.preds.len() != 2 || !join.preds.contains(&0) || !join.preds.contains(&1) {
                return None;
            }
            for i in entry.ops.clone().take(entry.ops.len().checked_sub(1)?) {
                let s = &self.g.steps[i];
                if i == guard.load
                    || copy(s.ins.word)
                    || s.ins.word & 0xff80_03ff == 0xd100_03ff
                    || matches!(s.ins.mnemonic.as_str(), "adr" | "adrp")
                    || self.private_frame_transfer(s)
                    || (s.ins.op == Op::Load
                        && s.outputs
                            .iter()
                            .any(|&(_, id)| self.facts.fixed_slot_addresses.contains(&id)))
                {
                    continue;
                }
                return None;
            }
            join
        } else {
            entry
        };
        let mut context = [false; 7];
        let mut fixed_spec = None;
        for i in entry.ops.clone().take(24) {
            let s = &self.g.steps[i];
            match s.ins.flow {
                Flow::Jump(addr) | Flow::Call(addr) => {
                    if s.read(0).map(|id| self.analysis.root(id)) != Some(0)
                        || self.g.index.contains_key(&addr)
                        || s.outputs
                            .iter()
                            .any(|&(r, id)| r != MEM && self.g.uses[id as usize] != 0)
                    {
                        return None;
                    }
                    let target_id = m.unique(addr)?;
                    let target = m.md.methods.get(target_id)?;
                    let arity = target.parameters.len();
                    let zero = *context.get(arity)?;
                    let hidden = (arity + 1) as Reg;
                    let args = if let Some((slot, spec)) = fixed_spec {
                        if slot != hidden {
                            return None;
                        }
                        self.closed_parent(caller.declaring_type, addr, spec)?;
                        if arity == 0 {
                            String::new()
                        } else {
                            let ty = m.typedef(caller.declaring_type).parent_type;
                            let closed = crate::specialize::class_signature(m, ty, target_id)?;
                            if m.param_mask(&closed) != m.param_mask(target) {
                                return None;
                            }
                            self.forwarded_arguments(s, &closed)?
                        }
                    } else {
                        let bare = i == 0 && matches!(s.ins.flow, Flow::Jump(_));
                        let direct = direct_base(m, caller.declaring_type, target);
                        let ignores = if arity > 0 && direct.is_none() {
                            Graph::unused_context
                        } else {
                            Graph::ignores_context
                        };
                        if !zero
                            && (!bare && matches!(s.ins.flow, Flow::Jump(_))
                                || !ignores(m, addr, hidden))
                        {
                            return None;
                        }
                        if zero || bare {
                            direct.or_else(|| {
                                inlined_parent(m, caller.declaring_type, target, addr, !zero)
                            })?;
                        } else {
                            direct?;
                        }
                        self.forwarded_arguments(s, target)?
                    };
                    return Some((i, format!(" : base({args})")));
                }
                Flow::Next => {}
                _ => return None,
            }
            let mut slot = false;
            // A closed parent's MethodInfo may occupy any register after
            // the arguments. Do not ignore a second load or an overwritten
            // context even when the loaded SSA value has no managed uses.
            for (n, zero) in context.iter_mut().enumerate() {
                let reg = n as Reg + 1;
                if let Some(id) = s.written(reg) {
                    if fixed_spec.is_some_and(|(r, _)| r == reg) {
                        return None;
                    }
                    *zero = null_context((s.ins.word & !31) | 1);
                    if self.facts.fixed_specs.contains(&id) && self.g.uses[id as usize] == 0 {
                        if fixed_spec.is_some() {
                            return None;
                        }
                        fixed_spec = Some((reg, *self.facts.specs.get(&id)?));
                        slot = true;
                    }
                }
            }
            if slot {
                continue;
            }
            // Copies, NOP, or sub sp,sp,#imm.
            if copy(s.ins.word)
                || s.ins.word & 0xff80_03ff == 0xd100_03ff
                // FMOV S/D register saves do not affect the receiver or
                // an integer argument. Arithmetic stays in the body.
                || matches!(s.ins.word & !0x3ff, 0x1e204000 | 0x1e604000)
            {
                continue;
            }
            // Only compiler saves proven private and dead by the stack
            // planner may precede the initializer. Field stores must stay put.
            if !self.private_frame_transfer(s) {
                return None;
            }
        }
        None
    }

    pub(super) fn forwarding_constructor(
        &self,
        s: &Step,
        allocated: Id,
        ty: i32,
        target_id: usize,
    ) -> Option<Forward> {
        let Flow::Call(addr) = s.ins.flow else {
            return None;
        };
        let m = self.model;
        let info = m.info(ty as u32)?;
        let owner = info.definition?;
        let d = m.md.types.get(owner as usize)?;
        if m.unique(addr) != Some(target_id)
            || info.kind != 0x12
            || info.by_ref
            || d.generic_container != -1
            || d.flags & 0x80 != 0
            || d.method_count > 512
        {
            return None;
        }
        let parent = m.md.methods.get(target_id)?;
        direct_base(m, owner, parent)?;
        if !parent.parameters.is_empty() {
            return self.forwarded_allocation(s, allocated, owner, addr, parent);
        }
        // The original sequence must pass a null hidden argument just as
        // the thunk does. No intervening effects, escaping stores or calls.
        let mut allocated_here = false;
        let mut context = None;
        for step in self.g.steps[..self.at].iter().rev().take(12) {
            if step.written(0) == Some(allocated) {
                allocated_here = true;
                break;
            }
            if !copy(step.ins.word) {
                return None;
            }
            if context.is_none() && step.written(1).is_some() {
                context = Some(null_context(step.ins.word));
            }
        }
        if !allocated_here || context != Some(true) {
            return None;
        }
        let start = d.method_start as usize;
        let end = d.method_start.checked_add(d.method_count)? as usize;
        let mut ctors =
            m.md.methods
                .get(start..end)?
                .iter()
                .enumerate()
                .filter(|(_, f)| f.name == ".ctor");
        // Keep an existing unambiguous no-arg overload. Integer
        // reconstruction requires the type to have exactly one constructor.
        let mut empty = ctors.clone().filter(|(_, f)| f.parameters.is_empty());
        let (index, ctor) = if let Some(item) = empty.next() {
            if empty.next().is_some() {
                return None;
            }
            item
        } else {
            // Preserve a verified no-arg initialization and its explicit
            // assignment when present. Otherwise test the full body of an
            // exact reference overload before requiring a single scalar ctor.
            if let Some(f) = self.reference_initializer(allocated, ty, owner, addr, s) {
                return Some(f);
            }
            let item = ctors.next()?;
            if ctors.next().is_some() {
                return None;
            }
            item
        };
        let id = start + index;
        if ctor.declaring_type != owner
            || !instance(m, ctor)
            || (ctor.flags & 7 != 6 && m.md.methods[self.id].declaring_type != owner)
        {
            return None;
        }
        if !ctor.parameters.is_empty() {
            if s.outputs
                .iter()
                .any(|&(r, v)| r != MEM && self.g.uses[v as usize] != 0)
            {
                return None;
            }
            return self.integer_initializer(allocated, ty, id, addr);
        }
        empty_thunk(m, id, addr)?;
        Some(Forward::Empty)
    }
}

impl Writer<'_> {
    // IL2CPP can resolve a private string literal between object_new and
    // .ctor(string). Only absorb that publication into the constructor
    // argument when the allocation and both helper results are exact.
    pub(super) fn constructor_literal(&self, s: &Step, c: &Code) -> Option<String> {
        let (object, ty, line) = self.allocation?;
        let slot = s.read(0)?;
        self.facts.literal_slots.get(&slot)?;
        let text = self.facts.slots.get(&slot)?;
        let result = s.written(0)?;
        if c.body.len() != line
            || self.g.uses[result as usize] != 1
            || self.g.uses[slot as usize] != 1
            || s.outputs
                .iter()
                .any(|&(r, id)| r != 0 && r != MEM && self.g.uses[id as usize] != 0)
            || !text.starts_with('"')
            || text.contains(['\u{85}', '\u{2028}', '\u{2029}'])
        {
            return None;
        }
        let m = self.model;
        let Flow::Call(pc) = s.ins.flow else {
            return None;
        };
        let h = m.helpers.get(&pc)?;
        if h.args != 1 || !h.returns || m.unique(pc).is_some() {
            return None;
        }
        // No memory effect may intervene between allocation and resolution.
        let alloc = self.g.steps[..self.at]
            .iter()
            .rev()
            .take(8)
            .find(|step| step.written(MEM).is_some())?;
        if alloc.written(0) != Some(object) || s.read(MEM)? != alloc.written(MEM)? {
            return None;
        }
        let mut arg = None;
        let mut receiver = None;
        let mut null_context = false;
        for op in self.g.steps[self.at + 1..].iter().take(7) {
            if self.g.index.contains_key(&op.ins.pc) {
                return None;
            }
            match op.ins.word {
                0xd503201f => (),
                0xaa0003e1 if arg.is_none() && op.read(0) == Some(result) => {
                    let id = op.written(1)?;
                    if self.g.uses[id as usize] != 1 {
                        return None;
                    }
                    arg = Some(id);
                }
                w if w & 0xffe0ffff == 0xaa0003e0 && receiver.is_none() => {
                    let id = op.written(0)?;
                    if self.analysis.root(id) != object {
                        return None;
                    }
                    receiver = Some(id);
                }
                0xaa1f03e2 | 0x2a1f03e2 | 0x52800002 | 0xd2800002 if !null_context => {
                    null_context = true
                }
                _ => {
                    let Flow::Call(target) = op.ins.flow else {
                        return None;
                    };
                    let method = m.md.methods.get(m.unique(target)?)?;
                    let [p] = method.parameters.as_slice() else {
                        return None;
                    };
                    let f = m.info(p.type_index as u32)?;
                    let owner = m.info(ty as u32)?;
                    return (op.read(1)? == arg?
                        && op.read(0)? == receiver?
                        && op.read(MEM)? == s.written(MEM)?
                        && null_context
                        && instance(m, method)
                        && f.kind == 14
                        && !f.by_ref
                        && !owner.by_ref
                        && owner.kind == 0x12
                        && owner.definition == Some(method.declaring_type)
                        && m.typedef(method.declaring_type).generic_container == -1)
                        .then(|| text.clone());
                }
            }
        }
        None
    }
}

#[cfg(test)]
pub(super) mod tests;
