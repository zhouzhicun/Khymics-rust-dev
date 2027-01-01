//! Resolve an indirect managed call from its receiver, dispatch slot and hidden argument.
use super::*;
mod branches;
mod headers;
mod joined;
mod loop_slot;
mod outgoing;
mod receiver;
mod records;
mod scheduled;
pub(crate) use outgoing::Outgoing;
mod forward;
mod tails;
mod values;

#[cfg(test)]
#[path = "indirect_tests.rs"]
mod tests;

pub(super) enum Slot {
    Offset(Option<bool>),
    Constant(u16),
    Loaded(Id),
}

#[derive(Clone, Copy)]
struct Interface {
    object: Id,
    method: usize,
    class: Id,
    ty: i32,
    // Computed slots and joined metadata both require the full inline
    // offset proof and a known register-only signature.
    strict: bool,
}

/// A managed enum uses the integer ABI of its sole underlying field. Check
/// the metadata and physical layout independently before using that field
/// in the register proof. The displayed signature keeps the declared type.
pub(crate) fn enum_storage(m: &Model<'_>, index: i32) -> Option<i32> {
    let info = m.info(index as u32)?;
    let d = m.md.types.get(info.definition? as usize)?;
    if info.kind != 0x11 || info.by_ref || d.bitfield & 3 != 3 || d.generic_container != -1 {
        return None;
    }
    // layout::width verifies exactly one nonstatic integral field, no
    // overlap and consistency with the registered size and member offsets.
    let width = crate::layout::width(m, info)?;
    let fields =
        m.md.fields
            .get(d.field_start as usize..d.field_start.checked_add(d.field_count)? as usize)?;
    let value = fields.iter().find(|f| f.name == "value__")?;
    let data = m.info(value.type_index as u32)?;
    (!data.by_ref
        && data.attributes & 0x50 == 0
        && matches!(data.kind, 4..=11)
        && crate::layout::width(m, data) == Some(width))
    .then_some(value.type_index)
}

pub(super) use crate::specialize::register_call;

/// Integer argument preparation can be scheduled after the pair load.
/// These instructions neither trap nor access memory. They stay in the
/// emitted program, and the normal private-use checks still cover both
/// loaded values (including the hidden argument).
pub(super) fn integer_argument(s: &Step) -> bool {
    matches!(
        s.ins.mnemonic.as_str(),
        "and"
            | "orr"
            | "eor"
            | "bic"
            | "uxtb"
            | "uxth"
            | "sxtb"
            | "sxth"
            | "sxtw"
            | "lsl"
            | "lsr"
            | "asr"
            | "ubfx"
            | "sbfx"
            | "cmp"
            | "cmn"
            | "tst"
            | "cset"
            | "csetm"
            | "csel"
            | "cinc"
            | "madd"
            | "msub"
            | "bfi"
    ) && s.ins.memory.is_none()
        && s.inputs
            .iter()
            .chain(&s.outputs)
            .all(|&(r, _)| r < SP || r == crate::graph::FLAGS)
}

/// The literal fact comes from a fixed address in a read-only segment.
/// Unlike a general LDR, it cannot alias the receiver or dispatch data.
pub(super) fn argument_step(s: &Step, facts: &Facts) -> bool {
    match s.ins.mnemonic.as_str() {
        "mov" | "movz" | "movn" | "movk" | "fmov" | "movi" | "add" | "sub" | "adr" | "adrp"
        | "nop" => true,
        "ldr" | "ldur" => {
            s.ins
                .operands
                .first()
                .filter(|r| r.starts_with(['s', 'd']))
                .and_then(|r| reg(r))
                .and_then(|r| s.written(r))
                .is_some_and(|id| facts.derefs.contains_key(&id))
                && s.ins
                    .memory
                    .as_ref()
                    .is_some_and(|m| m.index.is_none() && !m.writeback && !m.post_index)
        }
        _ => false,
    }
}

impl Analysis {
    pub(crate) fn virtual_at_offset(m: &Model<'_>, ty: i32, offset: i64) -> Option<usize> {
        let off = u32::try_from(offset.checked_sub(layout(m.md.version)?.vtable)?).ok()?;
        if off % 16 != 0 {
            return None;
        }
        Self::virtual_method(m, ty, off / 16)
    }

    pub(super) fn virtual_method(m: &Model<'_>, ty: i32, slot: u32) -> Option<usize> {
        let info = m.info(ty as u32)?;
        let d = m.md.types.get(info.definition? as usize)?;
        let mid = if d.flags & 0x20 != 0 {
            // Interface slots are relative to the declaring interface, not
            // indices in the concrete type's dispatch array.
            let mut found = (d.method_start..d.method_start + d.method_count).filter(|&i| {
                m.md.methods
                    .get(i as usize)
                    .is_some_and(|f| u32::from(f.slot) == slot && f.flags & 0x10 == 0)
            });
            let index = found.next()?;
            if found.next().is_some() {
                return None;
            }
            index as usize
        } else {
            if slot >= d.vtable_count {
                return None;
            }
            let token = *m
                .md
                .vtable_methods
                .get(d.vtable_start.checked_add(slot)? as usize)?;
            if m.md.version > 24 && token & 1 == 0 {
                return None;
            }
            let index = (token & 0x1fff_ffff) >> u32::from(m.md.version > 24);
            match token >> 29 {
                3 => index as usize,
                6 => m.native.method_spec(index)? as usize,
                _ => return None,
            }
        };
        let method = m.md.methods.get(mid)?;
        (method.flags & 0x50 == 0x40 && u32::from(method.slot) == slot).then_some(mid)
    }
    /// Verify the inline form klass->vtable[entry.offset + slot].
    /// The equality edge must compare entry.type with the same interface
    /// used by the fallback helper, and the offset must be the adjacent
    /// 32-bit field. A scaled index alone could refer to a different slot.
    pub(super) fn indexed_slot(
        &self,
        g: &Graph,
        block: usize,
        subscript: Id,
        slot: Slot,
        interface: Id,
        klass: Id,
    ) -> Option<()> {
        use crate::graph::{FLAGS, MEM};
        let fast = &g.blocks[block];
        let [pred] = fast.preds[..] else {
            return None;
        };
        let search = &g.blocks[pred];
        let branch = &g.steps[search.ops.end - 1];
        let Flow::Conditional(target) = branch.ins.flow else {
            return None;
        };
        let equal = match branch.ins.mnemonic.as_str() {
            "b.eq" => target,
            "b.ne" => branch.ins.pc.checked_add(4)?,
            _ => return None,
        };
        if equal != fast.start {
            return None;
        }
        let flags = branch.read(FLAGS)?;
        let cmp = g.steps[search.ops.clone()]
            .iter()
            .rev()
            .find(|s| s.written(FLAGS) == Some(flags))?;
        if cmp.ins.mnemonic != "cmp"
            || cmp.ins.operands.len() != 2
            || !cmp.ins.operands.iter().all(|o| o.starts_with('x'))
        {
            return None;
        }
        let pair = [self.root(op_id(cmp, 0)?), self.root(op_id(cmp, 1)?)];
        let class = if pair[0] == interface {
            pair[1]
        } else if pair[1] == interface {
            pair[0]
        } else {
            return None;
        };
        let field = self.loads.get(&class)?;
        // The cursor is seeded from this receiver's Il2CppClass.interfaceOffsets
        // and advances by one Il2CppRuntimeInterfaceOffsetPair per iteration.
        let cursor = search.phis.iter().find(|p| p.id == field.root)?;
        let [(_, left), (_, right)] = cursor.args[..] else {
            return None;
        };
        if field.index.is_some()
            || ![(left, right), (right, left)].iter().any(|&(start, back)| {
                let seed = self.origin(start);
                let step = self.origin(back);
                seed.index.is_none()
                    && seed.offset.checked_add(field.offset) == Some(0)
                    && step.root == cursor.id
                    && step.offset == 16
                    && step.index.is_none()
                    && self
                        .loads
                        .get(&seed.root)
                        .is_some_and(|a| a.root == klass && a.offset == 176 && a.index.is_none())
            })
        {
            return None;
        }

        let read = g.steps[search.ops.clone()]
            .iter()
            .rev()
            .find(|s| s.outputs.iter().any(|&(_, id)| id == class))?;
        let find = |id| {
            g.steps[fast.ops.clone()]
                .iter()
                .rev()
                .find(|s| s.outputs.iter().any(|&(_, written)| written == id))
        };
        let offset_id = if let Slot::Offset(extension) = slot {
            if extension != Some(true)
                && (extension.is_some()
                    || !matches!(find(subscript)?.ins.mnemonic.as_str(), "ldrsw" | "ldursw"))
            {
                return None;
            }
            subscript
        } else {
            let add = find(subscript)?;
            let ops = &add.ins.operands;
            if add.ins.mnemonic != "add" || ops.len() != 3 {
                return None;
            }
            match slot {
                Slot::Constant(k) if literal(&ops[2]) == Some(i64::from(k)) => op_id(add, 1)?,
                Slot::Loaded(id) if ops.iter().all(|r| r.starts_with('w')) => {
                    let (x, y) = (op_id(add, 1)?, op_id(add, 2)?);
                    if x == id {
                        y
                    } else if y == id {
                        x
                    } else {
                        return None;
                    }
                }
                _ => return None,
            }
        };
        let index = find(self.root(offset_id))?;
        if !matches!(
            index.ins.mnemonic.as_str(),
            "ldr" | "ldur" | "ldrsw" | "ldursw"
        ) || stack::layout(&index.ins) != Some((4, 1))
            || index
                .ins
                .memory
                .as_ref()
                .is_none_or(|m| m.writeback || m.post_index)
            || index.written(reg(index.ins.operands.first()?)?)? != self.root(offset_id)
            || index.read(MEM)? != read.read(MEM)?
        {
            return None;
        }
        let offset = self.memory(index, 0, 4)?;
        (field.root == offset.root
            && field.index == offset.index
            && field.offset.checked_add(8) == Some(offset.offset))
        .then_some(())
    }

    /// Il2Cpp's interface lookup can either return the pair directly or join
    /// an inline search. In the latter case, also require the same receiver,
    /// slot and pair stride on the fast side of the phi.
    fn interfaces(&mut self, g: &Graph, m: &Model<'_>, facts: &Facts) -> HashMap<Id, Interface> {
        let mut found = HashMap::new();
        let Some(layout) = layout(m.md.version) else {
            return found;
        };
        if !g.steps.iter().any(|s| {
            s.ins.flow == Flow::CallIndirect
                || s.ins.flow == Flow::JumpIndirect && s.read(30).is_some()
        }) {
            return found;
        }
        let initialized = std::cell::OnceCell::new();
        let mut constants = HashMap::new();

        for s in &g.steps {
            let ops = &s.ins.operands;
            if matches!(s.ins.mnemonic.as_str(), "mov" | "movz")
                && ops.len() == 2
                && let Some(dst) = reg(&ops[0]).and_then(|r| s.written(r))
                && let Some(value) = match ops[1].as_str() {
                    "wzr" | "xzr" => Some(0),
                    text => literal(text).and_then(|i| u16::try_from(i).ok()),
                }
            {
                constants.insert(dst, u32::from(value));
            }
            if let Flow::Call(pc) = s.ins.flow
                && m.helpers
                    .get(&pc)
                    .is_some_and(|h| h.name == "il2cpp_codegen_get_interface_invoke_data")
                && let (Some(rx), Some(klass), Some(arg), Some(out)) =
                    (s.read(0), s.read(1), s.read(2), s.written(0))
                && !self
                    .class(klass)
                    .zip(facts.joined_classes.get(&self.root(klass)))
                    .is_some_and(|(known, &joined)| known != joined)
                && let Some(t) = self
                    .class(klass)
                    .or_else(|| facts.joined_classes.get(&self.root(klass)).copied())
                    .or_else(|| {
                        if facts.specs.is_empty() || !matches!(m.md.version, 29 | 31 | 39) {
                            return None;
                        }
                        let inits = initialized.get_or_init(|| {
                            context::Initializers::collect(self, g, |pc| {
                                m.helpers.get(&pc).is_some_and(|h| {
                                    h.name == "il2cpp_codegen_init_class"
                                        && h.returns
                                        && h.args == 1
                                })
                            })
                        });
                        let (spec, slot) = inits.source(self, facts, klass)?;
                        let ctx = crate::layout::context_type(m, spec, slot)?;
                        let ty = ctx.declaration;
                        self.context_classes.insert(self.root(klass), ctx);
                        Some(ty)
                    })
                && let Some(d) = m
                    .info(t as u32)
                    .and_then(|v| v.definition)
                    .and_then(|i| m.md.types.get(i as usize))
                && d.flags & 0x20 != 0
                && let Some(&slot) = constants.get(&self.root(arg))
                && let Some(id) = Self::virtual_method(m, t, slot)
            {
                found.insert(
                    out,
                    Interface {
                        object: self.root(rx),
                        method: id,
                        class: self.root(klass),
                        ty: t,
                        strict: facts.joined_classes.contains_key(&self.root(klass)),
                    },
                );
            }
        }
        if found.is_empty() {
            return found;
        }
        for phi in g.blocks.iter().flat_map(|b| &b.phis) {
            let [(lp, left), (rp, right)] = phi.args[..] else {
                continue;
            };
            for (slow, fast, from) in [(left, right, rp), (right, left, lp)] {
                let Some(&lookup) = found.get(&self.root(slow)) else {
                    continue;
                };
                let a = self.origin(fast);
                let slot = m.md.methods[lookup.method].slot;
                let Some((subscript, 4, extension)) = a.index else {
                    continue;
                };
                let indexed = a.offset != layout.vtable + 16 * i64::from(slot);
                let strict = self.context_classes.contains_key(&lookup.class) || lookup.strict;
                let extra = if indexed {
                    Slot::Constant(slot)
                } else {
                    Slot::Offset(extension)
                };
                if let Some(object) = self.loads.get(&a.root)
                    && object.offset == 0
                    && object.index.is_none()
                    && object.root == lookup.object
                    && (!strict || !indexed || extension == Some(true))
                    && (!indexed || a.offset == layout.vtable)
                    && ((!strict && !indexed)
                        || from.is_some_and(|b| {
                            self.indexed_slot(g, b, subscript, extra, lookup.class, a.root)
                                .is_some()
                        }))
                {
                    found.insert(
                        phi.id,
                        Interface {
                            strict: lookup.strict || indexed,
                            ..lookup
                        },
                    );
                    break;
                }
            }
        }
        found
    }
    fn dispatch(
        &mut self,
        m: &Model<'_>,
        s: &Step,
        facts: &Facts,
        interfaces: &HashMap<Id, Interface>,
    ) -> Option<usize> {
        let target = self.root(op_id(s, 0)?);
        let load = self.loads.get(&target)?;
        if load.index.is_some() {
            return None;
        }
        if load.offset == 0
            && let Some(lookup) = interfaces.get(&load.root)
            && self.root(s.read(0)?) == lookup.object
        {
            let mid = lookup.method;
            let method = &m.md.methods[mid];
            // Slot zero and immediate-offset fast paths need the closed
            // signature too. VAR can change both the register bank of an
            // argument and the type propagated from the managed result.
            let mut auto_pair = false;
            let specialized = if let Some(ctx) = self.context_classes.get(&lookup.class) {
                let signature =
                    crate::specialize::class_call(m, ctx.declaration, mid, &ctx.arguments);
                if signature.is_some() {
                    signature
                } else {
                    let (sig, size) = crate::specialize::interface_result(
                        m,
                        ctx.declaration,
                        mid,
                        &ctx.arguments,
                    )?;
                    if size != 16
                        || s.ins.flow != Flow::CallIndirect
                        || s.written(0).is_none()
                        || s.written(1).is_none()
                    {
                        return None;
                    }
                    auto_pair = true;
                    Some(sig)
                }
            } else if register_call(m, method) {
                None
            } else {
                let closed = crate::specialize::interface_signature(m, lookup.ty, mid);
                if lookup.strict && closed.is_none() {
                    return None;
                }
                closed
            };
            let signature = specialized.as_ref().unwrap_or(method);
            let mask = m.param_mask(signature);
            let hidden = (mask & 255).count_ones() as u8;
            let inputs = s
                .inputs
                .iter()
                .fold(0u128, |mask, &(r, _)| mask | crate::graph::bit(r));
            if inputs & mask != mask || !self.confirm_pair(s, *load, hidden) {
                return None;
            }
            if auto_pair {
                self.auto_pairs.insert(s.ins.pc);
            }
            if let Some(signature) = specialized {
                self.specialized
                    .insert(s.ins.pc, (signature, String::new()));
            }
            return Some(mid);
        }
        if load.offset == 0
            && !facts.specs.contains_key(&load.root)
            && let Some(&method) = facts.methods.get(&load.root)
        {
            // MethodInfo.methodPointer at offset zero. The hidden argument
            // must be the same MethodInfo, not just some code pointer.
            if s.read(Self::hidden(m, method)?)
                .is_some_and(|v| self.root(v) == load.root)
            {
                return Some(method);
            }
        }
        let l = layout(m.md.version)?;
        let base = self.loads.get(&load.root)?;
        if base.offset != 0 || base.index.is_some() || base.root != self.root(s.read(0)?) {
            return None;
        }
        let ty = self.ty(base.root)?;
        if !reference(m, m.info(ty as u32)?) {
            return None;
        }
        let off = load.offset.checked_sub(l.vtable)?;
        if off < 0 || off % 16 != 0 {
            return None;
        }
        let slot = u32::try_from(off / 16).ok()?;
        let method = if matches!(m.info(ty as u32)?.kind, 0x14 | 0x1d) {
            let mid = Self::virtual_method(m, m.core_array()?, slot)?;
            let f = m.md.methods.get(mid)?;
            let d = m.md.types.get(f.declaring_type as usize)?;
            // The runtime may add interface entries after this prefix.
            // Bind only inherited, public Object slots, never an array helper.
            if !matches!(m.image(mid), "mscorlib.dll" | "System.Private.CoreLib.dll")
                || d.namespace != "System"
                || d.name != "Object"
                || f.flags & 0x457 != 0x46
                || !register_call(m, f)
            {
                return None;
            }
            mid
        } else {
            Self::virtual_method(m, ty, slot).or_else(|| {
                if s.ins.flow == Flow::JumpIndirect {
                    abstract_slots::declaration(m, ty, slot)
                } else {
                    None
                }
            })?
        };
        // Require the companion MethodInfo* from the very same slot.
        if !self.confirm_pair(s, *load, Self::hidden(m, method)?) {
            return None;
        }
        Some(method)
    }
    fn hidden(m: &Model<'_>, mid: usize) -> Option<u8> {
        let n = (m.param_mask(m.md.methods.get(mid)?) & 255).count_ones() as u8;
        (n < 8).then_some(n)
    }
    /// The trailing MethodInfo is a hidden ABI input. Remember the pair
    /// here, before register refinement can remove that input from the call.
    pub(super) fn confirm_pair(&mut self, s: &Step, a: Origin, r: u8) -> bool {
        let Some((target, hidden)) = self.checked_pair(s, a, r) else {
            return false;
        };
        if self.root(target) == target {
            self.dispatch_reads.insert(s.ins.pc, (target, hidden));
        }
        true
    }

    pub(super) fn checked_pair(&self, s: &Step, a: Origin, r: u8) -> Option<(Id, Id)> {
        if r >= 8 || !generic::private_target(s, r) {
            return None;
        }
        let (target, hidden) = (op_id(s, 0)?, s.read(r)?);
        let b = self.loads.get(&self.root(hidden))?;
        if a.root != b.root || a.index != b.index || a.offset.checked_add(8) != Some(b.offset) {
            return None;
        }
        Some((target, hidden))
    }

    #[cfg(test)]
    pub(crate) fn consumed_dispatch(
        &self,
        g: &Graph,
        facts: &Facts,
    ) -> std::collections::HashSet<Id> {
        self.dispatch_plan(g, facts).0
    }

    /// Retire only a complete, observed pair on the straight-line path to
    /// a bound BLR or tail BR. Other reads, writes, barriers and control transfers end
    /// the window. The hidden input may already have been pruned by ABI
    /// refinement. No stand-alone dead load is evidence for elimination.
    pub(crate) fn dispatch_plan(
        &self,
        g: &Graph,
        facts: &Facts,
    ) -> (std::collections::HashSet<Id>, std::collections::HashSet<Id>) {
        let mut consumed = std::collections::HashSet::new();
        let mut scheduled = std::collections::HashSet::new();
        if self.dispatch_reads.is_empty() {
            return (consumed, scheduled);
        }
        for (bi, block) in g.blocks.iter().enumerate() {
            let mut single = None;
            let mut pair = None;
            // A single LDP consumes the class pointer once. A compiler
            // can load the same pair as two LDRs, in either order.
            let mut first_base = None;
            let mut preceding = None;
            let mut moved = None;
            for idx in block.ops.clone() {
                let s = &g.steps[idx];
                if matches!(s.ins.flow, Flow::CallIndirect | Flow::JumpIndirect)
                    && let Some(&(target, hidden)) = self.dispatch_reads.get(&s.ins.pc)
                    && self.calls.contains_key(&s.ins.pc)
                    && op_id(s, 0) == Some(target)
                    && let Some((a, b)) = pair
                    && let Some(other) = if a == target {
                        Some(b)
                    } else if b == target {
                        Some(a)
                    } else {
                        None
                    }
                    && g.uses[target as usize] == 1
                    && (if hidden == other {
                        g.uses[hidden as usize]
                            == u32::from(s.inputs.iter().any(|&(_, v)| v == hidden))
                    } else {
                        moved == Some((other, hidden))
                            && g.uses[other as usize] == 1
                            && g.uses[hidden as usize] == 0
                    })
                {
                    consumed.extend([target, other]);
                    // Only a private paired vtable read can absorb the
                    // preceding class pointer. The call still uses the object.
                    if let Some((class, reads)) = preceding
                        && g.uses[class as usize] == reads
                        && let Some(slot) = self.loads.get(&target)
                        && slot.root == class
                        && slot.offset > 0
                        && slot.index.is_none()
                        && let Some(obj) = self.loads.get(&class)
                        && obj.offset == 0
                        && obj.index.is_none()
                        && s.read(0).is_some_and(|r| self.root(r) == obj.root)
                    {
                        consumed.insert(class);
                    }
                }
                if matches!(s.ins.flow, Flow::CallIndirect | Flow::JumpIndirect)
                    && let Some(&reads) = self.dispatch_reads.get(&s.ins.pc)
                    && self.calls.contains_key(&s.ins.pc)
                    && self
                        .loads
                        .get(&reads.0)
                        .is_some_and(|slot| !consumed.contains(&slot.root))
                    && let Some(ids) = self.scheduled_virtual(g, bi, idx, reads, facts)
                {
                    for id in ids {
                        if consumed.insert(id) {
                            scheduled.insert(id);
                        }
                    }
                }
                let op = s.ins.mnemonic.as_str();
                let dest = |n: usize| {
                    s.ins
                        .operands
                        .get(n)
                        .filter(|name| name.starts_with('x'))
                        .and_then(|r| reg(r))
                        .and_then(|r| s.written(r))
                };
                if op == "mov"
                    && pair.is_some()
                    && let Some(src) = op_id(s, 1)
                    && pair.is_some_and(|(a, b)| src == a || src == b)
                    && let Some(dst) = dest(0)
                    && self.copies.get(&dst) == Some(&src)
                {
                    moved = Some((src, dst));
                }
                if argument_step(s, facts)
                    // A private dispatch chain can also span pure integer
                    // argument setup and immutable GOT loads. The loads of
                    // the *contents* of mutable slots must still end it.
                    // All intervening instructions remain in the output.
                    || ((single.is_some() || pair.is_some())
                        && (integer_argument(s)
                            || (s.ins.op == crate::arm64::Op::Load
                                && dest(0).is_some_and(|id| facts.fixed_slot_addresses.contains(&id)))))
                    || self.tail_restores.contains(&s.ins.pc)
                    || matches!(
                        s.ins.mnemonic.as_str(),
                        "fadd" | "fsub" | "fdiv" | "fmul" | "fcmp" | "fcsel"
                    ) && block.ops.clone().next_back().is_some_and(|i| {
                        g.steps[i].ins.flow == Flow::JumpIndirect
                            && self.calls.contains_key(&g.steps[i].ins.pc)
                    })
                {
                    continue;
                }
                pair = None;
                preceding = None;
                moved = None;
                if s.ins
                    .memory
                    .as_ref()
                    .is_some_and(|mem| !mem.writeback && mem.index.is_none())
                {
                    // A separate read can be scheduled between the class
                    // load and either an LDP or two consecutive LDRs.
                    // Retain that read. Dropping the class load also needs
                    // proof that null cannot fault before the intervening read.
                    let scheduled = || {
                        if idx < block.ops.start + 2 {
                            return None;
                        }
                        let [class, between] = &g.steps[idx - 2..idx] else {
                            return None;
                        };
                        if class.ins.word & 0xffff_fc00 != 0xf940_0000
                            || between.ins.word & 0xffc0_0000 != 0xf940_0000
                        {
                            return None;
                        }
                        let id = class.written((class.ins.word & 31) as u8)?;
                        let base = reg(&s.ins.memory.as_ref()?.base)?;
                        (s.read(base) == Some(id)
                            && self.checked_receiver(g, bi, self.loads.get(&id)?.root))
                        .then_some(id)
                    };
                    match op {
                        "ldr" | "ldur" => {
                            let current = dest(0);
                            let base = s
                                .ins
                                .memory
                                .as_ref()
                                .and_then(|mem| reg(&mem.base))
                                .and_then(|r| s.read(r));
                            pair = single.zip(current);
                            // Count only direct users. A MOV alias could
                            // escape, even if it has the same tracked root.
                            preceding = first_base.filter(|&v| Some(v) == base).map(|v| (v, 2));
                            first_base = single.filter(|&v| Some(v) == base).or_else(scheduled);
                            single = current;
                            continue;
                        }
                        "ldp" => {
                            preceding = scheduled().or(single).map(|v| (v, 1));
                            pair = dest(0).zip(dest(1));
                        }
                        _ => {}
                    }
                }
                single = None;
                first_base = None;
            }
        }
        (consumed, scheduled)
    }
    pub(super) fn bind_calls(&mut self, g: &Graph, m: &Model<'_>, facts: &Facts, method: usize) {
        let interfaces = self.interfaces(g, m, facts);
        let frames = std::cell::OnceCell::new();
        for (i, s) in g.steps.iter().enumerate() {
            if s.ins.flow == Flow::CallIndirect
                && let Some(id) = self
                    .dispatch(m, s, facts, &interfaces)
                    .or_else(|| self.stack_dispatch(g, m, i, &interfaces, &frames))
            {
                self.calls.insert(s.ins.pc, id);
            }
        }
        if !interfaces.is_empty() {
            self.interface_values(g, m, &interfaces, facts);
        }
        let tails = self.generic_calls(g, m, facts);
        // Tail arguments can originate in an earlier virtual or delegate
        // result. Finish binding and propagating nonterminal calls before
        // deciding which incoming registers remain unavailable at BR.
        let pending = self.bind_delegates(g, m);
        self.bind_checked_virtuals(g, m);
        self.direct_results(g, m, facts);
        if !self.calls.is_empty() || !self.specialized.is_empty() {
            self.solve(g, m, method, facts)
        }
        // The initial spill pass cannot assume a calling convention at BLR.
        // Once a managed virtual pair is known, a register-only signature
        // cannot overwrite an unescaped local. Repeat the bounded forward
        // proof once. Keep the physical stack read and only recover its type.
        if !self.dispatch_reads.is_empty() {
            let proven = stack::reference_spills(g, m, |s| {
                let pc = s.ins.pc;
                self.dispatch_reads.contains_key(&pc)
                    && !self.specialized.contains_key(&pc)
                    && self.calls.get(&pc).is_some_and(|&id| {
                        let callee = &m.md.methods[id];
                        callee.flags & 0x50 == 0x40
                            && m.md
                                .types
                                .get(callee.declaring_type as usize)
                                .is_some_and(|d| d.generic_container == -1)
                            && register_call(m, callee)
                    })
            });
            // The per-block budget may omit an earlier proof when more
            // spills remain live. Each successful path is valid independently.
            let before = self.reference_spills.len();
            self.reference_spills.extend(proven);
            if before != self.reference_spills.len() {
                self.solve(g, m, method, facts);
            }
        }
        if self.receiver_types(g, m, facts) {
            self.solve(g, m, method, facts);
        }
        if self.unboxed_references(g, m) {
            self.solve(g, m, method, facts);
        }
        self.rebind_virtuals(g, m, method, facts);
        if self.bind_joined_classes(g, m, method) {
            self.solve(g, m, method, facts);
        }
        if self.retry_delegates(g, m, pending) {
            self.solve(g, m, method, facts);
        }
        self.bind_tails(g, m, facts, &interfaces, method, tails);
        self.bind_branch_calls(g, m, method);
        self.bind_shared_refs(g, m, facts, method);
        self.embedded_callbacks(g, m, method);
        if self.record_virtuals(g, m) {
            self.solve(g, m, method, facts);
        }
    }
}
