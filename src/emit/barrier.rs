//! Elide only the card mark already implied by a managed reference
//! assignment. Keep independent uses of the address and value.
use super::*;
mod fluent;
mod forward;
use crate::{graph::Block, infer::Access};

/// Walk only exact byte-address transformations. The inputs are SSA ids, so
/// an old base updated by a pre/post-index instruction need not still occupy
/// the same register. The original memory access remains in the output.
fn same_slot(
    prior: &[Step],
    mut left: (Id, i64),
    mut right: (Id, i64),
    root: impl Fn(Id) -> Id,
) -> bool {
    left.0 = root(left.0);
    right.0 = root(right.0);
    for s in prior.iter().rev().take(256) {
        if left == right {
            return true;
        }
        if left.0 == right.0 {
            return false;
        }
        let Some(&(r, id)) = s
            .outputs
            .iter()
            .find(|(_, v)| *v == left.0 || *v == right.0)
        else {
            continue;
        };
        let ins = &s.ins;
        let (base, delta) = if ins.word & 0x9f80_0000 == 0x9100_0000
            && matches!(ins.mnemonic.as_str(), "add" | "sub")
        {
            let delta = i64::from((ins.word >> 10) & 4095) << (12 * ((ins.word >> 22) & 1));
            (
                ((ins.word >> 5) & 31) as Reg,
                if ins.mnemonic == "add" { delta } else { -delta },
            )
        } else if let Some(mem) = &ins.memory
            && mem.writeback
            && mem.index.is_none()
            && reg(&mem.base) == Some(r)
            && matches!(ins.mnemonic.as_str(), "ldr" | "str" | "ldp" | "stp")
            && !ins
                .operands
                .iter()
                .take_while(|a| !a.starts_with('['))
                .any(|a| reg(a) == Some(r))
        {
            (r, mem.offset)
        } else {
            return false;
        };
        let dst = if id == left.0 { &mut left } else { &mut right };
        let (Some(input), Some(offset)) = (s.read(base), dst.1.checked_add(delta)) else {
            return false;
        };
        *dst = (root(input), offset);
    }
    left == right
}

fn indexed_slot(store: &Step, add: &Step) -> bool {
    let inputs = |s: &Step| -> Option<(Id, Id)> {
        let a = s.read(((s.ins.word >> 5) & 31) as Reg)?;
        let b = s.read(((s.ins.word >> 16) & 31) as Reg)?;
        Some((a, b))
    };
    inputs(store).is_some_and(|x| Some(x) == inputs(add))
}

#[derive(Default)]
pub(super) struct StaticBarriers(std::collections::HashMap<usize, u16>);
impl StaticBarriers {
    pub(super) fn absorb(&self, i: usize, code: &mut Code) -> bool {
        let Some(&bytes) = self.0.get(&i) else {
            return false;
        };
        code.folded_bytes = code.folded_bytes.saturating_add(bytes);
        true
    }
}

impl Writer<'_> {
    // A TypeDef-level element may be absent for string[] and object[].
    // Recover the actual element from the registered SZARRAY, including
    // its by-reference flag and any constructed generic arguments.
    pub(super) fn reference_array_store(&self, s: &Step, n: usize) -> bool {
        self.analysis
            .access(self.model, s, n, 8)
            .is_some_and(|location| self.reference_slot(location))
    }

    pub(super) fn reference_slot(&self, location: Access) -> bool {
        let Access::Index {
            base, member: None, ..
        } = location
        else {
            return false;
        };
        self.reference_array(base)
    }

    pub(super) fn reference_array(&self, base: Id) -> bool {
        self.analysis
            .array_element_address(self.model, base)
            .and_then(|address| self.model.native.type_at(address))
            .is_some_and(|t| {
                crate::infer::reference(self.model, t)
                    && crate::layout::closed_element(self.model, t)
            })
    }

    // A tail transfer can follow the callee-save epilogue. Only pass
    // restores already proven private and redundant by the frame plan.
    fn private_restore(&self, s: &Step) -> bool {
        if !matches!(s.ins.mnemonic.as_str(), "ldr" | "ldp")
            || !s
                .ins
                .memory
                .as_ref()
                .is_some_and(|m| m.base == "sp" && m.index.is_none())
            || self.stack.get(&s.ins.pc).is_none()
        {
            return false;
        }
        let Some((8, count)) = crate::stack::layout(&s.ins) else {
            return false;
        };
        (0..count).all(|n| {
            s.ins
                .operands
                .get(n)
                .and_then(|v| reg(v))
                .is_some_and(|r| matches!(r, 19..=30 | 40..=47))
                && self.stack.action(s.ins.pc, n) == crate::stack::Action::Drop
        })
    }

    pub(super) fn dirty(&self, block: &Block, index: usize) -> Option<(Id, bool)> {
        let call = &self.g.steps[index];
        let (target, tail) = match call.ins.flow {
            Flow::Call(t) => (t, false),
            Flow::Jump(t)
                if block.ops.end == index + 1
                    && !self.g.index.contains_key(&t)
                    && self.model.return_mask(self.id) == 0
                    && self.model.unique(t).is_none() =>
            {
                (t, true)
            }
            _ => return None,
        };
        if !self.model.helpers.get(&target).is_some_and(|h| {
            h.name == "il2cpp_codegen_write_barrier_dirty" && h.args == 1 && !h.returns
        }) || call
            .outputs
            .iter()
            .any(|&(r, id)| r != MEM && self.g.uses[id as usize] != 0)
        {
            return None;
        }
        Some((call.read(0)?, tail))
    }

    // After a managed reference store IL2CPP may fetch the storage pointer
    // again for the card mark. Require the same exact TypeInfo slot on both
    // sides. The managed static field cannot alias the metadata cell or the
    // class header. There must be no other write, call, or unaccounted load.
    fn reload(&self, b: &Block, i: usize, slot: Id, tail: bool) -> Option<(Id, Id, bool)> {
        use crate::guard::class::pointer;
        let mut ops = self.g.steps[b.ops.start..i]
            .iter()
            .rev()
            .take(16)
            .filter(|s| {
                // Scheduling a fixed metadata address does not change the
                // class or storage. Leave the computation and all its uses
                // in place. Ordinary and mutable loads still stop matching.
                !(matches!(s.ins.mnemonic.as_str(), "nop" | "adrp")
                    || tail && self.private_restore(s)
                    || pointer(s)
                        .is_some_and(|(id, _, _)| self.facts.fixed_slot_addresses.contains(&id)))
            });
        let last = ops.next()?;
        let (load, expected, delta) =
            if last.ins.word & 0xffc0_0000 == 0x9100_0000 && last.written(0) == Some(slot) {
                let base = last.read(((last.ins.word >> 5) & 31) as Reg)?;
                (ops.next()?, base, i64::from((last.ins.word >> 10) & 4095))
            } else {
                (last, slot, 0)
            };
        let (storage, klass, offset) = pointer(load)?;
        if storage != expected
            || offset != crate::infer::statics_offset(self.model.md.version)?
            || self.g.uses[storage as usize] != 1
            || self.g.uses[slot as usize] != 1
        {
            return None;
        }
        let after = ops.next()?;
        let (k, _, _) = pointer(after)?;
        if klass != k {
            return None;
        }
        let va = self.facts.class_slots.get(&klass)?;
        let store = ops.next()?;
        let mem = store.ins.memory.as_ref()?;
        let r = reg(&mem.base)?;
        let write = store.written(MEM)?;
        if !matches!(store.ins.mnemonic.as_str(), "str" | "stur")
            || !store.ins.operands.first()?.starts_with('x')
            || reg(&store.ins.operands[0]) == Some(r)
            || mem.index.is_some()
            || mem.writeback
            || mem.post_index
            || mem.offset != delta
            || self.stack.get(&store.ins.pc).is_some()
            || after.read(MEM)? != write
            || load.read(MEM)? != write
            || (!tail && self.g.steps[i].read(MEM)? != write)
        {
            return None;
        }
        let Access::Static(_, field) = self.analysis.access(self.model, store, 0, 8)? else {
            return None;
        };
        if !crate::infer::reference(self.model, self.model.info(field.ty as u32)?) {
            return None;
        }
        let mut before =
            ops.filter(|s| !matches!(s.ins.mnemonic.as_str(), "mov" | "movz" | "movn" | "movk"));
        let input = store.read(MEM)?;
        let value = reg(&store.ins.operands[0]).and_then(|r| store.read(r));
        // An ordinary load supplying the value may be scheduled between
        // the class and storage loads. Leave the value read in place.
        let mut nonlocal = false;
        let mut next_address = || {
            let op = before.next()?;
            if let Some((out, _, _)) = pointer(op)
                && Some(out) == value
                && op.read(MEM)? == input
            {
                nonlocal = true;
                before.next()
            } else {
                Some(op)
            }
        };
        let prior = next_address()?;
        let (base, class, off) = pointer(prior)?;
        if base != store.read(r)? || off != offset || prior.read(MEM)? != input {
            return None;
        }
        if let Some(old) = next_address() {
            if pointer(old)?.0 != class
                || self.facts.class_slots.get(&class)? != va
                || old.read(MEM)? != input
            {
                return None;
            }
        } else {
            // The initialization diamond may reload the class on just
            // its slow edge. Require the very same fixed TypeInfo slot
            // on every incoming edge. A matching rendered type is not
            // evidence of class address identity.
            nonlocal = true;
            let phi = b.phis.iter().find(|p| p.id == class)?;
            if phi.args.len() < 2
                || phi.args.len() != b.preds.len()
                || !phi
                    .args
                    .iter()
                    .all(|(pred, id)| pred.is_some() && self.facts.class_slots.get(id) == Some(va))
            {
                return None;
            }
        }
        Some((storage, slot, nonlocal))
    }

    // A static field already has a printable owner before rendering.
    // Account for the helper argument using exactly the same proof that
    // removes the call, including epilogue restores on a tail transfer.
    pub(super) fn static_barriers(
        &self,
        covered: &mut std::collections::HashMap<Id, u32>,
    ) -> StaticBarriers {
        let mut folded = StaticBarriers::default();
        if self.facts.classes.is_empty() {
            return folded;
        }
        for b in &self.g.blocks {
            for i in b.ops.clone() {
                self.static_arguments(&self.g.steps[i], covered);
                let Some((slot, tail)) = self.dirty(b, i) else {
                    continue;
                };
                if self.facts.class_slots.len() >= 2
                    && let Some((storage, arg, nonlocal)) = self.reload(b, i, slot, tail)
                {
                    // Both definitions have one use, and can coincide.
                    covered.insert(storage, 1);
                    covered.insert(arg, 1);
                    // Non-adjacent class and area loads materialize an
                    // extra address temporary. Only count the fixed text.
                    let credit = if nonlocal {
                        "Native.ldr8(Native.TypeInfo(typeof()))".len() as u16
                    } else {
                        0
                    };
                    folded.0.insert(i, credit);
                } else if let Some((store, _)) = self.paired_store(b, i, slot, tail)
                    && matches!(
                        self.analysis.access(self.model, store, 0, 8),
                        Some(Access::Static(..))
                    )
                {
                    *covered.entry(slot).or_default() += 1;
                    folded.0.insert(i, 0);
                }
            }
        }
        folded
    }

    // A pre-indexed store gives the runtime barrier the field address.
    // Treat the original receiver as a managed reference only when that
    // exact address has no other readers or live-out uses.
    pub(super) fn barrier_writeback(&self, index: usize, address: Id) -> bool {
        if self.g.uses[address as usize] != 1 {
            return false;
        }
        let b = self.g.blocks.partition_point(|b| b.ops.end <= index);
        let Some(block) = self.g.blocks.get(b) else {
            return false;
        };
        for i in (index + 1..block.ops.end).take(8) {
            if let Some((slot, _)) = self.dirty(block, i) {
                return slot == address;
            }
        }
        false
    }

    pub(super) fn paired_barrier(&self, block: &Block, index: usize, c: &mut Code) -> bool {
        let Some((slot, tail)) = self.dirty(block, index) else {
            return false;
        };
        let Some((store, scaled)) = self.paired_store(block, index, slot, tail) else {
            return false;
        };
        if !scaled
            && let Some(line) = c.body.last_mut()
            && let Some(replacement) = self.fluent_store(store, &self.g.steps[index], line)
        {
            *line = replacement;
        }
        if scaled {
            // The pointer expression itself may be large. Only count
            // the fixed helper text, once per elided array card mark.
            if matches!(self.analysis.access(self.model,store,0,8),
                Some(Access::Index{base,..}) if self.analysis.inferred_vector(base))
            {
                c.vector_savings = c
                    .vector_savings
                    .saturating_add("Native.il2cpp_codegen_write_barrier_dirty();".len() as u16);
            } else {
                c.indexed_marks = c.indexed_marks.saturating_add(1);
            }
        }
        true
    }

    // A primitive write to another field on a managed object neither
    // publishes a reference nor reaches a safepoint. Require the actual
    // member access and the exact byte interval, including writebacks.
    fn scalar_store_range(&self, s: &Step) -> Option<(Id, std::ops::Range<i64>)> {
        if s.ins.op != Op::Store || self.stack.get(&s.ins.pc).is_some() {
            return None;
        }
        let (bytes, count) = crate::stack::layout(&s.ins)?;
        let (object, start) = self.analysis.fixed_location(s)?;
        if object != 0 && !self.reference_base(object) {
            return None;
        }
        if start < 16 || !(1..=2).contains(&count) {
            return None;
        }
        let primitive = |f: &crate::infer::Field| -> Option<()> {
            let info = self.model.info(f.ty as u32)?;
            if info.by_ref {
                return None;
            }
            let storage = if info.kind == 0x11 {
                self.model
                    .info(crate::infer::enum_storage(self.model, f.ty)? as u32)?
            } else {
                info
            };
            (matches!(storage.kind, 2..=13)
                && crate::layout::width(self.model, storage)? == f.width)
                .then_some(())
        };
        // An STP changes two independent members. A condensed write
        // may cover several complete scalar fields. Reject any unknown
        // lane, padding, partial field, reference or foreign receiver.
        for n in 0..count {
            let offset = start.checked_add(bytes * n as i64)?;
            match self.analysis.access(self.model, s, n, bytes) {
                Some(Access::Member(id, f))
                    if id == object && f.offset == offset && f.width == bytes =>
                {
                    primitive(&f)?;
                    self.managed_access(s, n, bytes)?;
                }
                Some(Access::Nested(id, _, f)) if id == object && f.width == bytes => {
                    // The nested classifier checked the byte range in
                    // its parent. Its own offset is relative to that parent.
                    primitive(&f)?;
                    self.managed_access(s, n, bytes)?;
                }
                None if count == 1 => {
                    let span = self.analysis.span(self.model, s, n, bytes)?;
                    if span.root != object
                        || span.delta != 0
                        || span.fields.len() < 2
                        || span.fields.first()?.offset != offset
                    {
                        return None;
                    }
                    for field in &span.fields {
                        primitive(field)?;
                    }
                }
                _ => return None,
            }
        }
        Some((object, start..start.checked_add(bytes * count as i64)?))
    }

    fn reference_base(&self, id: Id) -> bool {
        self.analysis
            .ty(id)
            .and_then(|ty| self.model.info(ty as u32))
            .is_some_and(|t| !t.by_ref && crate::infer::reference(self.model, t))
    }

    fn paired_store(
        &self,
        block: &Block,
        index: usize,
        slot: Id,
        tail: bool,
    ) -> Option<(&Step, bool)> {
        let call = &self.g.steps[index];
        // Keep the stores in their original order. Do not cross reads,
        // calls, other references, or a break in the memory SSA chain.
        // An external B itself has no implicit MEM input.
        let mut reaching = if tail { None } else { Some(call.read(MEM)?) };
        let mut scalars = Vec::new();
        let mut prior = self.g.steps[block.ops.start..index].iter().rev();
        let store = loop {
            let s = prior.next()?;
            if matches!(
                s.ins.mnemonic.as_str(),
                "mov" | "movz" | "movn" | "movk" | "add" | "sub" | "nop"
            ) || (s.ins.op == Op::Copy
                && s.ins.mnemonic == "fmov"
                && s.read(MEM).is_none()
                && s.written(MEM).is_none())
                || tail && self.private_restore(s)
            {
                continue;
            }
            let written = s.written(MEM)?;
            if reaching.is_some_and(|id| id != written) {
                return None;
            }
            let Some(range) = self.scalar_store_range(s) else {
                break s;
            };
            if scalars.len() >= 8 {
                return None;
            }
            scalars.push(range);
            reaching = Some(s.read(MEM)?);
        };
        // An entire value type may have been copied from the stack in
        // one vector register. Its sole reference can lie inside a nested
        // field. Match the actual unboxed byte address, not the field name.
        if !tail
            && scalars.is_empty()
            && let Some((pc, ty, 16)) = self.last_record_store
            && store.ins.pc == pc
        {
            let mem = store.ins.memory.as_ref()?;
            let r = reg(&mem.base).filter(|&r| r < crate::graph::SP)?;
            let delta = crate::layout::reference_offset(self.model, ty, 16)??;
            // The matched assignment may be an array element or a receiver field.
            let (_, start) = self.analysis.fixed_location(store)?;
            if start.checked_add(delta)? % 8 != 0 {
                return None;
            }
            let offset = mem.offset.checked_add(delta)?;
            return same_slot(
                &self.g.steps[..index],
                (store.read(r)?, offset),
                (slot, 0),
                |id| self.analysis.root(id),
            )
            .then_some((store, false));
        }
        if !scalars.is_empty() {
            let (root, start) = self.analysis.fixed_location(store)?;
            let end = start.checked_add(8)?;
            if start < 16
                || !matches!(
                    self.analysis.access(self.model, store, 0, 8)?,
                    Access::Member(id, f) if id == root && f.offset == start && f.width == 8
                )
                // A store to this very object already established that
                // it is non-null. A different base must have a completed
                // allocation and constructor. For two managed references,
                // even equality cannot make disjoint byte ranges alias.
                || scalars.iter().any(|(id, r)| {
                    r.start < end && r.end > start || *id != root && (!self.constructed.contains(id) || !self.reference_base(root))
                })
            {
                return None;
            }
        }
        if !matches!(store.ins.mnemonic.as_str(), "str" | "stur")
            || !store
                .ins
                .operands
                .first()
                .is_some_and(|r| r.starts_with('x'))
            || self.stack.get(&store.ins.pc).is_some()
        {
            return None;
        }
        let mem = store.ins.memory.as_ref()?;
        let r = reg(&mem.base).filter(|&r| r < crate::graph::SP)?;
        let base = store.read(r)?;
        if mem.index.is_some() {
            // A STR [base, index] may be immediately followed by an ADD
            // for the barrier. Require the same unscaled X inputs at both
            // instructions as well as the same post-store memory version.
            let add = self.g.steps.get(index.checked_sub(1)?)?;
            return (store.ins.word & 0xffe0_fc00 == 0xf820_6800
                && add.ins.word & 0xffe0_fc00 == 0x8b00_0000
                && add.written(0) == Some(slot)
                && indexed_slot(store, add)
                && self.reference_array_store(store, 0)
                && self.managed_access(store, 0, 8).is_some())
            .then_some((store, false));
        }
        if (mem.post_index && !mem.writeback)
            || reg(&store.ins.operands[0]) == Some(r)
            || (mem.writeback && store.written(r).is_none())
        {
            return None;
        }
        // Pre-index accesses the new address, post-index accesses the old
        // one. same_slot also walks the base writeback definition itself.
        let offset = if mem.post_index { 0 } else { mem.offset };
        // Use the same binding and materialization checks as memory(). A raw
        // store, unknown root or value field is not proof.
        // Static fields use a runtime storage pointer. A matching class or
        // field name alone cannot identify that pointer: same_slot below
        // must still prove identity with the actual address passed in x0.
        let (_, ty) = self.managed_access(store, 0, 8)?;
        let reference = match self.analysis.access(self.model, store, 0, 8) {
            Some(Access::Member(..) | Access::Nested(..) | Access::Static(..)) => {
                self.model.info(ty as u32).is_some_and(|t| {
                    crate::infer::reference(self.model, t)
                        || self.analysis.shared_variable(self.model, t)
                        // An 8-byte value can wrap a single reference. The
                        // managed assignment already marks exactly this word
                        // only if the complete layout proves offset zero.
                        || self.last_record_store == Some((store.ins.pc, ty, 8))
                            && crate::layout::reference_offset(self.model, ty, 8) == Some(Some(0))
                })
            }
            Some(Access::Index { .. }) => self.reference_array_store(store, 0),
            _ => false,
        };
        if !reference {
            return None;
        }
        if same_slot(&self.g.steps[..index], (base, offset), (slot, 0), |id| {
            self.analysis.root(id)
        }) {
            // A pre-index writeback can itself supply the exact card
            // address for an inferred T[] element. Reuse the same fixed
            // helper allowance as for a separately scaled address.
            let indexed = matches!(self.analysis.access(self.model,store,0,8),
                Some(Access::Index{base,..}) if self.analysis.inferred_vector(base));
            return Some((store, indexed));
        }
        (self.analysis.indexed_element_address(store, slot) && self.reference_array_store(store, 0))
            .then_some((store, true))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{helpers::Helper, infer::Analysis, input::Inputs};

    const DIRTY: Helper = Helper::new("il2cpp_codegen_write_barrier_dirty", 1, false);
    fn source(sequence: &[u32], helper: Option<Helper>, reference: bool, live: bool) -> String {
        fixture(sequence, helper, reference, live, false, false)
    }
    fn fixture(
        sequence: &[u32],
        helper: Option<Helper>,
        reference: bool,
        live: bool,
        static_field: bool,
        extra_scalar: bool,
    ) -> String {
        typed_fixture(
            sequence,
            helper,
            reference,
            live,
            static_field,
            extra_scalar,
            false,
        )
    }
    fn typed_fixture(
        sequence: &[u32],
        helper: Option<Helper>,
        reference: bool,
        live: bool,
        static_field: bool,
        extra_scalar: bool,
        same_type: bool,
    ) -> String {
        let mut elf = crate::native::tests::example();
        elf[0x480..0x48b].copy_from_slice(b"Example.dll");
        // Three type slots for System.Object, this class and Int64.
        elf[0x698..0x6a0].copy_from_slice(&0x120000u64.to_le_bytes());
        elf[0x6a8..0x6b0].copy_from_slice(&0x0a0000u64.to_le_bytes());
        if static_field {
            elf[if reference { 0x688 } else { 0x6a8 }] |= 0x10; // FIELD_ATTRIBUTE_STATIC
            elf[0x780..0x788].copy_from_slice(&0x2000_0003u64.to_le_bytes()); // TypeInfo #1
        }
        if extra_scalar {
            elf[0x6f4..0x6f8].copy_from_slice(&24u32.to_le_bytes());
            elf[0x6f8..0x6fc].copy_from_slice(&32u32.to_le_bytes());
        }
        let pair = Inputs {
            elf,
            metadata: crate::metadata::tests::fixture(31, 4),
        };
        let mut model = Model::load(&pair).unwrap();
        if extra_scalar {
            let mut f = model.md.fields[0].clone();
            f.name = "Number".into();
            f.type_index = 2;
            model.md.fields.insert(1, f.clone());
            f.name = "Other".into();
            model.md.fields.insert(2, f);
            model.md.types[0].field_count = 3;
        }
        model.md.types[0].byval_type = 1;
        model.md.fields[0].type_index = if reference { 0 } else { 2 };
        model.md.methods[0].parameters[0].type_index = i32::from(same_type);
        model.md.methods[0].return_type = 2;
        let mut words = vec![0xaa1e03f3u32]; // save LR
        if static_field {
            words.extend([
                0xd0ffffe8, // adrp x8, 0
                0xf943c108, // ldr x8,[x8,#0x780]
                0xf9405d00, // ldr x0,[x8,#184] (static storage)
            ]);
        }
        words.extend_from_slice(sequence);
        let target = 0x2400 + words.len() as u64 * 4;
        words.push(0x94000100); // bl .+0x400
        if !live {
            words.push(0xd2800000);
        } // overwrite clobbered x0
        words.extend([0xaa1303fe, 0xd65f03c0]); // restore LR, return
        if let Some(h) = helper {
            model.helpers.insert(target, h);
        }
        let data: Vec<_> = words.into_iter().flat_map(u32::to_le_bytes).collect();
        let graph = Graph::build(0x2000, &data, |a| model.call_mask(a), 1).unwrap();
        let facts = crate::usage::analyze(&graph, &model);
        let analysis = Analysis::new(&graph, &model, 0, &facts);
        super::super::render(&model, &graph, 0, facts, analysis)
            .unwrap()
            .0
    }

    const STORE: u32 = 0xf9000801; // str x1,[x0,#16]
    const ADD: u32 = 0x91004000; // add x0,x0,#16
    #[test]
    fn static_reference_needs_the_same_storage_and_offset() {
        let src =
            |seq: &[u32], reference, live| fixture(seq, Some(DIRTY), reference, live, true, false);
        for seq in [
            &[STORE, ADD][..],
            &[ADD, 0xf9000001], // store through a computed address
            &[0xf8010c01],      // str x1,[x0,#16]!
        ] {
            let text = src(seq, true, false);
            assert!(
                text.contains("Example.Field =") && !text.contains(DIRTY.name),
                "{seq:x?} {text}"
            );
        }
        for seq in [
            &[STORE, 0x91006000][..],         // another offset
            &[0xf9405d09, STORE, 0x91004120], // same class, separate storage load into x9
            &[STORE, 0xf940000a, ADD],        // intervening read
            &[0xf9000c01, 0x91006000],        // undeclared field
        ] {
            let text = src(seq, true, false);
            assert!(text.contains(DIRTY.name), "{seq:x?} {text}");
        }
        let exact = src(&[0xf8010c01], true, false);
        assert!(
            !exact.contains("Native.ldr8") && !exact.contains("Native.TypeInfo"),
            "{exact}"
        );
        let live = src(&[0xf8010c01], true, true);
        assert!(
            live.contains(DIRTY.name) && live.contains("Native.ldr8"),
            "{live}"
        );
        let integer = src(&[STORE, ADD], false, false);
        assert!(
            integer.contains("Example.Field =") && integer.contains(DIRTY.name),
            "{integer}"
        );
        assert!(src(&[STORE, ADD], true, true).contains(DIRTY.name));
    }
    #[test]
    fn reload_requires_exact_static_cell_and_adjacent_memory_versions() {
        // The new ADRP supplies both reloads of the TypeInfo slot.
        let run = |middle: &[u32], reference, live| {
            // x8 already holds the first class. Use the same fixed address
            // in both chains, with different registers for their results.
            let mut seq = vec![0xd0ffffe9, 0xf943c128, 0xf9405d00, STORE];
            seq.extend_from_slice(middle);
            fixture(&seq, Some(DIRTY), reference, live, true, false)
        };
        let matched = [0xf943c128, 0xf9405d00, ADD];
        let src = run(&matched, true, false);
        assert!(
            src.contains("Example.Field =") && !src.contains(DIRTY.name),
            "{src}"
        );
        let scheduled = run(&[0x9000000a, 0xf943c128, 0xf9405d00, ADD], true, false);
        assert!(!scheduled.contains(DIRTY.name), "{scheduled}");
        for seq in [
            &[0xf943c528, 0xf9405d00, ADD][..],         // other slot
            &[0xf943c128, 0xf9406100, ADD],             // different class member
            &[0xf943c128, 0xf9405d00, 0x91006000],      // another field
            &[0xf900001f, 0xf943c128, 0xf9405d00, ADD], // intervening store
            &[0xf940000a, 0xf943c128, 0xf9405d00, ADD], // unaccounted read
            &[0x14000001, 0xf943c128, 0xf9405d00, ADD], // another block
            &[0xf943c128, 0xf9405d00, 0x11004000],      // truncated address
        ] {
            assert!(run(seq, true, false).contains(DIRTY.name), "{seq:x?}");
        }
        assert!(run(&matched, false, false).contains(DIRTY.name));
        assert!(run(&matched, true, true).contains(DIRTY.name));
    }

    #[test]
    fn reloaded_static_store_can_take_a_class_phi_from_one_exact_slot() {
        let render = |slot, prior, read, other| {
            fixture(
                &[
                    0xd0ffffe9, // adrp x9, 0
                    0xf943c128, // ldr x8, [x9, #0x780]
                    0xb5000041, // cbnz x1, join
                    slot, prior, // load static storage from phi
                    STORE, read, 0xf9405d00, other,
                ],
                Some(DIRTY),
                true,
                false,
                true,
                false,
            )
        };
        let class = 0xf943c128;
        let area = 0xf9405d00;
        let text = render(class, area, class, ADD);
        assert!(
            text.contains("Example.Field =") && !text.contains(DIRTY.name),
            "{text}"
        );
        for text in [
            render(0xf943c528, area, class, ADD), // one incoming slot differs
            render(class, 0xf9406100, class, ADD), // wrong storage member
            render(class, area, 0xf943c528, ADD), // reload uses another slot
            render(class, area, class, 0x91006000), // different card address
        ] {
            assert!(text.contains(DIRTY.name), "{text}");
        }
    }

    #[test]
    fn reload_accepts_a_scheduled_read_of_the_actual_stored_value() {
        let render = |read| {
            fixture(
                &[
                    0xd0ffffe9, 0xf943c128, read, 0xf9405d00, STORE, 0xf943c128, 0xf9405d00, ADD,
                ],
                Some(DIRTY),
                true,
                false,
                true,
                false,
            )
        };
        let source = render(0xf9400021); // ldr x1, [x1]
        assert!(
            source.contains("Example.Field =") && !source.contains(DIRTY.name),
            "{source}"
        );
        assert!(
            source.contains("Native.ldr8("),
            "the read must remain: {source}"
        );
        assert!(render(0xf9000021).contains(DIRTY.name)); // str x1, [x1]
        assert!(render(0xf9400022).contains(DIRTY.name)); // ldr x2, [x1]
    }

    #[test]
    fn both_halves_of_intervening_pair_must_be_complete_primitive_fields() {
        let src = |stp| fixture(&[STORE, stp, ADD], Some(DIRTY), true, false, false, true);
        let text = src(0xa901fc1f); // stp xzr, xzr, [x0, #24]
        assert!(
            text.contains("this.Number")
                && text.contains("this.Other")
                && !text.contains(DIRTY.name),
            "{text}"
        );
        for word in [
            0xa9017c1f, // pair includes the reference slot
            0xa9027c1f, // second lane unknown
            0xa901fc3f, // base x1
            0x29037c1f, // two partial four-byte writes
        ] {
            assert!(src(word).contains(DIRTY.name), "{word:x}");
        }
    }

    #[test]
    fn card_mark_can_follow_a_disjoint_primitive_member_of_this() {
        let src = |words: &[u32]| fixture(words, Some(DIRTY), true, false, false, true);
        let code = src(&[STORE, 0xf9000c1f, ADD]);
        assert!(
            code.contains("this.Number =")
                && code.contains("this.Field =")
                && !code.contains(DIRTY.name),
            "{code}"
        );
        for seq in [
            &[STORE, 0xf9400c08, ADD][..],    // read
            &[STORE, 0xb900181f, ADD],        // partial primitive
            &[STORE, 0xf9000c1f, 0x91006000], // mismatched mark
            &[STORE, 0xf9000c3f, ADD],        // other receiver
            &[STORE, 0xb900101f, ADD],        // overlaps reference
        ] {
            assert!(src(seq).contains(DIRTY.name), "{seq:x?}");
        }
    }

    #[test]
    fn fields_on_an_argument_must_use_the_same_proven_object() {
        let run = |extra, mark| {
            typed_fixture(
                &[0xf9000820, extra, mark],
                Some(DIRTY),
                true,
                false,
                false,
                true,
                true,
            )
        };
        // arg.Field = this; arg.Number = 0; mark(&arg.Field)
        let code = run(0xf9000c3f, 0x91004020);
        assert!(
            code.contains("arg.Field =")
                && code.contains("arg.Number =")
                && !code.contains(DIRTY.name),
            "{code}"
        );
        for code in [
            run(0xb900183f, 0x91004020), // partial write
            run(0xf9000c3f, 0x91004000), // mark on another object
            run(0xf9000c1f, 0x91004020), // unrelated unproven receiver
            run(0xb900103f, 0x91004020), // overlapping write
            run(0xf9400c28, 0x91004020), // intervening load
        ] {
            assert!(code.contains(DIRTY.name), "{code}");
        }
    }

    #[test]
    fn exact_member_slot_only() {
        for seq in [&[STORE, ADD][..], &[ADD, 0xf9000001], &[0xf900081f, ADD]] {
            let src = source(seq, Some(DIRTY), true, false);
            assert!(
                src.contains("this.Field =") && !src.contains(DIRTY.name),
                "{src}"
            );
        }
        for seq in [
            &[STORE, 0x91006000][..],  // wrong offset
            &[STORE, 0x91004020],      // different object
            &[STORE, 0x11004000],      // truncated W address
            &[STORE, 0xf940000a, ADD], // intervening read
            &[STORE, 0xf9000c01, ADD], // intervening write
            &[STORE, 0x14000001, ADD], // another block
            &[0xf9000c01, 0x91006000], // matching address but no field
            &[0xf9000800, ADD],        // value/base overlap
            &[0xf9000be1, 0x910043e0], // stack slot
        ] {
            let src = source(seq, Some(DIRTY), true, false);
            assert!(src.contains(DIRTY.name), "{seq:x?} {src}");
        }
        let raw = source(&[0xf9000c01, 0x91006000], Some(DIRTY), true, false);
        assert!(raw.contains("Native.str8") && raw.contains(DIRTY.name));
    }
    #[test]
    fn keep_unknown_or_observed_calls() {
        let seq = [STORE, ADD];
        assert!(source(&seq, None, true, false).contains("Native.Call"));
        assert!(source(&seq, Some(DIRTY), false, false).contains(DIRTY.name));
        assert!(source(&seq, Some(DIRTY), true, true).contains(DIRTY.name));
        for h in [
            Helper {
                returns: true,
                ..DIRTY
            },
            Helper { args: 2, ..DIRTY },
            Helper {
                name: "unknown_operation",
                ..DIRTY
            },
        ] {
            assert!(source(&seq, Some(h), true, false).contains(h.name));
        }
    }
    #[test]
    fn pre_uses_updated_address_and_post_uses_original_address() {
        const PRE: u32 = 0xf8010c01; // str x1,[x0,#16]!
        const POST: u32 = 0xf8008401; // str x1,[x0],#8
        for seq in [
            &[PRE][..],
            &[0xaa0003e8, 0xf8010d01, 0xaa0803e0], // copy the updated x8 into x0
            &[ADD, POST, 0xd1002000],              // recover the original address by subtracting 8
        ] {
            let src = source(seq, Some(DIRTY), true, false);
            assert!(
                src.contains("this.Field = arg;") && !src.contains(DIRTY.name),
                "{seq:x?} {src}"
            );
        }
        for seq in [
            &[PRE, ADD][..],           // address now points past the member
            &[ADD, POST],              // x0 points to the following field
            &[0xf8010c00],             // data register overlaps writeback base
            &[0xf8010fe1, 0x910003e0], // SP
            &[0xf8216801],             // indexed store
        ] {
            let src = source(seq, Some(DIRTY), true, false);
            assert!(src.contains(DIRTY.name), "{seq:x?} {src}");
        }
    }
    fn transfer(seq: &[u32], array: Option<u64>, tail: bool, returns: bool) -> String {
        sample_transfer(seq, array, tail, returns, false)
    }
    fn sample_transfer(
        seq: &[u32],
        array: Option<u64>,
        tail: bool,
        returns: bool,
        storage: bool,
    ) -> String {
        let mut elf = crate::native::tests::example();
        elf[0x480..0x48b].copy_from_slice(b"Example.dll");
        // object or array element, Example, void, SZARRAY of type 0
        for (addr, bits) in [
            (0x688, array.unwrap_or(0x1c0000)),
            (0x698, 0x120000),
            (0x6a8, 0x10000),
            (0x6b0, 0x680),
        ] {
            elf[addr..addr + 8].copy_from_slice(&bits.to_le_bytes());
        }
        if storage {
            elf[0x688] |= 0x10;
            elf[0x780..0x788].copy_from_slice(&0x2000_0003u64.to_le_bytes());
        }
        let input = Inputs {
            elf,
            metadata: crate::metadata::tests::fixture(31, 4),
        };
        let mut model = Model::load(&input).unwrap();
        model.md.types[0].byval_type = 1;
        model.md.fields[0].type_index = 0;
        model.md.methods[0].parameters[0].type_index = if array.is_some() { 3 } else { 0 };
        model.md.methods[0].return_type = if returns { 0 } else { 2 };
        let mut words = if tail { Vec::new() } else { vec![0xaa1e03f3] }; // preserve LR
        words.extend_from_slice(seq);
        let target = 0x2400 + 4 * words.len() as u64;
        model.helpers.insert(target, DIRTY);
        if tail {
            words.push(0x14000100)
        } else {
            words.extend([0x94000100, 0xaa1303fe, 0xd65f03c0])
        }
        let bytes = words
            .into_iter()
            .flat_map(u32::to_le_bytes)
            .collect::<Vec<_>>();
        let graph = Graph::build(
            0x2000,
            &bytes,
            |pc| model.call_mask(pc),
            model.return_mask(0),
        )
        .unwrap();
        let facts = crate::usage::analyze(&graph, &model);
        let analysis = Analysis::new(&graph, &model, 0, &facts);
        super::super::render(&model, &graph, 0, facts, analysis)
            .unwrap()
            .0
    }

    #[test]
    fn static_barrier_counts_uses_across_epilogue_and_address_arithmetic() {
        const PRE: u32 = 0xf8010c01;
        const SAVE: u32 = 0xa9bf7bfd;
        const POP: u32 = 0xa8c17bfd;
        let run = |ops: &[u32], tail| {
            let mut seq = vec![0xd0ffffe8, 0xf943c108, 0xf9405d00];
            seq.extend_from_slice(ops);
            sample_transfer(&seq, None, tail, false, true)
        };
        for seq in [
            &[SAVE, PRE, POP][..],
            &[STORE, ADD],
            &[ADD, 0xf9000001],
            &[PRE, 0xd503201f],
            &[0xaa0003e9, 0xf8010d21, 0xaa0903e0], // updated x9 passed in x0
        ] {
            let text = run(seq, true);
            assert!(
                text.contains("Example.Field = arg;") && !text.contains("Native."),
                "{seq:x?} {text}"
            );
        }
        for seq in [
            &[PRE, 0x91002000][..], // wrong barrier address
            &[PRE, 0xf940000a],     // intervening read
            &[PRE, 0xb900000a],     // partial overwrite
            &[STORE, ADD, 0x91000400],
        ] {
            let text = run(seq, true);
            assert!(
                text.contains(DIRTY.name) && text.contains("Native.ldr8"),
                "{seq:x?} {text}"
            );
        }
        // Independent use of either the old or the updated pointer.
        for seq in [&[0xf9000020, PRE][..], &[ADD, 0xf9000020, 0xf9000001]] {
            let text = run(seq, true);
            assert!(
                text.contains("Native.ldr8") && !text.contains(DIRTY.name),
                "{seq:x?} {text}"
            );
        }
    }
    #[test]
    fn a_private_d_register_restore_and_register_copy_are_not_safepoints() {
        const SAVE_D8: u32 = 0xfc1f0fe8;
        const POP_D8: u32 = 0xfc4107e8;
        const MOVE_S8: u32 = 0x1e204008;
        for ops in [&[STORE, ADD, MOVE_S8][..], &[SAVE_D8, STORE, ADD, POP_D8]] {
            let code = transfer(ops, None, true, false);
            assert!(
                code.contains("this.Field = arg;") && !code.contains(DIRTY.name),
                "{code}"
            );
        }
        for ops in [
            &[STORE, ADD, POP_D8][..],
            &[SAVE_D8, STORE, ADD, 0xfc4107e9],
            &[STORE, ADD, 0x9e660000],
        ] {
            let code = transfer(ops, None, true, false);
            assert!(code.contains(DIRTY.name), "{code}");
        }
    }

    #[test]
    fn scaled_array_writes_allow_header_offset_on_either_side_of_add() {
        // x9 = x1 + header, x8 = x1 + 8 * x2, store through x8 + 32.
        let run = |head, addr| {
            transfer(
                &[head, 0x8b020c28, 0xf9001100, addr],
                Some(0x1c0000),
                true,
                false,
            )
        };
        let good = run(0x91008029, 0x8b020d20);
        assert!(!good.contains(DIRTY.name), "{good}");
        for (head, addr) in [
            (0x9100a029, 0x8b020d20), // different displacement
            (0x91008069, 0x8b020d20), // different array
            (0x91008029, 0x8b030d20), // different index
            (0x91008029, 0x8b020920), // different scale
            (0x91008029, 0x8b22cd20), // sxtw instead of x2
        ] {
            let code = run(head, addr);
            assert!(code.contains(DIRTY.name), "{code}");
        }
    }

    #[test]
    fn dirty_tail_requires_void_and_same_slot_through_proven_restores() {
        const PRE: u32 = 0xf8010c01;
        const SAVE: u32 = 0xa9bf7bfd; // stp x29,x30,[sp,#-16]!
        const POP: u32 = 0xa8c17bfd; // ldp x29,x30,[sp],#16
        for seq in [&[PRE][..], &[STORE, ADD], &[SAVE, PRE, POP]] {
            let text = transfer(seq, None, true, false);
            assert!(
                text.contains("this.Field = arg;") && !text.contains(DIRTY.name),
                "{seq:x?} {text}"
            );
        }
        for seq in [
            &[PRE, POP][..],      // an unproved stack load
            &[PRE, 0xf940000a],   // a potentially throwing load
            &[PRE, 0xb900001f],   // overwrite the address
            &[PRE, 0x14000001],   // different block
            &[STORE, 0x91006000], // different location
            &[PRE, 0x94000120],   // intervening call
        ] {
            assert!(
                transfer(seq, None, true, false).contains(DIRTY.name),
                "{seq:x?}"
            );
        }
        assert!(transfer(&[PRE], None, true, true).contains("Native.Tail("));
    }

    #[test]
    fn array_slot_needs_exact_closed_reference_element_and_address() {
        // str x0,[x1,#32] ; add x0,x1,#32
        let data = [0xf9001020, 0x91008020];
        for tail in [true, false] {
            let run = |seq: &[u32], element| transfer(seq, Some(element), tail, false);
            let text = run(&data, 0x1c0000);
            assert!(
                text.contains("((object[])(object)(arg))[0] = this;") && !text.contains(DIRTY.name),
                "{text}"
            );
            let clear = run(&[0xf900103f, data[1]], 0x1c0000);
            assert!(
                clear.contains("((object[])(object)(arg))[0] = null;")
                    && !clear.contains(DIRTY.name),
                "{clear}"
            );
            for element in [0x0a0000, 0x201c0000, 0x130000] {
                assert!(run(&data, element).contains(DIRTY.name));
            }
            for seq in [
                &[data[0], 0x9100a020][..],      // another index
                &[data[0], 0x91008040],          // different base
                &[0xf9000c20, 0x91006020],       // array header
                &[data[0], 0xf9400023, data[1]], // intervening read
                &[data[0], 0xb900203f, data[1]], // partial overwrite
            ] {
                assert!(run(seq, 0x1c0000).contains(DIRTY.name), "{seq:x?}");
            }
        }
    }
}

#[test]
fn indexed_barrier_uses_the_same_ssa_index_and_array() {
    let check = |middle: u32, add: u32| {
        let bytes = [0xf8226820u32, middle, add, 0xd65f03c0]
            .into_iter()
            .flat_map(u32::to_le_bytes)
            .collect::<Vec<_>>();
        let g = Graph::build(0x1000, &bytes, |_| 0, 1).unwrap();
        indexed_slot(&g.steps[0], &g.steps[2])
    };
    assert!(check(0xd503201f, 0x8b020020));
    assert!(!check(0x91002042, 0x8b020020));
    assert!(!check(0x91002021, 0x8b020020));
    assert!(!check(0xd503201f, 0x8b030020));
}
