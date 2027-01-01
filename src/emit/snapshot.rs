//! Keep a reference snapshot at its original call or field read. Narrow
//! the local only if all consumers resolve to matching managed signatures.
mod joins;
mod readers;
use super::*;
use crate::native::TypeInfo;

fn accepts(m: &Model<'_>, mut source: TypeInfo, formal: TypeInfo) -> bool {
    if formal.by_ref {
        return false;
    }
    if formal.kind == 0x1c {
        return true;
    }
    for _ in 0..16 {
        if source.kind == formal.kind && source.data == formal.data {
            return true;
        }
        if source.kind != 0x12 {
            return false;
        }
        let Some(d) = source.definition.and_then(|id| m.md.types.get(id as usize)) else {
            return false;
        };
        let Some(parent) = m.info(d.parent_type as u32) else {
            return false;
        };
        if parent.by_ref {
            return false;
        }
        source = parent;
    }
    false
}

// A return has a fixed destination. A direct closed interface conversion
// is safe here, but need not preserve overload selection at a call site.
fn returns_as(m: &Model<'_>, t: TypeInfo, result: TypeInfo) -> bool {
    !result.by_ref
        && (accepts(m, t, result)
            || result
                .definition
                .and_then(|i| m.md.types.get(i as usize))
                .is_some_and(|d| d.flags & 0x20 != 0)
                && crate::layout::reference_store(m, t, result))
}

impl Writer<'_> {
    // The native receiver of a primitive instance call is an address.
    // Resolve it at the call, even after a writeback and intervening calls:
    // materializing the value when the address is formed would read too soon.
    pub(super) fn primitive_receiver(&self, s: &Step, mid: usize) -> Option<String> {
        let m = self.model;
        let f = m.md.methods.get(mid)?;
        let Flow::Call(target) = s.ins.flow else {
            return None;
        };
        if !f.parameters.is_empty()
            || f.flags & 0x817 != 6
            || f.generic_container != -1
            || m.unique(target) != Some(mid)
            || m.md.methods[self.id].flags & 16 != 0
        {
            return None;
        }
        let d = m.typedef(f.declaring_type);
        let element = m.info(d.byval_type as u32)?;
        if d.namespace != "System"
            || d.generic_container != -1
            || d.bitfield & 3 != 1
            || element.by_ref
            || !matches!(element.kind, 2..=13)
        {
            return None;
        }
        let crate::infer::Access::Member(0, field) =
            self.analysis.reference_access(m, s.read(0)?, element)?
        else {
            return None;
        };
        let owner = m.md.methods[self.id].declaring_type;
        if field.is_static
            || m.typedef(owner).bitfield & 1 != 0
            || m.typedef(owner).generic_container != -1
        {
            return None;
        }
        self.visible_field(owner, field.number, false)?;
        Some(format!("this.{}", m.md.fields[field.number].name))
    }

    // Protected instance calls must use this (or a derived receiver).
    // Follow only the original this and a closed inheritance chain.
    fn visible_consumer(&self, use_site: &Step, f: &crate::metadata::MethodDef<'_>) -> bool {
        let m = self.model;
        let caller = &m.md.methods[self.id];
        if f.flags & 7 == 6 || (f.flags & 7 != 0 && f.declaring_type == caller.declaring_type) {
            return true;
        }
        // Internal visibility requires an actual shared image, not two
        // unmapped definitions with the same sentinel.
        if f.flags & 7 == 3
            && let Some(&i) = m.image_of_type.get(caller.declaring_type as usize)
            && m.md.images.get(i).is_some()
            && m.image_of_type.get(f.declaring_type as usize) == Some(&i)
        {
            return true;
        }
        if !matches!(f.flags & 7, 4 | 5)
            || (caller.flags | f.flags) & 16 != 0
            || !use_site.read(0).is_some_and(|v| self.analysis.root(v) == 0)
        {
            return false;
        }
        let class = |i| {
            m.info(m.typedef(i).byval_type as u32)
                .filter(|t| !t.by_ref && t.kind == 0x12 && t.definition == Some(i))
        };
        class(caller.declaring_type)
            .zip(class(f.declaring_type))
            .is_some_and(|(source, target)| accepts(m, source, target))
    }

    // A managed field assignment fixes the consumer type. Its source
    // register cannot be serving double duty as part of the address.
    fn typed_store(&self, s: &Step, r: Reg, t: TypeInfo) -> Option<()> {
        let m = self.model;
        let ins = &s.ins;
        let mem = ins.memory.as_ref()?;
        if !matches!(ins.mnemonic.as_str(), "str" | "stur")
            || !ins.operands.first()?.starts_with('x')
            || reg(&ins.operands[0]) != Some(r)
            || reg(&mem.base) == Some(r)
            || mem.index.as_deref().and_then(reg) == Some(r)
            || crate::stack::layout(ins)? != (8, 1)
        {
            return None;
        }
        let crate::infer::Access::Member(root, field) = self.analysis.access(m, s, 0, 8)? else {
            return None;
        };
        let formal = m.info(field.ty as u32)?;
        (m.md.methods[self.id].flags & 16 == 0
            && self.analysis.root(root) == 0
            && !formal.by_ref
            && formal.kind == t.kind
            && formal.data == t.data)
            .then_some(())
    }

    fn typed_consumer(&self, use_site: &Step, r: Reg, t: TypeInfo) -> Option<()> {
        let m = self.model;
        // A bound delegate has a single Invoke signature. Its hidden
        // target occupies X0 and cannot be mistaken for an argument.
        if matches!(use_site.ins.flow, Flow::CallIndirect | Flow::JumpIndirect)
            && self
                .analysis
                .delegate_receivers
                .contains_key(&use_site.ins.pc)
        {
            let (sig, _) = self.analysis.specialized.get(&use_site.ins.pc)?;
            if r == 0
                || sig.name != "Invoke"
                || sig.flags & 16 != 0
                || sig.generic_container != -1
                || !crate::specialize::register_call(m, sig)
            {
                return None;
            }
            let (_, _, ty) = m
                .abi_inputs(sig)
                .find(|&(arg, receiver, _)| !receiver && arg == r)?;
            let formal = m.info(ty as u32)?;
            return (!formal.by_ref && formal.kind == t.kind && formal.data == t.data)
                .then_some(());
        }
        let id = match use_site.ins.flow {
            Flow::Call(pc) if !m.helpers.contains_key(&pc) => m.unique(pc)?,
            Flow::Jump(pc) if !self.g.index.contains_key(&pc) && !m.helpers.contains_key(&pc) => {
                let callee = m.unique(pc)?;
                if m.return_reg(self.id).is_some() && !self.tail_result(use_site, callee) {
                    return None;
                }
                callee
            }
            Flow::CallIndirect | Flow::JumpIndirect => {
                *self.analysis.calls.get(&use_site.ins.pc)?
            }
            _ => return None,
        };
        let f = m.md.methods.get(id)?;
        let owner = m.typedef(f.declaring_type);
        if owner.generic_container != -1
            && let Some((receiver, closed)) = self.closed_member(use_site, id)
            && (f.flags & 0x800 == 0 || self.closed_property(id, &closed).is_some())
        {
            let (_, is_self, ty) = m.abi_inputs(&closed).find(|&(p, _, _)| p == r)?;
            let expected = if is_self {
                receiver
            } else {
                m.info(ty as u32)?
            };
            return (!t.by_ref
                && !expected.by_ref
                && expected.kind == t.kind
                && expected.data == t.data)
                .then_some(());
        }
        if r == 0 && self.specialized_receiver(use_site, id, t).is_some() {
            return Some(());
        }
        if r == 0 && t.kind == 0x1d && arrays::runtime(m, id).is_some() {
            return Some(());
        }
        // A specialized static invocation supplies a formal for each ABI
        // argument. Only the exact closed reference type may propagate back.
        if f.flags & 0x817 == 0x16
            && matches!(use_site.ins.flow, Flow::Call(_) | Flow::Jump(_))
            && f.generic_container >= 0
            && owner.generic_container == -1
            && let Some((closed, suffix)) = self.analysis.specialized.get(&use_site.ins.pc)
            && !suffix.is_empty()
            && f.name == closed.name
            && f.declaring_type == closed.declaring_type
            && f.parameters.len() == closed.parameters.len()
            && f.parameters
                .iter()
                .all(|p| m.info(p.type_index as u32).is_some_and(|t| !t.by_ref))
            && joins::unique_signature(m, id)
            && crate::specialize::register_call(m, closed)
        {
            let (_, _, ty) = m
                .abi_inputs(closed)
                .find(|&(p, owner, _)| p == r && !owner)?;
            let expected = m.info(ty as u32)?;
            return (!t.by_ref
                && !expected.by_ref
                && expected.kind == t.kind
                && expected.data == t.data)
                .then_some(());
        }
        if f.generic_container != -1
            || owner.generic_container != -1
            || !self.visible_consumer(use_site, f)
            || self.analysis.specialized.contains_key(&use_site.ins.pc)
            || !crate::specialize::register_call(m, f)
        {
            return None;
        }
        let (_, receiver, ty) = m.abi_inputs(f).find(|&(p, _, _)| p == r)?;
        if receiver {
            if t.kind == 14
                && owner.namespace == "System"
                && owner.name == "String"
                && matches!(m.image(id), "mscorlib.dll" | "System.Private.CoreLib.dll")
                && matches!(f.flags & 0x60, 0 | 0x60)
                && f.name == "Equals"
                && let [other] = f.parameters.as_slice()
                && m.info(other.type_index as u32)
                    .is_some_and(|t| t.kind == 14 && !t.by_ref)
                && m.info(f.return_type as u32)
                    .is_some_and(|t| t.kind == 2 && !t.by_ref)
            {
                return Some(());
            }
            if matches!(f.name.as_ref(), "get_Item" | "set_Item")
                && (use_site.ins.flow != Flow::CallIndirect || !property::object_indexer(m, id))
            {
                return None;
            }
            if t.definition == Some(f.declaring_type)
                && (f.flags & 0x60 != 0x40
                    || matches!(use_site.ins.flow, Flow::CallIndirect | Flow::JumpIndirect))
            {
                return Some(());
            }
            // A simple inherited, nonvirtual method is usable through the
            // derived declaration only when no nearer member hides it.
            if f.flags & 0x40 != 0 || f.name.starts_with('.') {
                return None;
            }
            let mut source = t;
            for _ in 0..12 {
                if source.kind != 0x12 || source.by_ref {
                    return None;
                }
                let index = source.definition?;
                if index == f.declaring_type {
                    return Some(());
                }
                let d = m.md.types.get(index as usize)?;
                if d.generic_container != -1
                    || d.method_count > 512
                    || m.md
                        .methods
                        .get(
                            d.method_start as usize
                                ..d.method_start.checked_add(d.method_count)? as usize,
                        )?
                        .iter()
                        .any(|method| method.name == f.name)
                {
                    return None;
                }
                source = m.info(d.parent_type as u32)?;
            }
            return None;
        }
        let formal = m.info(ty as u32)?;
        if !accepts(m, t, formal) {
            return None;
        }
        if formal.kind != t.kind || formal.data != t.data {
            // An implicit upcast can redirect an overloaded invocation.
            // Retain the original binding unless the arity is unique.
            let methods = m.md.methods.get(
                owner.method_start as usize
                    ..owner.method_start.checked_add(owner.method_count)? as usize,
            )?;
            if methods.len() > 1024
                || methods
                    .iter()
                    .filter(|other| {
                        other.name == f.name && other.parameters.len() == f.parameters.len()
                    })
                    .count()
                    != 1
            {
                return None;
            }
        }
        Some(())
    }

    // A field access constrains the base only when it is the complete
    // address and the field is declared on that exact class. Do not let an
    // index, address calculation, or hidden base field anchor a snapshot.
    fn field_consumer(&self, index: usize, r: Reg, t: TypeInfo) -> Option<()> {
        let m = self.model;
        let s = self.g.steps.get(index)?;
        let mem = s.ins.memory.as_ref()?;
        let (bytes, count) = crate::stack::layout(&s.ins)?;
        if t.kind == 0x1d
            && !mem.writeback
            && !mem.post_index
            && mem.index.is_none()
            && reg(&mem.base) == Some(r)
        {
            let root = self.analysis.root(s.read(r)?);
            let source = m.info(self.analysis.ty(root)? as u32)?;
            if source.kind != t.kind || source.data != t.data || source.by_ref {
                return None;
            }
            // Each part of a validated capture belongs to the same
            // array read, including the continuations with no standalone
            // expression. Never infer a reference from an arbitrary span.
            if s.ins.op == Op::Load
                && (self.stack.captures.contains_key(&index)
                    || count == 1
                        && matches!(self.analysis.access(m,s,0,bytes),
                        Some(crate::infer::Access::Length(base)) if base == root))
            {
                return Some(());
            }
            return (0..count)
                .all(|n| {
                    matches!(self.analysis.scalar_path(m,s,n,bytes,None),
                    Some(crate::infer::ScalarPath::Array{base,..}) if base == root)
                })
                .then_some(());
        }
        if t.kind == 0x15
            && s.ins.op == Op::Load
            && bytes == 4
            && count == 1
            && reg(&mem.base)? == r
            && !mem.writeback
            && !mem.post_index
            && mem.index.is_none()
        {
            let crate::infer::Access::Member(root, field) = self.analysis.access(m, s, 0, bytes)?
            else {
                return None;
            };
            if self.analysis.root(s.read(r)?) != root || field.offset != mem.offset {
                return None;
            }
            return self.list_count_field(root, field);
        }
        if t.kind != 0x12
            || count != 1
            || mem.writeback
                && (s.ins.op != Op::Store || !self.barrier_writeback(index, s.written(r)?))
            || mem.post_index
            || mem.index.is_some()
            || reg(&mem.base)? != r
            || s.ins.op == Op::Store && reg(s.ins.operands.first()?) == Some(r)
        {
            return None;
        }
        let crate::infer::Access::Member(root, field) = self.analysis.access(m, s, 0, bytes)?
        else {
            return None;
        };
        if self.analysis.root(s.read(r)?) != root || field.offset != mem.offset || field.is_static {
            return None;
        }
        self.visible_field(t.definition?, field.number, s.ins.op == Op::Store)
    }

    pub(super) fn reference_snapshot(&self, s: &Step, r: Reg, ty: i32) -> Option<String> {
        let m = self.model;
        let t = m.info(ty as u32)?;
        if t.by_ref
            || !matches!(t.kind, 0x12 | 14 | 0x1d | 0x15)
            || !crate::infer::reference(m, t)
            || r >= crate::graph::SP
        {
            return None;
        }
        match s.ins.flow {
            Flow::Call(pc)
                if m.helpers.get(&pc).is_some_and(|h| {
                    h.returns
                        && matches!(
                            (t.kind, h.name),
                            (
                                0x1d,
                                "il2cpp_array_new_specific"
                                    | "il2cpp_codegen_array_new_specific_u32"
                            ) | (0x12 | 0x15, "il2cpp_object_new")
                        )
                }) =>
            {
                if r != 0 || self.analysis.class(s.read(0)?) != Some(ty) {
                    return None;
                }
            }
            Flow::Call(pc) => {
                let raw = m.md.methods.get(
                    m.unique(pc)
                        .or_else(|| self.analysis.calls.get(&s.ins.pc).copied())?,
                )?;
                let f = self
                    .analysis
                    .specialized
                    .get(&s.ins.pc)
                    .map_or(raw, |x| &x.0);
                if r != 0
                    || f.return_type != ty
                    || f.generic_container != -1
                    || m.typedef(f.declaring_type).generic_container != -1
                        && (!self.analysis.specialized.contains_key(&s.ins.pc)
                            || self.closed_member(s, m.unique(pc)?).is_none())
                    || m.helpers.contains_key(&pc)
                    || !(f.flags & 16 != 0
                        || s.read(0).is_some_and(|v| {
                            self.analysis.root(v) == 0
                                && self.model.md.methods[self.id].flags & 16 == 0
                                || self.reference_types.contains_key(&self.analysis.root(v))
                        })
                        || matches!(
                            self.stack.action(s.ins.pc, 0),
                            crate::stack::Action::Borrow(_)
                        ))
                {
                    return None;
                }
            }
            Flow::Next if s.ins.op == Op::Load => {
                use crate::infer::Access;
                // LDP defines two independent registers. Bind each from
                // its own offset, even when the two fields have different types.
                let count = match s.ins.mnemonic.as_str() {
                    "ldr" | "ldur" => 1,
                    "ldp" if !s.ins.memory.as_ref()?.writeback => 2,
                    _ => return None,
                };
                let mut candidates = s
                    .ins
                    .operands
                    .get(..count)?
                    .iter()
                    .enumerate()
                    .filter(|(_, name)| name.starts_with('x') && reg(name) == Some(r));
                let (n, _) = candidates.next()?;
                if candidates.next().is_some() {
                    return None;
                }
                let field = match self.analysis.access(m, s, n, 8)? {
                    Access::Selected {
                        root,
                        first: f,
                        second,
                        ..
                    } if self
                        .selected_names(root, [f.number, second.number])
                        .is_some() =>
                    {
                        f
                    }
                    Access::Member(root, f)
                        if !f.is_static
                            && (self.analysis.root(root) == 0
                                && m.md.methods[self.id].flags & 16 == 0
                                || self
                                    .reference_types
                                    .contains_key(&self.analysis.root(root))) =>
                    {
                        f
                    }
                    Access::Static(_, f) if f.is_static => f,
                    _ => return None,
                };
                if field.ty != ty {
                    return None;
                }
            }
            _ => return None,
        }
        let mut pending = vec![(self.at, r, s.written(r)?)];
        let mut budget = 32;
        let mut anchored = false;
        while let Some((at, reg_src, id)) = pending.pop() {
            let mut left = *self.g.uses.get(id as usize)?;
            if left == 0 || left > 8 {
                return None;
            }
            for (i, use_site) in self.g.steps.iter().enumerate().skip(at + 1).take(48) {
                if use_site.read(reg_src) != Some(id) {
                    continue;
                }
                budget -= 1;
                if budget == 0 {
                    return None;
                }
                let ins = &use_site.ins;
                if self.lookup_internal(i) {
                    left -= 1;
                    if left == 0 {
                        break;
                    }
                    continue;
                }
                if ins.word & 0xffe0ffe0 == 0xaa0003e0 && ((ins.word >> 16) & 31) as Reg == reg_src
                {
                    let next = (ins.word & 31) as Reg;
                    // Call refinement can remove the last reader of a
                    // register copy, e.g. before a GC card mark.
                    let copy = use_site.written(next)?;
                    if self.g.uses[copy as usize] != 0 {
                        pending.push((i, next, copy));
                    }
                } else if matches!(
                    ins.flow,
                    Flow::Call(_) | Flow::CallIndirect | Flow::Jump(_) | Flow::JumpIndirect
                ) {
                    self.typed_consumer(use_site, reg_src, t)?;
                    anchored = true;
                } else if matches!(ins.op, Op::Load | Op::Store)
                    && (self.field_consumer(i, reg_src, t).is_some()
                        || self.record_reader(use_site, reg_src, t).is_some())
                {
                    anchored = true;
                } else if ins.op == Op::Store {
                    self.typed_store(use_site, reg_src, t)?;
                    anchored = true;
                } else if ins.flow == Flow::Return {
                    let result = m.info(m.md.methods[self.id].return_type as u32)?;
                    if reg_src != 0 || result.by_ref {
                        return None;
                    }
                    // A straight-line return anchors the exact reference
                    // type. A null edge returning false merely permits the
                    // use, and cannot supply a type to other readers.
                    if returns_as(m, t, result)
                        && self.g.steps[self.at + 1..i]
                            .iter()
                            .all(|s| s.ins.flow == Flow::Next)
                    {
                        anchored = true;
                    } else if result.kind != 2 || !boolean::zero_return(self.g, i) {
                        return None;
                    }
                } else if !(matches!(ins.mnemonic.as_str(), "cbz" | "cbnz")
                    && ins.operands.first()?.starts_with('x')
                    || ins.mnemonic == "ldr"
                        && use_site.outputs.len() == 1
                        && self.consumed.contains(&use_site.outputs[0].1))
                {
                    return None;
                }
                left -= 1;
                if left == 0 {
                    break;
                }
            }
            if left != 0 {
                return None;
            }
        }
        // Delegate Invoke consumes the delegate through its private
        // dispatch loads, so the receiver is absent from ABI arguments.
        if !anchored && !self.analysis.delegate_receivers.is_empty() {
            let (invoke, _) = crate::infer::delegate_declaration(m, ty)?;
            let id = s.written(r)?;
            anchored = self.g.steps[self.at + 1..].iter().take(48).any(|site| {
                let pc = site.ins.pc;
                self.analysis.delegate_receivers.get(&pc) == Some(&id)
                    && self.analysis.calls.get(&pc) == Some(&invoke)
            });
        }
        if !anchored {
            return None;
        }
        self.result_name(t)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn string_snapshot_requires_every_reader_to_accept_the_declared_type() {
        let mut elf = crate::native::tests::example();
        elf[0x480..0x48b].copy_from_slice(b"Example.dll");
        elf[0x688..0x690].copy_from_slice(&0xe0000u64.to_le_bytes());
        let input = crate::input::Inputs {
            elf,
            metadata: crate::metadata::tests::fixture(31, 4),
        };
        let mut m = Model::load(&input).unwrap();
        m.md.types[0].generic_container = -1;
        let f = &mut m.md.methods[0];
        f.flags = 0x16;
        f.return_type = 0;
        f.parameters[0].type_index = 0;
        f.generic_container = -1;
        m.addresses[0] = Some(0x4100);
        m.address_map
            .insert(0x4100, crate::model::AddressMethods::Single(0));
        let check = |copy: u32, extra: u32, call: u32| {
            let ops = [0x94000040, copy, extra, 0xaa1303e0, call, 0xd65f03c0];
            let code = ops
                .into_iter()
                .flat_map(u32::to_le_bytes)
                .collect::<Vec<_>>();
            let g = Graph::build(0x4000, &code, |_| 1, 1).unwrap();
            let facts = crate::usage::Facts::default();
            let a = crate::infer::Analysis::new(&g, &m, 0, &facts);
            let w = Writer::new(&m, &g, 0, facts, a);
            w.reference_snapshot(&g.steps[0], 0, 0)
        };
        let nop = 0xd503201f;
        let mov = 0xaa0003f3;
        let call = 0x9400003c;
        assert_eq!(check(mov, nop, call).as_deref(), Some("string"));
        assert_eq!(check(0x2a0003f3, nop, call), None); // W copy
        assert_eq!(check(mov, 0x91000669, call), None); // address arithmetic
        assert_eq!(check(mov, nop, nop).as_deref(), Some("string"));
        assert_eq!(check(mov, nop, 0x14000001), None); // internal jump
        assert_eq!(check(mov, nop, 0x94000050), None); // unbound call
        assert_eq!(check(mov, nop, 0x1400003c).as_deref(), Some("string")); // bound tail call
        assert_eq!(check(mov, nop, 0x14000050), None); // unbound tail
        assert_eq!(check(mov, nop, 0x14000001), None); // internal jump
        assert_eq!(check(mov, 0x91000669, 0x1400003c), None); // escaping copy
    }
}
