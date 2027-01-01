//! Fully shared methods use MethodInfo.invoker_method instead of a managed
//! register signature. The five inputs are methodPointer, MethodInfo, object,
//! argv and result. Do not teach the ordinary virtual-call pass this ABI.
use super::*;
mod open;
pub(crate) use open::Dispatch;

pub(crate) struct Invocation {
    pub method: usize,
    pub ty: String,
    pub buffer: Id,
    pub reference_read: Option<u64>,
}

// Resolve MVAR in the *specified* method, not just by its display name.
fn variable(m: &Model<'_>, method: usize, info: TypeInfo) -> Option<u32> {
    let owner = m.md.methods[method].generic_container;
    let c = m.md.generic_containers.get(owner as usize)?;
    let i = u32::try_from(info.data).ok()?;
    let p = m.md.generic_parameters.get(i as usize)?;
    (info.kind == 0x1e
        && !info.by_ref
        && c.is_method
        && c.owner as usize == method
        && p.owner == owner as u32
        && u32::from(p.number) < c.parameter_count
        && c.parameter_start.checked_add(u32::from(p.number))? == i)
        .then_some(i)
}

fn context(a: &Analysis, g: &Graph, m: &Model<'_>, method: usize) -> Option<Id> {
    let &(0, arity) = m.fully_shared_methods.get(method)? else {
        return None;
    };
    if arity == 0
        || !matches!(m.md.version, 29 | 31)
        || m.addresses.get(method)?.as_ref()? != &g.blocks.first()?.start
    {
        return None;
    }
    let f = &m.md.methods[method];
    let d = m.md.types.get(f.declaring_type as usize)?;
    if f.flags & 16 != 0
        || d.bitfield & 1 != 0
        || d.generic_container != -1
        || m.md
            .generic_containers
            .get(f.generic_container as usize)?
            .parameter_count
            != u32::from(arity)
    {
        return None;
    }
    for p in &f.parameters {
        variable(m, method, m.info(p.type_index as u32)?)?;
    }
    let result = m.info(f.return_type as u32)?;
    let mut hidden = 1 + f.parameters.len();
    if result.kind != 1 {
        variable(m, method, result)?;
        hidden += 1; // Fully shared return buffer precedes MethodInfo.
    } else if result.by_ref {
        return None;
    }
    let input = if hidden < 8 {
        hidden as Id
    } else {
        stack::incoming_pointer(g, (hidden as i64 - 8) * 8)?
    };
    g.steps[g.blocks[0].ops.clone()].iter().any(|s| {
        matches!(s.ins.flow, Flow::Call(pc) if m.helpers.get(&pc).is_some_and(|h| h.name == "il2cpp_codegen_initialize_method_context"))
        && s.read(0).is_some_and(|id| a.root(id) == input)
    }).then_some(input)
}

fn signature(m: &Model<'_>, caller: usize, spec: u32) -> Option<(usize, u32, bool)> {
    let method = m.native.method_spec(spec)? as usize;
    let f = m.md.methods.get(method)?;
    if f.declaring_type != m.md.methods[caller].declaring_type
        || f.flags & 0x50 != 0
        || m.md
            .generic_containers
            .get(f.generic_container as usize)?
            .parameter_count
            != 1
    {
        return None;
    }
    let [ptr] = m.native.method_arguments(spec, 1)?[..] else {
        return None;
    };
    let var = variable(m, caller, m.native.type_at(ptr)?)?;
    let ret = m.info(f.return_type as u32)?;
    let returns = match &f.parameters[..] {
        [] => {
            variable(m, method, ret)?;
            true
        }
        [p] if ret.kind == 1 && !ret.by_ref => {
            variable(m, method, m.info(p.type_index as u32)?)?;
            false
        }
        _ => return None,
    };
    Some((method, var, returns))
}

impl Analysis {
    fn pointer_load(&self, id: Id) -> Option<(Id, i64)> {
        let v = self.loads.get(&self.root(id))?;
        v.index.is_none().then_some((v.root, v.offset))
    }

    // The argument array lives in a frame slot. Require the last memory
    // definition at BLR to store exactly x4 at the address passed in x3.
    fn payload(&self, prefix: &[Step], call: &Step) -> Option<Id> {
        let mem = crate::graph::MEM;
        let store = prefix
            .iter()
            .rev()
            .take(10)
            .find(|s| s.written(mem).is_some())?;
        let addr = self.origin(call.read(3)?);
        let payload = self.root(call.read(4)?);
        if !matches!(store.ins.mnemonic.as_str(), "str" | "stur")
            || !store.ins.operands[0].starts_with('x')
            || store.ins.memory.as_ref()?.writeback
            || store.written(mem) != call.read(mem)
            || self.root(op_id(store, 0)?) != payload
        {
            return None;
        }
        let dest = self.memory(store, 0, 8)?;
        (addr.index.is_none()
            && dest.index.is_none()
            && addr.root == dest.root
            && addr.offset == dest.offset
            && addr.offset < 0
            && addr.offset % 8 == 0
            && store.ins.memory.as_ref()?.base == "x29")
            .then_some(payload)
    }

    // Only argv[0] and the ABI mirror in X4 may consume the joined
    // address/reference. A raw comparison or another use must retain
    // the original untyped bits. Permit one explicit full-width MOV.
    fn private_argument(g: &Graph, prior: &[Step], call: &Step, payload: Id) -> Option<()> {
        let store = prior
            .iter()
            .rev()
            .find(|s| s.written(crate::graph::MEM).is_some())?;
        if op_id(store, 0)? != payload || g.uses[payload as usize] != 2 {
            return None;
        }
        let x4 = call.read(4)?;
        if x4 != payload {
            let copy = prior.iter().rev().find(|s| s.written(4) == Some(x4))?;
            if copy.ins.word & 0xffe0ffff != 0xaa0003e4
                || op_id(copy, 1)? != payload
                || g.uses[x4 as usize] != 1
            {
                return None;
            }
        }
        Some(())
    }

    // At a value/reference join argv[0] is either the buffer address or
    // the object already read from that buffer. Keep the original load
    // location. Re-reading at the invoker would cross the argv store and
    // could observe a different reference, especially through an alias.
    fn argument_buffer(
        &self,
        g: &Graph,
        join: &crate::graph::Block,
        payload: Id,
        entries: Id,
    ) -> Option<(u64, u32)> {
        let phi = join.phis.iter().find(|p| p.id == payload)?;
        let [(Some(x), a), (Some(y), b)] = phi.args[..] else {
            return None;
        };
        let (test, value, deref, reference) = if self.pointer_load(b) == Some((self.root(a), 0)) {
            (x, a, y, b)
        } else if self.pointer_load(a) == Some((self.root(b), 0)) {
            (y, b, x, a)
        } else {
            return None;
        };
        let path = &g.blocks[deref];
        let [read] = &g.steps[path.ops.clone()] else {
            return None;
        };
        if path.preds != [test]
            || path.edges != [join.start]
            || read.ins.word & 0xfffffc00 != 0xf9400000
            || read
                .read(((read.ins.word >> 5) & 31) as u8)
                .map(|id| self.root(id))
                != Some(self.root(value))
            || read.written((read.ins.word & 31) as u8) != Some(reference)
            || g.uses[reference as usize] != 1
        {
            return None;
        }
        let (branch, before) = g.steps[g.blocks[test].ops.clone()].split_last()?;
        let flags = before.iter().rev().take(2).find(|s| {
            s.outputs
                .iter()
                .any(|&(_, id)| Some(id) == op_id(branch, 0))
        })?;
        if branch.ins.mnemonic != "tbnz"
            || branch.ins.flow != Flow::Conditional(join.start)
            || branch.ins.pc.checked_add(4)? != path.start
            || literal(branch.ins.operands.get(1)?) != Some(31)
            || flags.ins.mnemonic != "ldr"
            || stack::layout(&flags.ins) != Some((4, 1))
            || !flags.ins.operands[0].starts_with('w')
            || flags.written(reg(&flags.ins.operands[0])?)? != op_id(branch, 0)?
        {
            return None;
        }
        let class = self.memory(flags, 0, 4)?;
        if class.index.is_some() || class.offset != 40 {
            return None;
        }
        let (base, offset) = self.pointer_load(class.root)?;
        (base == entries && offset % 8 == 0)
            .then_some((read.ins.pc, u32::try_from(offset / 8).ok()?))
    }

    fn invoker(
        &self,
        g: &Graph,
        m: &Model<'_>,
        caller: usize,
        hidden: Id,
        block: &crate::graph::Block,
        index: usize,
    ) -> Option<Invocation> {
        let s = &g.steps[index];
        let descriptor = self.root(s.read(1)?);
        if !generic::private_target(s, 4)
            || self.root(s.read(2)?) != 0
            || self.pointer_load(op_id(s, 0)?)? != (descriptor, 16)
            || self.pointer_load(s.read(0)?)? != (descriptor, 0)
            || g.uses[s.written(0)? as usize] != 0
        {
            return None;
        }
        let (entries, offset) = self.pointer_load(descriptor)?;
        if offset % 8 != 0 || self.pointer_load(entries)? != (hidden, 56) {
            return None;
        }
        let token = m.md.methods[caller].token;
        let image = m.image(caller);
        let spec = m
            .native
            .method_context_spec(image, token, u32::try_from(offset / 8).ok()?)?;
        let (method, var, returns) = signature(m, caller, spec)?;
        let payload = self.payload(&g.steps[block.ops.start..index], s)?;
        let reference_read = if returns {
            None
        } else {
            // No intervening write between the reference load and the
            // proven argv slot store. The descriptor is only ever read.
            if g.steps[block.ops.start..index]
                .iter()
                .filter(|s| s.written(crate::graph::MEM).is_some())
                .count()
                != 1
            {
                return None;
            }
            Self::private_argument(g, &g.steps[block.ops.start..index], s, payload)?;
            let (read, slot) = self.argument_buffer(g, block, payload, entries)?;
            let class = m.native.method_context_class(image, token, slot)?;
            if variable(m, caller, m.info(class)?)? != var {
                return None;
            }
            Some(read)
        };
        Some(Invocation {
            method,
            ty: crate::model::ident(&m.md.generic_parameters[var as usize].name),
            buffer: payload,
            reference_read,
        })
    }

    // Only a proven invoker can consume these metadata reads. Require
    // direct SSA edges: a copy or a second consumer can still need the
    // original value. A paired load can retain its other result.
    fn private_invoker_reads(g: &Graph, index: usize) -> Option<[Id; 3]> {
        let call = &g.steps[index];
        let entry = call.read(0)?;
        let desc = call.read(1)?;
        let target = op_id(call, 0)?;
        if g.uses[entry as usize] != 1 || g.uses[target as usize] != 1 || g.uses[desc as usize] != 3
        {
            return None;
        }
        let load = |id| {
            let s = g.steps[..index]
                .iter()
                .rev()
                .take(32)
                .find(|s| s.outputs.iter().any(|&(_, out)| out == id))?;
            let mem = s.ins.memory.as_ref()?;
            if mem.writeback
                || mem.index.is_some()
                || s.ins.op != Op::Load
                || stack::layout(&s.ins)?.0 != 8
            {
                return None;
            }
            s.read(reg(&mem.base)?)
        };
        load(desc)?;
        (load(entry)? == desc && load(target)? == desc).then_some([entry, target, desc])
    }

    pub(super) fn bind_invokers(&mut self, g: &Graph, m: &Model<'_>, caller: usize) {
        self.bind_open(g, m, caller);
        let Some(hidden) = context(self, g, m, caller) else {
            return;
        };
        for b in &g.blocks {
            for i in b.ops.clone() {
                let s = &g.steps[i];
                if s.ins.flow == Flow::CallIndirect
                    && !self.calls.contains_key(&s.ins.pc)
                    && let Some(binding) = self.invoker(g, m, caller, hidden, b, i)
                {
                    if let Some(reads) = Self::private_invoker_reads(g, i)
                        && !reads.contains(&binding.buffer)
                    {
                        self.invoker_reads
                            .extend(reads.map(|id| (id, binding.buffer)));
                    }
                    if let Some(pc) = binding.reference_read {
                        self.invoker_arguments
                            .insert(pc, (binding.buffer, binding.ty.clone()));
                    }
                    self.invokers.insert(s.ins.pc, binding);
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    fn graph(words: &[u32]) -> Graph {
        let code = words
            .iter()
            .copied()
            .chain([0xd65f03c0])
            .flat_map(u32::to_le_bytes)
            .collect::<Vec<_>>();
        Graph::build(0x1000, &code, |_| 0, 0).unwrap()
    }

    #[test]
    fn private_descriptor_requires_all_three_direct_edges_and_no_observers() {
        let loads = [0xa9400789, 0xf9400020, 0xf9400828]; // ldp x9,x1,[x28]; ldr x0,[x1]; ldr x8,[x1,#16]
        let read = |extra: &[u32]| {
            let g = graph(&[&loads[..], extra, &[0xd63f0100]].concat());
            Analysis::private_invoker_reads(&g, 3 + extra.len())
        };
        assert!(read(&[]).is_some());
        assert!(read(&[0xaa0903f3]).is_some()); // the other LDP lane survives
        for usage in [0xaa0003f3, 0xaa0103f3, 0xaa0803f3, 0xaa1303e1] {
            assert!(read(&[usage]).is_none());
        }
        let g = graph(&[0xa8c10789, loads[1], loads[2], 0xd63f0100]); // ldp post-index
        assert!(Analysis::private_invoker_reads(&g, 3).is_none());
    }

    #[test]
    fn incoming_hidden_slot_requires_a_pristine_entry_word() {
        let g = graph(&[0xa9be7bfd, 0x910003fd, 0xf94017b3]); // fp = entry SP - 32, ldr x19,[fp,#40]
        assert_eq!(stack::incoming_pointer(&g, 8), g.steps[2].written(19));
        assert_eq!(stack::incoming_pointer(&g, 0), None);
        for write in [0xf90017b5, 0xf90000a0, 0x94000200] {
            let g = graph(&[0xa9be7bfd, 0x910003fd, write, 0xf94017b3]);
            assert_eq!(stack::incoming_pointer(&g, 8), None);
        }
    }

    #[test]
    fn argument_requires_exact_argv_store_flag_and_reference_arm() {
        let original = [
            0xa9400788, // ldp x8,x1,[x28]
            0xb9402908, // ldr w8,[x8,#40]
            0xf9400020, // ldr x0,[x1]
            0x37f80048, // tbnz w8,#31,join
            0xf9400318, // ldr x24,[x24]
            0xf81f03b8, // join: stur x24,[x29,#-16]
            0xf9400828, // ldr x8,[x1,#16]
            0xd10043a3, // sub x3,x29,#16
            0xaa1403e2, // mov x2,x20
            0xaa1803e4, // mov x4,x24
            0xd63f0100, // blr x8
        ];
        let check = |words: &[u32]| {
            let g = graph(words);
            let mut a = Analysis::default();
            a.track(&g);
            let payload = a.payload(&g.steps[5..10], &g.steps[10])?;
            Analysis::private_argument(&g, &g.steps[5..10], &g.steps[10], payload)?;
            a.argument_buffer(&g, &g.blocks[2], payload, 28)
        };
        assert_eq!(check(&original), Some((0x1010, 0)));
        for (i, alternate) in [
            (0, 0xa9400748), // Different context
            (1, 0xb9402508), // Wrong flag offset
            (3, 0x36f80048), // Opposite polarity
            (3, 0x37f00048), // Bit 30
            (4, 0xf9400338), // Dereference of another address
            (4, 0xb9400318), // Truncated reference
            (4, 0xf9400718), // Adjacent buffer
            (8, 0xaa1803e2), // Additional observer of the raw payload
            (5, 0xf81f03b9), // Stored a different value
            (7, 0xd10023a3), // Adjacent argument slot
            (8, 0xf90000a0), // Memory clobber
            (9, 0xaa1a03e4), // x4 disagrees
        ] {
            let mut changed = original;
            changed[i] = alternate;
            assert_eq!(check(&changed), None, "{alternate:#x}");
        }
    }
}
