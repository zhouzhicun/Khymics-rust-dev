//! A method-owned RGCTX maps an open MethodSpec to the caller's actual
//! type parameter. Never substitute a sampled closed instantiation.
use super::*;
use crate::graph::{Block, MEM};
use crate::model::{bare, ident, namespace};

mod group;
pub(crate) struct Allocation {
    pc: u64,
    root: Id,
    ty: i32,
    pub group: Option<group::MethodGroup>,
}
pub(crate) struct Dispatch {
    pub receiver: Option<String>,
    pub method: String,
    pub args: Vec<String>,
    pub result: Option<String>,
    pub allocation: Option<Allocation>,
    // The captured argv value (or destination), its type, and the
    // reference path's single load. Result-only transfers have no load.
    pub payload: Option<(Id, String, Option<u64>)>,
}
impl Dispatch {
    pub(crate) fn masks(&self) -> (u128, u128) {
        if self
            .allocation
            .as_ref()
            .is_some_and(|site| site.group.is_some())
        {
            return (7, 0);
        }
        if self.payload.is_some() {
            return (31, 0);
        }
        let n = self.args.len() + usize::from(self.receiver.is_some());
        ((1 << n) - 1, u128::from(self.result.is_some()))
    }
}

fn caller_context(a: &Analysis, g: &Graph, m: &Model<'_>, caller: usize) -> Option<Id> {
    let &(0, 1) = m.fully_shared_methods.get(caller)? else {
        return None;
    };
    let f = &m.md.methods[caller];
    let c = m.md.generic_containers.get(f.generic_container as usize)?;
    if !matches!(m.md.version, 29 | 31)
        || m.addresses[caller] != Some(g.blocks.first()?.start)
        || f.flags & 16 == 0
        || !c.is_method
        || c.owner as usize != caller
        || c.parameter_count != 1
        || m.typedef(f.declaring_type).generic_container != -1
    {
        return None;
    }
    let result = m.info(f.return_type as u32)?;
    // No implicit shared return slot, indirect value parameter or stack argument.
    if result.by_ref || !(matches!(result.kind, 1 | 2) || reference(m, result)) {
        return None;
    }
    let mut hidden = 0;
    for (r, _, ty) in m.abi_inputs(f) {
        let t = m.info(ty as u32)?;
        if t.by_ref {
            return None;
        }
        if matches!(t.kind, 12 | 13) && (32..40).contains(&r) {
            continue;
        }
        if r != hidden || !(reference(m, t) || variable(m, caller, t).is_some()) {
            return None;
        }
        hidden += 1;
    }
    let input = Id::from(hidden);
    let witness = |s: &Step| {
        let Flow::Call(pc) = s.ins.flow else {
            return false;
        };
        m.helpers
            .get(&pc)
            .is_some_and(|h| h.name == "il2cpp_codegen_initialize_method_context")
            && s.read(0).is_some_and(|id| a.root(id) == input)
    };
    (hidden < 8 && g.steps.iter().any(witness)).then_some(input)
}

struct Signature {
    mid: usize,
    var: u32,
    name: String,
    formal: i32,
    owner: String,
    instance: bool,
}
fn qualified(m: &Model<'_>, owner: u32) -> Option<String> {
    let d = m.md.types.get(owner as usize)?;
    if d.declaring_type >= 0 || d.flags & 7 != 1 || d.bitfield & 1 != 0 {
        return None;
    }
    let ns = namespace(&d.namespace);
    Some(format!(
        "global::{}{}",
        if ns.is_empty() {
            String::new()
        } else {
            format!("{ns}.")
        },
        bare(&d.name)
    ))
}
// Only use the declared nested name from its own, non-generic outer type.
// It must name a single reference class after C# identifier sanitization.
fn local_nested(m: &Model<'_>, caller: usize, owner: u32) -> Option<String> {
    let outer = m.md.methods[caller].declaring_type;
    let parent = m.typedef(outer);
    let d = m.typedef(owner);
    if d.flags & 0x1a0 != 0x100
        || d.bitfield & 1 != 0
        || m.info(d.declaring_type as u32)?.definition != Some(outer)
    {
        return None;
    }
    let name = bare(&d.name);
    let mut same =
        m.md.nested_types
            .get(
                parent.nested_start as usize
                    ..parent.nested_start.checked_add(parent.nested_count)? as usize,
            )?
            .iter()
            .filter(|&&id| bare(&m.typedef(id).name) == name);
    (*same.next()? == owner && same.next().is_none()).then_some(name)
}
fn original_input(a: &Analysis, s: &Step, r: u8, index: usize) -> bool {
    usize::from(r) == index && s.read(r).is_some_and(|id| a.root(id) == Id::from(r))
}
impl Signature {
    fn resolve(m: &Model<'_>, caller: usize, spec: u32) -> Option<Self> {
        let mid = m.native.method_spec(spec)? as usize;
        let f = m.md.methods.get(mid)?;
        let d = m.typedef(f.declaring_type);
        let instance = f.flags & 16 == 0;
        if f.flags & 7 != 6 || f.flags & 0x400 != 0 || f.parameters.len() > 5 {
            return None;
        }
        let (formal, args) = if instance && f.generic_container == -1 {
            (d.generic_container, m.native.owner_arguments(spec, 1)?)
        } else if !instance && d.generic_container == -1 {
            (f.generic_container, m.native.method_arguments(spec, 1)?)
        } else {
            return None;
        };
        let c = m.md.generic_containers.get(formal as usize)?;
        if c.parameter_count != 1
            || c.is_method == instance
            || c.owner
                != if instance {
                    f.declaring_type
                } else {
                    mid as u32
                }
        {
            return None;
        }
        let var = variable(m, caller, m.native.type_at(args[0])?)?;
        let name = ident(&m.md.generic_parameters[var as usize].name);
        let mut owner = qualified(m, f.declaring_type).or_else(|| {
            if instance && f.name == ".ctor" {
                local_nested(m, caller, f.declaring_type)
            } else {
                None
            }
        })?;
        if instance {
            owner = format!("{owner}<{name}>");
        }
        Some(Self {
            mid,
            var,
            name,
            formal,
            owner,
            instance,
        })
    }
    fn formal(&self, m: &Model<'_>, t: TypeInfo) -> bool {
        !t.by_ref
            && t.kind == if self.instance { 0x13 } else { 0x1e }
            && m.md
                .generic_containers
                .get(self.formal as usize)
                .is_some_and(|c| {
                    t.data == u64::from(c.parameter_start)
                        && m.md
                            .generic_parameters
                            .get(c.parameter_start as usize)
                            .is_some_and(|p| p.owner as i32 == self.formal && p.number == 0)
                })
    }
    // The direct ABI is invariant only for references. A naked VAR can
    // instead be passed through argv or through a shared return buffer.
    fn reference(&self, m: &Model<'_>, t: TypeInfo) -> Option<String> {
        if !reference(m, t) {
            return None;
        }
        match t.kind {
            0x1d if self.formal(m, m.native.type_at(t.data)?) => Some(format!("{}[]", self.name)),
            0x12 if m.typedef(t.definition?).generic_container < 0 => qualified(m, t.definition?),
            0x15 if self.formal(m, m.native.type_at(m.native.class_arguments(t, 1)?[0])?) => {
                Some(format!("{}<{}>", qualified(m, t.definition?)?, self.name))
            }
            _ => None,
        }
    }
    // Void wrappers may forward their original managed references directly.
    // Match metadata identities before substitution, including the MVAR's
    // owner. Matching printed type names or register counts is insufficient.
    fn forwarded(&self, a: &Analysis, s: &Step, m: &Model<'_>, caller: usize) -> Option<()> {
        let source = &m.md.methods[caller];
        let target = &m.md.methods[self.mid];
        if self.instance || source.parameters.len() != target.parameters.len() {
            return None;
        }
        for (i, ((r, _, ty), param)) in m.abi_inputs(source).zip(&target.parameters).enumerate() {
            if !original_input(a, s, r, i) {
                return None;
            }
            let input = m.info(ty as u32)?;
            let output = m.info(param.type_index as u32)?;
            if !reference(m, input)
                || !reference(m, output)
                || input.kind != output.kind
                || input.definition != output.definition
            {
                return None;
            }
            let element = |t: TypeInfo| {
                m.native.type_at(match t.kind {
                    0x1d => t.data,
                    0x15 => m.native.class_arguments(t, 1)?[0],
                    _ => return None,
                })
            };
            if !self.formal(m, element(output)?)
                || variable(m, caller, element(input)?)? != self.var
            {
                return None;
            }
        }
        Some(())
    }
    fn call(&self, m: &Model<'_>) -> Option<Dispatch> {
        let f = &m.md.methods[self.mid];
        if f.name.starts_with('.') || f.flags & 0x840 != 0 {
            return None;
        }
        let args = f
            .parameters
            .iter()
            .map(|p| self.reference(m, m.info(p.type_index as u32)?))
            .collect::<Option<Vec<_>>>()?;
        let t = m.info(f.return_type as u32)?;
        let result = match t.kind {
            1 if !t.by_ref => None,
            2 if !t.by_ref => Some("bool".into()),
            _ => Some(self.reference(m, t)?),
        };
        let name = ident(&f.name);
        let method = if self.instance {
            name
        } else {
            format!("{}.{name}<{}>", self.owner, self.name)
        };
        Some(Dispatch {
            receiver: self.instance.then(|| self.owner.clone()),
            method,
            args,
            result,
            allocation: None,
            payload: None,
        })
    }
}

impl Analysis {
    fn method_slot(&self, hidden: Id, desc: Id) -> Option<(Id, u32)> {
        let (entries, offset) = self.pointer_load(desc)?;
        if self.pointer_load(entries)? != (hidden, 56) || offset % 8 != 0 {
            return None;
        }
        Some((entries, u32::try_from(offset / 8).ok()?))
    }
    fn constructor_inputs(
        &self,
        g: &Graph,
        rest: &[Step],
        s: &Step,
        object: Id,
        delegate: bool,
    ) -> Option<()> {
        let target = op_id(s, 0)?;
        let desc = s.read(if delegate { 3 } else { 1 })?;
        if self.pointer_load(target)? != (desc, 0) {
            return None;
        }
        let entries = self.pointer_load(desc)?.0;
        let method = if delegate { Some(s.read(2)?) } else { None };
        if let Some(id) = method
            && (self.pointer_load(id)?.0 != entries || id == desc)
        {
            return None;
        }
        let mut pending = vec![entries, desc, target];
        pending.extend(method);
        for step in rest {
            if step.ins.word & 0xffe0_ffe0 == 0xaa00_03e0
                && (op_id(step, 1) == Some(object)
                    || method.is_some()
                        && step.written(1).is_some()
                        && step.written(1) == s.read(1))
            {
                continue;
            }
            let [(_, id)] = step.outputs[..] else {
                return None;
            };
            if step.ins.op != Op::Load
                || step.read(MEM) != s.read(MEM)
                || g.uses[id as usize]
                    != if id == desc || id == entries && method.is_some() {
                        2
                    } else {
                        1
                    }
            {
                return None;
            }
            pending.swap_remove(pending.iter().position(|&out| out == id)?);
        }
        if !pending.is_empty() {
            return None;
        }
        Some(())
    }
    // Join an allocation and its constructor only across a
    // private metadata lookup and a register copy, never across user work.
    fn allocation_site(
        &self,
        g: &Graph,
        m: &Model<'_>,
        caller: usize,
        hidden: Id,
        block: &[Step],
        sig: &Signature,
    ) -> Option<Allocation> {
        let (s, prior) = block.split_last()?;
        let f = &m.md.methods[sig.mid];
        if !sig.instance
            || s.ins.flow != Flow::CallIndirect
            || !matches!((f.impl_flags, f.parameters.len()), (0, 0) | (3, 2))
            || f.flags != 0x1886
            || m.info(f.return_type as u32)?.by_ref
            || m.info(f.return_type as u32)?.kind != 1
            || prior.len() > 12
        {
            return None;
        }
        let [alloc, rest @ ..] = prior else {
            return None;
        };
        let Flow::Call(target) = alloc.ins.flow else {
            return None;
        };
        let object = alloc.written(0)?;
        if m.helpers.get(&target)?.name != "il2cpp_object_new" || s.read(0)? != object {
            return None;
        }
        let delegate = f.impl_flags == 3;
        self.constructor_inputs(g, rest, s, object, delegate)?;
        let klass = context::Initializers::collect(self, g, |pc| {
            m.helpers
                .get(&pc)
                .is_some_and(|h| h.name == "il2cpp_codegen_init_class")
        })
        .identity(self.root(alloc.read(0)?));
        let (table, offset) = self.pointer_load(klass)?;
        if offset % 8 != 0 {
            return None;
        }
        let valid = |id| self.pointer_load(id) == Some((hidden, 56));
        if !valid(table) {
            let join = g
                .blocks
                .iter()
                .flat_map(|b| &b.phis)
                .find(|p| p.id == table)?;
            if join.args.is_empty() || !join.args.iter().all(|&(_, id)| valid(id)) {
                return None;
            }
        }
        let class = m.native.method_context_class(
            m.image(caller),
            m.md.methods[caller].token,
            u32::try_from(offset / 8).ok()?,
        )?;
        let ty = m.info(class)?;
        if !(ty.definition == Some(f.declaring_type)
            && reference(m, ty)
            && variable(
                m,
                caller,
                m.native.type_at(m.native.class_arguments(ty, 1)?[0])?,
            )? == sig.var)
        {
            return None;
        }
        let ty = class as i32;
        let group = if delegate {
            Some(self.method_group(m, caller, s, ty, sig)?)
        } else {
            None
        };
        Some(Allocation {
            pc: alloc.ins.pc,
            root: object,
            ty,
            group,
        })
    }
    fn open_dispatch(
        &self,
        g: &Graph,
        m: &Model<'_>,
        caller: usize,
        hidden: Id,
        b: &Block,
        index: usize,
    ) -> Option<Dispatch> {
        let s = &g.steps[index];
        let (base, offset) = self.pointer_load(op_id(s, 0)?)?;
        let indirect = offset == 16;
        if offset != 0 && !indirect {
            return None;
        }
        let desc = if indirect { s.read(1)? } else { base };
        if desc != base {
            return None;
        }
        let (entries, slot) = self.method_slot(hidden, desc)?;
        let spec =
            m.native
                .method_context_spec(m.image(caller), m.md.methods[caller].token, slot)?;
        let sig = Signature::resolve(m, caller, spec)?;
        let f = &m.md.methods[sig.mid];
        let prior = &g.steps[b.ops.start..index];
        if !indirect {
            let call = if f.name == ".ctor" {
                let allocation = self.allocation_site(
                    g,
                    m,
                    caller,
                    hidden,
                    &g.steps[b.ops.start..=index],
                    &sig,
                )?;
                Dispatch {
                    allocation: Some(allocation),
                    receiver: Some(sig.owner.clone()),
                    method: String::new(),
                    args: vec![],
                    result: None,
                    payload: None,
                }
            } else {
                sig.call(m)?
            };
            let n = u8::try_from(f.parameters.len() + usize::from(sig.instance)).ok()?;
            if s.read(n) != Some(desc)
                || !generic::private_target(s, n)
                || (0..n).any(|r| s.read(r).is_none())
            {
                return None;
            }
            if s.ins.flow == Flow::JumpIndirect {
                // The normal tail pass has already checked SP/LR.
                let ret = m.info(m.md.methods[caller].return_type as u32)?;
                if !ret.by_ref && ret.kind == 1 && call.result.is_none() {
                    sig.forwarded(self, s, m, caller)?;
                } else {
                    // A tail BR consuming the previous call must preserve the
                    // declared array result and exact caller MVAR.
                    if ret.by_ref
                        || ret.kind != 0x1d
                        || variable(m, caller, m.native.type_at(ret.data)?)? != sig.var
                        || call.result.as_ref()? != &format!("{}[]", sig.name)
                        || n != 1
                        || sig.instance
                    {
                        return None;
                    }
                    let input = prior
                        .iter()
                        .rev()
                        .take(16)
                        .find(|p| p.written(0).is_some())?;
                    if input.ins.flow != Flow::CallIndirect || input.written(0) != s.read(0) {
                        return None;
                    }
                    let upstream = self.open_dispatch(
                        g,
                        m,
                        caller,
                        hidden,
                        b,
                        b.ops.start + prior.iter().position(|v| v.ins.pc == input.ins.pc)?,
                    )?;
                    if upstream.payload.is_some()
                        || upstream.result.as_ref()? != call.args.first()?
                    {
                        return None;
                    }
                }
            }
            let target = op_id(s, 0)?;
            for id in [target, desc, entries] {
                let found = prior
                    .iter()
                    .rev()
                    .take(16)
                    .find(|p| p.outputs.iter().any(|&(_, v)| v == id))?;
                if found.read(MEM) != s.read(MEM)
                    || !matches!(found.ins.mnemonic.as_str(), "ldr" | "ldur")
                {
                    return None;
                }
            }
            return Some(call);
        }
        if s.ins.flow != Flow::CallIndirect
            || !sig.instance
            || !generic::private_target(s, 4)
            || self.pointer_load(s.read(0)?)? != (desc, 0)
            || g.uses[s.written(0)? as usize] != 0
            || f.name.starts_with('.')
            || f.flags & 0x800 != 0
            || f.flags & 0x60 == 0x40 && m.typedef(f.declaring_type).flags & 0x100 == 0
            || Self::private_invoker_reads(g, index).is_none()
        {
            return None;
        }
        let payload = self.payload(prior, s)?;
        let ty = m.info(f.return_type as u32)?;
        let reference_read = match f.parameters.as_slice() {
            [] if sig.formal(m, ty) => {
                let rx = self.root(s.read(2)?);
                let (_, _, arg) = m
                    .abi_inputs(&m.md.methods[caller])
                    .find(|&(reg, _, _)| Id::from(reg) == rx)?;
                let ty = m.info(arg as u32)?;
                if ty.definition != Some(f.declaring_type)
                    || !reference(m, ty)
                    || variable(
                        m,
                        caller,
                        m.native.type_at(m.native.class_arguments(ty, 1)?[0])?,
                    )? != sig.var
                {
                    return None;
                }
                None
            }
            [p] if ty.kind == 1 && !ty.by_ref && sig.formal(m, m.info(p.type_index as u32)?) => {
                if prior.iter().filter(|p| p.written(MEM).is_some()).count() != 1 {
                    return None;
                }
                Self::private_argument(g, prior, s, payload)?;
                let (read, slot) = self.argument_buffer(g, b, payload, entries)?;
                let klass = m.native.method_context_class(
                    m.image(caller),
                    m.md.methods[caller].token,
                    slot,
                )?;
                if variable(m, caller, m.info(klass)?)? != sig.var {
                    return None;
                }
                Some(read)
            }
            _ => return None,
        };
        Some(Dispatch {
            receiver: Some(sig.owner),
            method: ident(&f.name),
            args: vec![],
            result: reference_read.is_none().then(|| sig.name.clone()),
            allocation: None,
            payload: Some((payload, sig.name, reference_read)),
        })
    }
    pub(in crate::infer) fn bind_open_tail(
        &mut self,
        g: &Graph,
        m: &Model<'_>,
        caller: usize,
        b: &Block,
        i: usize,
    ) -> bool {
        let s = &g.steps[i];
        if self.calls.contains_key(&s.ins.pc)
            || op_id(s, 0).and_then(|id| self.pointer_load(id)).is_none()
        {
            return false;
        }
        let Some(hidden) = caller_context(self, g, m, caller) else {
            return false;
        };
        if let Some(call) = self.open_dispatch(g, m, caller, hidden, b, i) {
            self.save_dispatch(g, i, call);
            return true;
        }
        false
    }
    fn save_dispatch(&mut self, g: &Graph, i: usize, call: Dispatch) {
        let s = &g.steps[i];
        if let Some((buffer, ref ty, read)) = call.payload {
            if let Some(pc) = read {
                self.invoker_arguments.insert(pc, (buffer, ty.clone()));
            }
            if let Some(reads) = Self::private_invoker_reads(g, i)
                && !reads.contains(&buffer)
            {
                self.invoker_reads.extend(reads.map(|id| (id, buffer)));
            }
        } else if let Some(entry) = op_id(s, 0)
            && let Some((desc, 0)) = self.pointer_load(entry)
            && let Some((entries, _)) = self.pointer_load(desc)
            && g.uses[entry as usize] == 1
            && g.uses[desc as usize] == 2
        {
            self.open_reads.extend([entry, desc]);
            if let Some(group) = call
                .allocation
                .as_ref()
                .and_then(|site| site.group.as_ref())
            {
                self.open_reads.extend([group.descriptor, entries]);
            } else if g.uses[entries as usize] == 1 {
                self.open_reads.push(entries);
            }
        }
        if let Some(site) = &call.allocation {
            self.open_allocations.insert(site.pc, s.ins.pc);
            let ty = site.ty;
            let root = site.root;
            self.tags[root as usize] = Tag::Value(ty);
            for (&id, &copy) in &self.copies {
                if copy == root {
                    self.tags[id as usize] = Tag::Value(ty);
                }
            }
        }
        self.open_calls.insert(s.ins.pc, call);
    }
    pub(in crate::infer) fn bind_open(&mut self, g: &Graph, m: &Model<'_>, caller: usize) {
        let Some(hidden) = caller_context(self, g, m, caller) else {
            return;
        };
        for b in &g.blocks {
            for i in b.ops.clone() {
                let s = &g.steps[i];
                if s.ins.flow == Flow::CallIndirect
                    && !self.calls.contains_key(&s.ins.pc)
                    && let Some(call) = self.open_dispatch(g, m, caller, hidden, b, i)
                {
                    self.save_dispatch(g, i, call);
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    fn graph(words: &[u32]) -> Graph {
        let data = words
            .iter()
            .chain([&0xd65f03c0])
            .flat_map(|v| v.to_le_bytes())
            .collect::<Vec<_>>();
        Graph::build(0x4000, &data, |_| 0, 0).unwrap()
    }
    #[test]
    fn constructor_rejects_side_effects_and_a_foreign_method_table() {
        // object_new; entries = [x19+56]; x1 = target; save new receiver;
        // x3 = .ctor; x2 = method; x9 = [x3]; blr x9
        let words = [
            0x94000040, 0xf9401e68, 0xaa1703e1, 0xaa0003f5, 0xf9401903, 0xf9401102, 0xf9400069,
            0xd63f0120,
        ];
        let check = |v: &[u32]| {
            let g = graph(v);
            let mut a = Analysis::default();
            a.track(&g);
            let object = g.steps[0].written(0)?;
            a.constructor_inputs(&g, &g.steps[1..7], &g.steps[7], object, true)
        };
        assert_eq!(check(&words), Some(()));
        for (i, w) in [
            (2, 0x2a1703e1), // truncated receiver
            (3, 0xf9000020), // extra store
            (3, 0x94000020), // call between allocation and initialization
            (5, 0xf9401122), // method from another table
            (5, 0xb9402102), // W load
            (6, 0xf9400049), // not the constructor's target
        ] {
            let mut bad = words;
            bad[i] = w;
            assert_eq!(check(&bad), None, "{i} {w:x}");
        }
    }
    #[test]
    fn forwarding_preserves_argument_order_and_pointer_width() {
        let check = |copy| {
            let g = graph(&[0xaa0003f5, 0xaa0103f3, 0xaa1503e0, copy, 0xd61f0060]);
            let mut a = Analysis::default();
            a.track(&g);
            let branch = &g.steps[4];
            original_input(&a, branch, 0, 0)
                && original_input(&a, branch, 1, 1)
                && !original_input(&a, branch, 1, 0)
        };
        assert!(check(0xaa1303e1)); // mov x1,x19
        assert!(!check(0xaa1503e1)); // mov x1,x21
        assert!(!check(0x2a1303e1)); // mov w1,w19
        assert!(!check(0xaa1f03e1)); // mov x1,xzr
    }
    #[test]
    fn method_slots_require_the_actual_hidden_parameter_and_a_pointer_load() {
        let check = |base, slot| {
            let g = graph(&[0xaa0203f3, base, slot, 0xf9400028, 0xd63f0100]);
            let mut a = Analysis::default();
            a.track(&g);
            let desc = g.steps[4].read(1)?;
            a.method_slot(2, desc).map(|(_, slot)| slot)
        };
        assert_eq!(check(0xf9401e68, 0xf9400d01), Some(3));
        assert_eq!(check(0xf9401e88, 0xf9400d01), None); // wrong base
        assert_eq!(check(0xf9401268, 0xf9400d01), None); // MethodInfo.klass
        assert_eq!(check(0xf9401e68, 0xb9401901), None); // W load
        assert_eq!(check(0xf9401e68, 0xf8419101), None); // LDUR #25
    }
    #[test]
    fn method_and_class_formals_cannot_share_the_same_ordinal() {
        let mut elf = crate::native::tests::example();
        elf[0x480..0x48b].copy_from_slice(b"Example.dll");
        let input = crate::input::Inputs {
            elf,
            metadata: crate::metadata::tests::fixture(31, 4),
        };
        let mut m = Model::load(&input).unwrap();
        m.md.generic_containers = vec![crate::metadata::GenericContainer {
            owner: 0,
            is_method: true,
            parameter_start: 0,
            parameter_count: 1,
        }];
        m.md.generic_parameters = vec![crate::metadata::GenericParameter {
            owner: 0,
            name: "T".into(),
            number: 0,
            flags: 0,
            constraint_count: 0,
            constraint_start: 0,
        }];
        let sig = Signature {
            mid: 0,
            var: 0,
            name: "T".into(),
            formal: 0,
            owner: "A".into(),
            instance: false,
        };
        let t = TypeInfo {
            by_ref: false,
            attributes: 0,
            definition: None,
            kind: 0x1e,
            data: 0,
        };
        assert!(sig.formal(&m, t));
        assert!(!sig.formal(&m, TypeInfo { kind: 0x13, ..t }));
        assert!(!sig.formal(&m, TypeInfo { by_ref: true, ..t }));
        assert!(!sig.formal(&m, TypeInfo { data: 1, ..t }));
        m.md.generic_parameters[0].owner = 1;
        assert!(!sig.formal(&m, t));
    }
    #[test]
    fn copied_argument_still_requires_the_exact_class_flag_and_reference_path() {
        let check = |load, branch| {
            let g = graph(&[
                0xaa1603e4, 0xf9400909, 0xb9402929, branch, load, 0xf9400d01, 0xd10043a3,
                0xaa1803e2, 0xf9400020, 0xf81f03a4, 0xf9400828, 0xd63f0100,
            ]);
            let mut a = Analysis::default();
            a.track(&g);
            let value = a.payload(&g.steps[5..11], &g.steps[11])?;
            Analysis::private_argument(&g, &g.steps[5..11], &g.steps[11], value)?;
            a.argument_buffer(&g, &g.blocks[2], value, 8)
        };
        assert_eq!(check(0xf94002c4, 0x37f80049), Some((0x4010, 2)));
        assert_eq!(check(0xf94002e4, 0x37f80049), None);
        assert_eq!(check(0xf84086c4, 0x37f80049), None); // post-index
        assert_eq!(check(0xb94002c4, 0x37f80049), None); // short read
        assert_eq!(check(0xf94002c4, 0x36f80049), None);
    }
}
