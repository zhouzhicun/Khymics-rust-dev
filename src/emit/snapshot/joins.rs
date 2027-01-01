//! A declaration can span multiple blocks and loop iterations. Treat
//! transparent full-register copies and phi edges as equivalences, then
//! validate all producers and all readers of each component. The existing
//! analysis supplies runtime identities, not guesses from rendered names.
use super::*;
use crate::{graph::SP, infer::Access, structure::EdgeValues};
use std::collections::{HashMap, HashSet};

// Some(true) is a reference, Some(false) is a proven null on that edge.
// No type may be inferred from a set of zero bits alone.
fn object_join(args: &[(Option<usize>, Id)], kind: impl Fn(Id) -> Option<bool>) -> bool {
    let mut has_ref = false;
    for &(pred, src) in args {
        let Some(known) = kind(src) else { return false };
        if pred.is_none() {
            return false;
        }
        has_ref |= known;
    }
    has_ref
}

mod enums;
mod places;

struct Groups(Vec<Id>);
impl Groups {
    fn root(&mut self, mut id: Id) -> Id {
        while self.0[id as usize] != id {
            let parent = self.0[id as usize];
            self.0[id as usize] = self.0[parent as usize];
            id = parent;
        }
        id
    }
    fn link(&mut self, x: Id, y: Id) {
        let (a, b) = (self.root(x), self.root(y));
        self.0[a.max(b) as usize] = a.min(b);
    }
}

fn copy(s: &Step) -> Option<(Id, Id)> {
    let w = s.ins.word;
    if w & 0xffe0_ffe0 != 0xaa00_03e0 {
        return None;
    }
    Some((
        s.read(((w >> 16) & 31) as Reg)?,
        s.written((w & 31) as Reg)?,
    ))
}

fn zero(s: &Step) -> Option<Id> {
    let w = s.ins.word;
    if w & 0xffff_ffe0 != 0xaa1f_03e0 && w & 0xffff_ffe0 != 0xd280_0000 {
        return None;
    }
    s.written((w & 31) as Reg)
}

fn same(t: TypeInfo, u: TypeInfo) -> bool {
    !t.by_ref && !u.by_ref && t.kind == u.kind && t.data == u.data
}

pub(super) fn unique_signature(m: &Model<'_>, target: usize) -> bool {
    let Some(f) = m.md.methods.get(target) else {
        return false;
    };
    let d = m.typedef(f.declaring_type);
    if d.method_count > 1024 || matches!(f.name.as_ref(), "op_Implicit" | "op_Explicit") {
        return false;
    }
    let start = d.method_start as usize;
    let Some(methods) = m.md.methods.get(start..start + d.method_count as usize) else {
        return false;
    };
    methods.iter().enumerate().all(|(n, other)| {
        start + n == target || other.name != f.name || other.parameters.len() != f.parameters.len()
    })
}

#[derive(Default)]
struct Proof {
    source: bool,
    reader: bool,
    rejected: bool,
}

impl Writer<'_> {
    fn reference_source(&self, s: &Step, r: Reg, t: TypeInfo) -> bool {
        let m = self.model;
        let returns = |ty: i32| m.info(ty as u32).is_some_and(|v| same(t, v));
        match s.ins.flow {
            Flow::Call(pc) if r == 0 && m.helpers.contains_key(&pc) => {
                let helper = &m.helpers[&pc];
                let input = match helper.name {
                    "il2cpp_object_new"
                    | "il2cpp_array_new_specific"
                    | "il2cpp_codegen_array_new_specific_u32" => 0,
                    "il2cpp_codegen_isinst" => 1,
                    _ => return false,
                };
                helper.returns
                    && s.read(input)
                        .and_then(|id| self.analysis.class(id))
                        .is_some_and(returns)
            }
            Flow::Call(_) | Flow::CallIndirect if r == 0 => {
                let id = match s.ins.flow {
                    Flow::Call(pc) => m.unique(pc),
                    _ => self.analysis.calls.get(&s.ins.pc).copied(),
                };
                let Some(raw) = id.and_then(|i| m.md.methods.get(i)) else {
                    return false;
                };
                let f = self
                    .analysis
                    .specialized
                    .get(&s.ins.pc)
                    .map_or(raw, |pair| &pair.0);
                if !returns(f.return_type)
                    || f.generic_container != -1
                    || m.typedef(f.declaring_type).generic_container != -1
                    || m.result_mask(f) != bit(0)
                {
                    return false;
                }
                f.flags & 16 != 0
                    || s.read(0)
                        .and_then(|v| self.analysis.ty(v))
                        .and_then(|ty| m.info(ty as u32))
                        .is_some_and(|u| {
                            !u.by_ref
                                && u.kind == 0x12
                                && (u.definition == Some(f.declaring_type)
                                    || f.flags & 7 == 6
                                        && m.info(m.typedef(f.declaring_type).byval_type as u32)
                                            .is_some_and(|owner| {
                                                owner.kind == 0x12 && accepts(m, u, owner)
                                            }))
                        })
            }
            Flow::Next
                if s.ins.op == Op::Load && s.ins.memory.as_ref().is_some_and(|v| !v.writeback) =>
            {
                let Some((8, n @ 1..=2)) = crate::stack::layout(&s.ins) else {
                    return false;
                };
                let Some(j) = s
                    .ins
                    .operands
                    .iter()
                    .take(n)
                    .position(|v| v.starts_with('x') && reg(v) == Some(r))
                else {
                    return false;
                };
                match self.analysis.access(m, s, j, 8) {
                    Some(Access::Member(_, f) | Access::Static(_, f) | Access::Nested(_, _, f)) => {
                        returns(f.ty)
                    }
                    Some(Access::Index {
                        base, member: None, ..
                    }) => self
                        .analysis
                        .array_element_address(m, base)
                        .and_then(|p| m.native.type_at(p))
                        .is_some_and(|v| same(t, v)),
                    _ => false,
                }
            }
            _ => false,
        }
    }

    // Some(true) supplies managed reader evidence. A null test alone is
    // compatible with a pointer and cannot establish a reference type.
    fn reference_reader(&self, i: usize, s: &Step, r: Reg, t: TypeInfo) -> Option<bool> {
        let m = self.model;
        match s.ins.flow {
            Flow::Return if r == 0 => {
                let result = m.info(m.md.methods[self.id].return_type as u32)?;
                return returns_as(m, t, result).then_some(true);
            }
            Flow::Call(_) | Flow::CallIndirect | Flow::Jump(_) | Flow::JumpIndirect => {
                self.typed_consumer(s, r, t)?;
                // Giving a formerly dynamic argument a static type can
                // redirect overload selection, including via a user-defined
                // conversion. Delegate Invoke has exactly one signature.
                if !self.analysis.delegate_receivers.contains_key(&s.ins.pc) {
                    let target = match s.ins.flow {
                        Flow::Call(pc) | Flow::Jump(pc) => m.unique(pc)?,
                        _ => *self.analysis.calls.get(&s.ins.pc)?,
                    };
                    // An allocation receiver is the destination of new,
                    // not an argument to constructor overload resolution.
                    // The checked InitializeArray intrinsic consumes the
                    // array as storage for the emitted initializer.
                    let f = &m.md.methods[target];
                    let storage = r == 0
                        && ((t.kind == 0x1d && arrays::runtime(m, target).is_some())
                            || f.name == ".ctor"
                                && f.flags & 16 == 0
                                && t.definition == Some(f.declaring_type));
                    if !storage && !unique_signature(m, target) {
                        return None;
                    }
                }
                return Some(true);
            }
            _ => {}
        }
        if matches!(s.ins.mnemonic.as_str(), "cbz" | "cbnz")
            && s.ins.operands.first()?.starts_with('x')
        {
            return Some(false);
        }
        if matches!(s.ins.op, Op::Store | Op::Load) {
            if t.kind == 0x1d && s.ins.op == Op::Load {
                let mem = s.ins.memory.as_ref()?;
                let (bytes, 1) = crate::stack::layout(&s.ins)? else {
                    return None;
                };
                if !mem.writeback
                    && reg(&mem.base) == Some(r)
                    && mem.index.as_deref().and_then(reg) != Some(r)
                    && matches!(
                        self.analysis.access(m, s, 0, bytes)?,
                        Access::Index { .. } | Access::Length(_)
                    )
                {
                    return Some(true);
                }
            }
            if self.field_consumer(i, r, t).is_some() || self.record_reader(s, r, t).is_some() {
                return Some(true);
            }
            if s.ins.op == Op::Store {
                self.typed_store(s, r, t)?;
                return Some(true);
            }
        }
        None
    }

    pub(in crate::emit) fn plan_references(
        &mut self,
        nulls: &mut EdgeValues,
        guard: bool,
        protected: bool,
    ) -> places::Plan {
        let g = self.g;
        if g.uses.len() > 131_072 || g.steps.len() > 16_384 {
            return places::Plan::default();
        }
        self.plan_enum_reads();
        let places = places::Plan::new(self, guard, protected);
        let m = self.model;
        let info = |id: Id| {
            let n = self.analysis.ty(id)?;
            let t = m.info(n as u32)?;
            (matches!(t.kind, 14 | 0x12 | 0x15 | 0x1d) && crate::infer::reference(m, t))
                .then_some((n, t))
        };
        let mut groups = Groups((0..g.uses.len() as Id).collect());
        let mut zeros = HashSet::new();
        let mut invalid = Vec::new();
        for s in &g.steps {
            if let Some((src, dst)) = copy(s) {
                groups.link(src, dst);
                if info(src).is_some() != info(dst).is_some() {
                    invalid.push(dst);
                }
            } else if let Some(id) = zero(s) {
                zeros.insert(id);
            }
        }
        // A single managed array store accepts an object. Its value can
        // merge a literal, a proven box and null without a common TypeDef.
        // The proof cannot be used to type an overloaded call or a field.
        if !self.facts.literal_values.is_empty() || !self.stack.boxed_arguments.is_empty() {
            let stores: HashSet<_> = g
                .steps
                .iter()
                .filter_map(|s| {
                    if s.ins.op != Op::Store || crate::stack::layout(&s.ins) != Some((8, 1)) {
                        return None;
                    }
                    let src = s
                        .ins
                        .operands
                        .first()?
                        .strip_prefix('x')?
                        .parse::<Reg>()
                        .ok()?;
                    let value = s.read(src)?;
                    (src < SP && g.uses[value as usize] == 1 && self.reference_array_store(s, 0))
                        .then_some(value)
                })
                .collect();
            for p in g.blocks.iter().flat_map(|b| &b.phis) {
                if stores.contains(&p.id)
                    && object_join(&p.args, |v| {
                        let root = self.analysis.root(v);
                        if zeros.contains(&root) {
                            Some(false)
                        } else {
                            self.metadata.reference(&self.facts, root).then_some(true)
                        }
                    })
                {
                    self.reference_joins.insert(p.id, "object".to_owned());
                }
            }
        }
        let mut pending = Vec::new();
        let phis = || g.blocks.iter().flat_map(|b| &b.phis).filter(|p| p.reg < SP);
        for p in phis() {
            for &(pred, id) in &p.args {
                if zeros.contains(&self.analysis.root(id)) {
                    if let Some(index) = pred {
                        pending.push((g.blocks[index].start, p.id));
                    } else {
                        invalid.push(p.id);
                    }
                } else {
                    // A tagged phi is a candidate, never proof that every
                    // predecessor was defined. Reject an untyped edge even
                    // when the analysis reached a tentative loop fixed point.
                    if info(id).is_none() || info(p.id).is_none() {
                        invalid.push(p.id);
                    }
                    groups.link(id, p.id);
                }
            }
        }
        let mut proof: HashMap<Id, Proof> = HashMap::new();
        let mut declarations = Vec::new();
        let mut known = HashMap::new();
        let mut check = |id: Id| {
            let root = groups.root(id);
            let (ty, t) = info(id)?;
            let prior = known.entry(root).or_insert((ty, t));
            if !same(prior.1, t) {
                invalid.push(id);
            }
            Some((root, t))
        };
        let mut entries = [false; 8];
        for (r, _, ty) in m.abi_inputs(&m.md.methods[self.id]) {
            if r >= 8 {
                continue;
            }
            let id = Id::from(r);
            if let Some((root, t)) = check(id)
                && m.info(ty as u32).is_some_and(|u| same(t, u))
            {
                entries[r as usize] = true;
                proof.entry(root).or_default().source = true;
            }
        }
        // A reference embedded in a register pair is not an independently
        // declared reference parameter, even if its tag describes a pointer.
        for (id, defined) in entries.into_iter().enumerate() {
            if !defined && let Some((root, _)) = check(id as Id) {
                proof.entry(root).or_default().rejected = true;
            }
        }
        for p in phis() {
            if let Some((root, _)) = check(p.id) {
                declarations.push((root, p.id));
            }
        }
        for (i, s) in g.steps.iter().enumerate() {
            let mv = copy(s);
            for &(r, id) in &s.outputs {
                if r >= SP || g.uses[id as usize] == 0 {
                    continue;
                }
                let Some((root, t)) = check(id) else { continue };
                declarations.push((root, id));
                let c = proof.entry(root).or_default();
                if mv.is_some() {
                    continue;
                }
                if self.reference_source(s, r, t) {
                    c.source = true;
                } else {
                    c.rejected = true;
                }
            }
            for &(r, id) in &s.inputs {
                if r >= SP || mv.is_some() || self.lookup_internal(i) {
                    continue;
                }
                let Some((root, t)) = check(id) else { continue };
                let c = proof.entry(root).or_default();
                if places.reader(i, id) {
                    c.reader = true;
                    continue;
                }
                match self.reference_reader(i, s, r, t) {
                    Some(strong) => c.reader |= strong,
                    None => c.rejected = true,
                }
            }
        }
        for id in invalid {
            proof.entry(groups.root(id)).or_default().rejected = true;
        }
        let mut admitted = HashMap::new();
        for (root, (ty, t)) in known {
            if proof
                .get(&root)
                .is_some_and(|c| c.source && c.reader && !c.rejected)
                && let Some(name) = self.result_name(t)
            {
                admitted.insert(root, (ty, name));
            }
        }
        for (root, id) in declarations {
            if let Some((ty, name)) = admitted.get(&root) {
                self.reference_joins.insert(id, name.clone());
                self.reference_types.insert(id, *ty);
            }
        }
        for (pc, phi) in pending {
            if self.reference_joins.contains_key(&phi) {
                nulls.insert((pc, phi), "null".into());
            }
        }
        places
    }
}

#[cfg(test)]
mod tests;
