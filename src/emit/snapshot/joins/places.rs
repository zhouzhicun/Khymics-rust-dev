//! A terminal add on each incoming edge can select a managed place.
//! Read only the winning field, on that edge, after all prior effects.
//! The common LDR must be the first instruction of the join. No choice
//! can be reused as a pointer, nor cross a different exception region.
use super::*;
use crate::guard::class::pointer;

enum Source {
    Field {
        receiver: Id,
        owner: String,
        field: usize,
    },
    Element {
        receiver: Id,
        owner: String,
        index: i64,
    },
    Literal(String),
    Joined(Id),
}

#[derive(Default)]
pub(in crate::emit) struct Plan(HashMap<usize, (Id, Source)>);

// A plain string cannot implicitly convert to a primitive number. This
// remains true when a second argument is dynamic. Reject other overloads.
fn disjoint_overloads(m: &Model<'_>, mid: usize, formal: i32) -> bool {
    let f = &m.md.methods[mid];
    if !m
        .info(formal as u32)
        .is_some_and(|t| t.kind == 14 && !t.by_ref)
        || f.parameters.first().is_none_or(|p| p.type_index != formal)
    {
        return false;
    }
    let owner = m.typedef(f.declaring_type);
    let start = owner.method_start as usize;
    if owner.method_count > 1024 {
        return false;
    }
    let Some(methods) = m.md.methods.get(start..start + owner.method_count as usize) else {
        return false;
    };
    methods.iter().enumerate().all(|(i, other)| {
        i + start == mid
            || other.name != f.name
            || other.parameters.len() != f.parameters.len()
            || other
                .parameters
                .first()
                .and_then(|p| m.info(p.type_index as u32))
                .is_some_and(|t| !t.by_ref && matches!(t.kind, 4..=13))
    })
}

impl Plan {
    pub(super) fn new(w: &mut Writer<'_>, guard: bool, protected: bool) -> Self {
        let mut out = Self::default();
        if protected {
            return out;
        }
        let mut published = HashSet::new();
        if guard && !w.facts.literal_slots.is_empty() {
            for s in &w.g.steps[w.g.blocks[1].ops.clone()] {
                if matches!(s.ins.flow, Flow::Call(_))
                    && let Some(va) = s.read(0).and_then(|id| w.facts.literal_slots.get(&id))
                {
                    published.insert(*va);
                }
            }
        }
        for (i, b) in w.g.blocks.iter().enumerate() {
            if !b.phis.is_empty() {
                out.join(w, i, &published);
            }
        }
        out
    }

    fn join(&mut self, w: &mut Writer<'_>, idx: usize, published: &HashSet<u64>) -> Option<()> {
        let g = w.g;
        let b = &g.blocks[idx];
        let read = g.steps.get(b.ops.start)?;
        let (value, address, 0) = pointer(read)? else {
            return None;
        };
        if g.uses[address as usize] != 1
            || g.uses[value as usize] != 1
            || w.consumed.contains(&value)
            || w.consumed.contains(&address)
            || w.analysis.access(w.model, read, 0, 8).is_some()
        {
            return None;
        }
        let phi = b.phis.iter().find(|p| p.reg < SP && p.id == address)?;
        if phi.args.len() != b.preds.len()
            || !(2..=32).contains(&phi.args.len())
            || w.values[address as usize].is_empty()
        {
            return None;
        }
        let dst = reg(read.ins.operands.first()?)?;
        let consumer = g.steps[b.ops.start + 1..b.ops.end]
            .iter()
            .find(|s| s.read(dst) == Some(value))?;
        let m = w.model;
        let ty = match consumer.ins.flow {
            Flow::Return if dst == 0 => m.md.methods[w.id].return_type,
            Flow::Call(pc) if !m.helpers.contains_key(&pc) => {
                let mid = m.unique(pc)?;

                let f = m.md.methods.get(mid)?;
                if !crate::specialize::register_call(m, f)
                    || f.generic_container >= 0
                    || m.typedef(f.declaring_type).generic_container >= 0
                {
                    return None;
                }
                let formal = m.abi_inputs(f).find(|&(r, recv, _)| !recv && r == dst)?.2;
                if !unique_signature(m, mid) && !disjoint_overloads(m, mid, formal) {
                    return None;
                }
                formal
            }
            _ => return None,
        };
        let expected = m.info(ty as u32)?;
        if !crate::infer::reference(m, expected) {
            return None;
        }
        let name = w.result_name(expected)?;
        let mut actions = Vec::new();
        for &(pred, id) in &phi.args {
            let j = pred?;
            if j >= idx
                || g.uses[id as usize] != 1
                || w.consumed.contains(&id)
                || w.lookup.skip.get(j) == Some(&true)
            {
                return None;
            }
            let block = &g.blocks[j];
            if block.edges.as_slice() != [b.start] {
                return None;
            }
            let at = block
                .ops
                .clone()
                .rev()
                .take(4)
                .find(|&k| g.steps[k].written(phi.reg) == Some(id))?;
            // Disallow calls, faulting reads, stores and conditional exits.
            for op in &g.steps[at + 1..block.ops.end] {
                if !matches!(op.ins.flow,Flow::Jump(t) if t==b.start)
                    && !(op.ins.mnemonic == "movz" && op.ins.flow == Flow::Next)
                {
                    return None;
                }
            }
            let s = &g.steps[at];
            let source = if let Some(va) = w.facts.literal_slots.get(&id) {
                if expected.kind != 14
                    || !published.contains(va)
                    || !w.facts.fixed_slot_addresses.contains(&id)
                    || w.facts.derefs.contains_key(&id)
                    || pointer(s)?.0 != id
                {
                    return None;
                }
                Source::Literal(w.facts.slots.get(&id)?.clone())
            } else {
                // ADD Xd,Xn,#imm (non-shifted). Ask the ordinary memory
                // classifier with the selected SSA address on this edge.
                if s.ins.word & 0xffc00000 != 0x91000000 {
                    return None;
                }
                let receiver = s.read(((s.ins.word >> 5) & 31) as Reg)?;
                let root = w.analysis.root(receiver);
                let from = m.info(w.analysis.ty(root)? as u32)?;
                if !crate::infer::reference(m, from) || w.analysis.spilled_values.contains(&root) {
                    return None;
                }
                let owner = w.result_name(from)?;
                let edge = Step {
                    ins: read.ins.clone(),
                    inputs: vec![(phi.reg, id)],
                    outputs: read.outputs.clone(),
                };
                let offset = i64::from((s.ins.word >> 10) & 4095);
                match w.analysis.access(m, &edge, 0, 8)? {
                    Access::Member(base, f)
                        if root == base
                            && from.kind == 0x12
                            && !f.is_static
                            && f.offset == offset
                            && same(expected, m.info(f.ty as u32)?) =>
                    {
                        w.visible_field(from.definition?, f.number, false)?;
                        Source::Field {
                            receiver,
                            owner,
                            field: f.number,
                        }
                    }
                    Access::Index {
                        base,
                        member: None,
                        subscript: None,
                        delta,
                        ..
                    } if root == base
                        && from.kind == 0x1d
                        && same(expected, m.native.type_at(from.data)?)
                        && delta >= 0
                        && offset == 32 + 8 * delta =>
                    {
                        Source::Element {
                            receiver,
                            owner,
                            index: delta,
                        }
                    }
                    _ => return None,
                }
            };
            actions.push((at, (id, source)));
        }
        w.reference_joins.insert(address, name);
        self.0.extend(actions);
        self.0.insert(b.ops.start, (value, Source::Joined(address)));
        Some(())
    }
    pub(super) fn reader(&self, i: usize, id: Id) -> bool {
        matches!(self.0.get(&i),Some((_,Source::Field{receiver,..} | Source::Element{receiver,..})) if *receiver==id)
    }
    pub(in crate::emit) fn emit(&self, w: &mut Writer<'_>, i: usize, c: &mut Code) -> bool {
        let Some((id, source)) = self.0.get(&i) else {
            return false;
        };
        let object = |receiver: Id, owner: &str| {
            let value = &w.values[receiver as usize];
            if receiver == 0 && w.model.md.methods[w.id].flags & 16 == 0
                || w.reference_joins
                    .get(&receiver)
                    .is_some_and(|name| name == owner)
            {
                return value.clone();
            }
            format!("(({owner})(object)({value}))")
        };
        w.values[*id as usize] = match source {
            Source::Field {
                receiver,
                owner,
                field,
            } => format!(
                "{}.{}",
                object(*receiver, owner),
                w.model.md.fields[*field].name
            ),
            Source::Element {
                receiver,
                owner,
                index,
            } => format!("{}[{index}]", object(*receiver, owner)),
            Source::Literal(text) => text.clone(),
            Source::Joined(addr) => {
                let op = &w.g.steps[i];
                let dst = op.outputs[0].0;
                let ty = w.reference_joins[addr].clone();
                w.assign_value(op, dst, w.values[*addr as usize].clone(), Some(&ty), c);
                return true;
            }
        };
        true
    }
}
