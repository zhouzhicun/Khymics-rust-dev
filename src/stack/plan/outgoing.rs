//! Match outgoing scalar arguments to exact SP stores in the same block.
//! A location is tied to one BL, never forwarded across a call or join.
use super::*;
use crate::{arm64::Op, graph::MEM};

// Walk memory versions backwards. A partial store shadows the earlier
// definition even if the partial value itself is unknown. Only skip disjoint
// stores with the very same base and no writeback.
pub(super) fn producer(
    g: &Graph,
    block: usize,
    call: usize,
    offset: i64,
    bytes: i64,
) -> Option<Site> {
    let mut version = g.steps[call].read(MEM)?;
    let end = offset.checked_add(bytes)?;
    for i in (g.blocks[block].ops.start..call).rev().take(64) {
        let s = &g.steps[i];
        if s.ins.flow != Flow::Next
            || s.written(SP).is_some()
            || matches!(s.ins.op, Op::Opaque | Op::Atomic)
        {
            return None;
        }
        let Some(out) = s.written(MEM) else {
            if s.ins.op == Op::Store {
                return None;
            }
            continue;
        };
        let mem = s.ins.memory.as_ref()?;
        if s.ins.op != Op::Store
            || out != version
            || mem.base != "sp"
            || mem.writeback
            || mem.index.is_some()
        {
            return None;
        }
        let (width, count) = layout(&s.ins)?;
        for n in 0..count {
            let start = mem.offset.checked_add(n as i64 * width)?;
            if start < end && offset < start.checked_add(width)? {
                return (start == offset && width == bytes).then_some(Site { block, i, n });
            }
        }
        version = s.read(MEM)?;
    }
    None
}

impl Scan {
    pub(super) fn outgoing_scalars(&self, g: &Graph, plan: &mut Plan, m: &Model<'_>, a: &Analysis) {
        for &i in &self.unbounded {
            let call = &g.steps[i];
            let Flow::Call(target) = call.ins.flow else {
                continue;
            };
            let Some(id) = m.unique(target) else { continue };
            let def = &m.md.methods[id];
            if def.generic_container >= 0
                || m.typedef(def.declaring_type).generic_container >= 0
                || matches!(def.name.as_ref(), ".ctor" | ".cctor")
                || a.specialized.contains_key(&call.ins.pc)
                || m.helpers.contains_key(&target)
                || def.parameters.len() > 64
            {
                continue;
            }
            // Use the same AAPCS64 allocation as the call emitter. A
            // register-resident HFA consumes its vector lanes. On the
            // stack we accept only ordinary 8-byte argument slots.
            let mut spills = Vec::new();
            m.layout(def, |n, r| {
                if r == u8::MAX {
                    spills.push(n)
                }
            });
            if spills.is_empty()
                || !def.parameters.iter().all(|p| {
                    m.info(p.type_index as u32).is_some_and(|t| {
                        !t.by_ref
                            && (matches!(t.kind, 2..=13)
                                || crate::infer::reference(m, t)
                                || t.kind == 0x11
                                    && (m.hfa(p.type_index).is_some()
                                        || crate::infer::enum_storage(m, p.type_index).is_some()))
                    })
                })
            {
                continue;
            }
            let block = g.blocks.partition_point(|b| b.ops.end <= i);
            for (slot, parameter) in spills.into_iter().enumerate() {
                let Some(t) = m.info(def.parameters[parameter].type_index as u32) else {
                    break;
                };
                let bytes = match t.kind {
                    8 | 9 | 12 => 4,
                    10 | 11 | 13 => 8,
                    // A spilled composite may move every subsequent slot.
                    0x11 => break,
                    _ => continue,
                };
                let Some(store) = producer(g, block, i, slot as i64 * 8, bytes) else {
                    continue;
                };
                let pc = g.steps[store.i].ins.pc;
                let Some(&base) = plan.slots.get(&pc) else {
                    continue;
                };
                let place = base + bytes * store.n as i64;
                // Reconstructing an argument is weaker than proving the
                // original store unobservable. Retain it on any other use.
                let private = self.unbounded.len() == 1
                    && self.pointer_slots.is_empty()
                    && self.highest_escape.is_none()
                    && self
                        .slots
                        .get(&place)
                        .is_some_and(|s| !s.blocked && s.sites.len() == 1);
                plan.actions.insert(
                    (pc, store.n),
                    Action::Argument {
                        call: call.ins.pc,
                        parameter: parameter as u8,
                        kind: t.kind,
                        private,
                    },
                );
            }
        }
    }
}
