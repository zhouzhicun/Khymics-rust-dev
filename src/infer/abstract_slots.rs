//! A missing concrete entry is not a method. A verified abstract declaration
//! can still describe a runtime virtual call through that exact slot.
use super::*;
use crate::graph::MEM;

fn declaration(m: &Model<'_>, ty: i32, slot: u32) -> Option<usize> {
    let t = m.info(ty as u32)?;
    let class = t.definition?;
    let d = m.md.types.get(class as usize)?;
    if t.kind != 0x12
        || t.by_ref
        || d.generic_container != -1
        || d.flags & 0x20 != 0
        || d.bitfield & 1 != 0
        || slot >= d.vtable_count
    {
        return None;
    }
    let token = *m
        .md
        .vtable_methods
        .get(d.vtable_start.checked_add(slot)? as usize)?;
    // In marked usage words 1 encodes Invalid, payload zero. Never reinterpret
    // a malformed MethodDef, a MethodSpec or an unknown tag as a declaration.
    let mid = if token == 1 && matches!(m.md.version, 27 | 29 | 31 | 39) && d.flags & 0x180 == 0x80
    {
        let start = d.method_start as usize;
        let end = start.checked_add(d.method_count as usize)?;
        let mut possible =
            m.md.methods
                .get(start..end)?
                .iter()
                .enumerate()
                .filter(|(_, f)| u32::from(f.slot) == slot);
        let (ordinal, f) = possible.next()?;
        // Exactly one abstract virtual declaration, neither final nor static.
        if possible.next().is_some() || f.flags & 0x470 != 0x440 {
            return None;
        }
        start + ordinal
    } else if token >> 29 == 3 && (m.md.version == 24 || token & 1 != 0) {
        Analysis::virtual_method(m, ty, slot)?
    } else {
        return None;
    };
    let f = m.md.methods.get(mid)?;
    (f.declaring_type == class && indirect::register_call(m, f)).then_some(mid)
}

impl Analysis {
    pub(super) fn rebind_virtuals(
        &mut self,
        g: &Graph,
        m: &Model<'_>,
        method: usize,
        facts: &Facts,
    ) {
        let Some(l) = layout(m.md.version) else {
            return;
        };
        let mut candidates = Vec::new();
        for block in &g.blocks {
            for i in block.ops.clone() {
                let s = &g.steps[i];
                if s.ins.flow != Flow::CallIndirect
                    || s.ins.mnemonic != "blr"
                    || self.calls.contains_key(&s.ins.pc)
                {
                    continue;
                }
                let Some(target) = op_id(s, 0) else { continue };
                let Some(&load) = self.loads.get(&target) else {
                    continue;
                };
                let Some(base) = self.loads.get(&load.root) else {
                    continue;
                };
                let Some(off) = load.offset.checked_sub(l.vtable) else {
                    continue;
                };
                let Ok(slot) = u32::try_from(off / 16) else {
                    continue;
                };
                if off < 0
                    || off % 16 != 0
                    || load.index.is_some()
                    || base.offset != 0
                    || base.index.is_some()
                    || s.read(0).map(|v| self.root(v)) != Some(base.root)
                {
                    continue;
                }
                candidates.push((
                    s,
                    load,
                    slot,
                    base.root,
                    &g.steps[block.ops.start.max(i.saturating_sub(24))..i],
                ));
            }
        }
        // Restrict the extra work to previously unresolved paired virtual
        // reads. New return types can unlock the next call in a chain.
        for _ in 0..8 {
            let before = self.calls.len();
            candidates.retain(|&(s, load, slot, rx, prior)| {
                let Some(ty) = self.ty(rx) else { return true };
                let Some(mid) = declaration(m, ty, slot) else {
                    return false;
                };
                let mask = m.param_mask(&m.md.methods[mid]);
                let hidden = (mask & 255).count_ones() as u8;
                let Some(info) = s.read(hidden) else {
                    return false;
                };
                let Some(mem) = s.read(MEM) else { return false };
                let Some(target) = op_id(s, 0) else {
                    return false;
                };
                let read = |id| {
                    prior.iter().rev().any(|p| {
                        p.ins.op == Op::Load
                            && p.read(MEM) == Some(mem)
                            && p.ins
                                .memory
                                .as_ref()
                                .is_some_and(|q| !q.writeback && !q.post_index && q.index.is_none())
                            && p.outputs.iter().any(|&(_, out)| out == id)
                    })
                };
                if hidden < 8
                    && (mask & 255) == (1u128 << hidden) - 1
                    && reg(&s.ins.operands[0]).is_some_and(|r| r > hidden)
                    && read(load.root)
                    && read(target)
                    && read(self.root(info))
                    && self.confirm_pair(s, load, hidden)
                {
                    self.calls.insert(s.ins.pc, mid);
                }
                false
            });
            if self.calls.len() == before {
                break;
            }
            self.solve(g, m, method, facts);
            if candidates.is_empty() {
                break;
            }
        }
    }
}
