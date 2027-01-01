//! Late virtual calls with a caller-allocated copy of a large value.
//! Preserve the by-value signature. The SP-derived pointer belongs to the
//! native calling convention, not to the original managed parameter list.
use super::*;
use crate::graph::{MEM, V0};

fn record_input(m: &Model<'_>, mid: usize) -> Option<(u8, u8)> {
    let f = m.md.methods.get(mid)?;
    let d = m.md.types.get(f.declaring_type as usize)?;
    let ret = m.info(f.return_type as u32)?;
    if d.flags & 0x20 != 0
        || d.generic_container >= 0
        || f.generic_container >= 0
        || f.flags & 0x457 != 0x46
        || f.parameters.len() > 7
        || ret.by_ref
        || !(matches!(ret.kind, 1..=13) || reference(m, ret))
    {
        return None;
    }
    let lo = d.method_start as usize;
    let hi = lo.checked_add(d.method_count as usize)?;
    if m.md
        .methods
        .get(lo..hi)?
        .iter()
        .filter(|other| other.name == f.name && other.parameters.len() == f.parameters.len())
        .count()
        != 1
        || m.abi_inputs(f).count() != 1 + f.parameters.len()
    {
        return None;
    }
    let mut found = None;
    for (r, rx, ty) in m.abi_inputs(f) {
        if rx {
            continue;
        }
        let t = m.info(ty as u32)?;
        if t.by_ref || (r >= 7 && !(V0..V0 + 8).contains(&r)) {
            return None;
        }
        if matches!(t.kind, 2..=13) || reference(m, t) || enum_storage(m, ty).is_some() {
            continue;
        }
        if r >= 7
            || t.kind != 0x11
            || found.is_some()
            || m.hfa(ty).is_some()
            || m.pair_size(ty).is_some()
        {
            return None;
        }
        let bytes =
            crate::layout::indirect_size(m, t).or_else(|| crate::layout::large_record(m, t))?;
        m.public_name(t)?;
        found = Some((r, bytes));
    }
    found
}

impl Analysis {
    pub(super) fn record_virtuals(&mut self, g: &Graph, m: &Model<'_>) -> bool {
        let mut changed = false;
        let frames = std::cell::OnceCell::new();
        for b in &g.blocks {
            for i in b.ops.clone() {
                let s = &g.steps[i];
                if s.ins.flow != Flow::CallIndirect
                    || self.calls.contains_key(&s.ins.pc)
                    || self.specialized.contains_key(&s.ins.pc)
                {
                    continue;
                }
                let prior = &g.steps[b.ops.start.max(i.saturating_sub(32))..i];
                let prove = || {
                    let rx = self.root(s.read(0)?);
                    let ty = self.ty(rx)?;
                    let info = m.info(ty as u32)?;
                    if info.kind != 0x12 || info.by_ref {
                        return None;
                    }
                    let target = op_id(s, 0)?;
                    let load = *self.loads.get(&target)?;
                    let base = self.loads.get(&load.root)?;
                    if base.root != rx
                        || base.offset != 0
                        || base.index.is_some()
                        || load.index.is_some()
                    {
                        return None;
                    }
                    let mid = Self::virtual_at_offset(m, ty, load.offset)?;
                    let f = m.md.methods.get(mid)?;
                    if Some(f.declaring_type) != info.definition {
                        return None;
                    }
                    let value = record_input(m, mid)?;
                    let hidden = Self::hidden(m, mid)?;
                    let pair = self.checked_pair(s, load, hidden)?;
                    let (sp, regs) = *frames
                        .get_or_init(|| stack::indirect_frames(g))
                        .get(&s.ins.pc)?;
                    let start = prior
                        .iter()
                        .position(|p| p.outputs.iter().any(|&(_, id)| id == load.root))?;
                    let ops = &prior[start..];
                    if ![pair.0, pair.1, load.root]
                        .into_iter()
                        .all(|v| abstract_slots::private_read(ops, s, v, || Some(sp)))
                    {
                        return None;
                    }
                    if !m.abi_inputs(f).all(|(r, _, _)| s.read(r).is_some()) {
                        return None;
                    }
                    let slot = Self::indirect_copy(ops, s, ops[0].read(MEM)?, (sp, regs), value)?;
                    Some((mid, slot, pair))
                };
                if let Some((mid, slot, pair)) = prove() {
                    self.dispatch_reads.insert(s.ins.pc, pair);
                    self.indirect_values.insert(s.ins.pc, slot);
                    self.calls.insert(s.ins.pc, mid);
                    changed = true;
                }
            }
        }
        changed
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn copied_argument_checks_tail_byte_width_and_call_clobbers() {
        let copy = |ops: &[u32]| {
            let bytes = [0xd10203ffu32, 0x910083e3]
                .into_iter()
                .chain(ops.iter().copied())
                .chain([0xd63f0120, 0xd65f03c0])
                .flat_map(u32::to_le_bytes)
                .collect::<Vec<_>>();
            let g = Graph::build(0x1000, &bytes, |_| 0, 0).unwrap();
            let at = g.steps.len() - 2;
            let call = &g.steps[at];
            let frame = stack::indirect_frames(&g)[&call.ins.pc];
            Analysis::indirect_copy(&g.steps[1..at], call, g.steps[2].read(MEM)?, frame, (3, 36))
                .map(|v| v.offset)
        };
        let pair = 0xad0103e1;
        assert_eq!(copy(&[pair, 0xb90043e8]), Some(-96));
        assert_eq!(copy(&[0xb90043e8, pair]), Some(-96));
        for tail in [0xb9003fe8, 0xb90047e8, 0xf90023e8, 0x790083e8] {
            assert_eq!(copy(&[pair, tail]), None);
        }
        assert_eq!(copy(&[pair, 0x94000200, 0xb90043e8]), None);
    }
}
