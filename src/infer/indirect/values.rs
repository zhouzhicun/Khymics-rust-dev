//! A verified interface lookup can pass a large closed value by copy
//! or return one through X8. Preserve physical stack accesses in order.
use super::*;
use crate::graph::{MEM, V0};
use std::collections::HashSet;

// An unresolved BL conservatively reads every argument register. Those
// synthetic edges can carry clobbers through phis and are preserved as
// Native.After. A real V2/V3 consumer would conflict with an X8 result.
fn upper_consumers(g: &Graph, unknown: impl Fn(u64) -> bool) -> HashSet<Id> {
    let upper = |r| r == V0 + 2 || r == V0 + 3;
    let phis: HashMap<_, _> = g
        .blocks
        .iter()
        .flat_map(|b| &b.phis)
        .filter(|p| upper(p.reg))
        .map(|p| (p.id, p))
        .collect();
    let mut live = HashSet::new();
    let mut pending = Vec::new();
    for step in &g.steps {
        if matches!(step.ins.flow,Flow::Call(addr) if unknown(addr)) {
            continue;
        }
        pending.extend(
            step.inputs
                .iter()
                .filter_map(|&(r, v)| upper(r).then_some(v)),
        );
    }
    while let Some(v) = pending.pop() {
        if live.insert(v)
            && let Some(p) = phis.get(&v)
        {
            pending.extend(p.args.iter().map(|&(_, v)| v));
        }
    }
    live
}

impl Analysis {
    pub(super) fn interface_values(
        &mut self,
        g: &Graph,
        m: &Model<'_>,
        interfaces: &HashMap<Id, Interface>,
        facts: &Facts,
    ) {
        let frames = std::cell::OnceCell::new();
        let upper = std::cell::OnceCell::new();
        let unknown = |addr| m.unique(addr).is_none() && !m.helpers.contains_key(&addr);
        let upper_live = |id: Id| {
            g.uses[id as usize] != 0
                && upper
                    .get_or_init(|| upper_consumers(g, unknown))
                    .contains(&id)
        };
        for b in &g.blocks {
            for i in b.ops.clone() {
                let s = &g.steps[i];
                if s.ins.flow != Flow::CallIndirect || self.calls.contains_key(&s.ins.pc) {
                    continue;
                }
                let Some(&load) = op_id(s, 0).and_then(|id| self.loads.get(&id)) else {
                    continue;
                };
                let Some(lookup) = interfaces.get(&load.root) else {
                    continue;
                };
                if load.index.is_some()
                    || load.offset != 0
                    || s.read(0).map(|v| self.root(v)) != Some(lookup.object)
                {
                    continue;
                }
                if s.written(0).is_none_or(|id| g.uses[id as usize] != 0) {
                    self.forward_interface(g, m, s, &g.steps[i + 1..b.ops.end], lookup, facts);
                    continue;
                }
                let prior = &g.steps[b.ops.start.max(i.saturating_sub(32))..i];
                if let Some(ctx) = self.context_classes.get(&lookup.class) {
                    // interfaces() already verifies both arms of joined RGCTX
                    // dispatch, including constant-offset slots.
                    if ctx.declaration == lookup.ty
                        && let Some((sig, bytes)) = crate::specialize::interface_result(
                            m,
                            ctx.declaration,
                            lookup.method,
                            &ctx.arguments,
                        )
                        && bytes > 16
                        && let Some(&frame) = frames
                            .get_or_init(|| stack::indirect_frames(g))
                            .get(&s.ins.pc)
                        && ![V0 + 2, V0 + 3]
                            .into_iter()
                            .filter_map(|r| s.written(r))
                            .any(upper_live)
                        && let Some(value) = self.interface_buffer(
                            g,
                            prior,
                            s,
                            frame,
                            bytes,
                            sig.parameters.len() as u8 + 1,
                        )
                    {
                        self.calls.insert(s.ins.pc, lookup.method);
                        self.specialized.insert(s.ins.pc, (sig, String::new()));
                        self.indirect_values.insert(s.ins.pc, value);
                    }
                    continue;
                }
                if !lookup.strict {
                    continue;
                }
                let method = &m.md.methods[lookup.method];
                let [param] = method.parameters.as_slice() else {
                    continue;
                };
                let Some(ret) = m.info(method.return_type as u32) else {
                    continue;
                };
                let class = m.typedef(method.declaring_type);
                if method.generic_container != -1
                    || class.generic_container != -1
                    || ret.kind != 1
                    || ret.by_ref
                    || m.param_mask(method) != 3
                    || m.result_mask(method) != 0
                {
                    continue;
                }
                let Some(bytes) = m
                    .info(param.type_index as u32)
                    .and_then(|t| crate::layout::indirect_size(m, t))
                else {
                    continue;
                };
                let Some(&frame) = frames
                    .get_or_init(|| stack::indirect_frames(g))
                    .get(&s.ins.pc)
                else {
                    continue;
                };
                if let Some(value) = self.interface_copy(prior, s, frame, bytes) {
                    self.calls.insert(s.ins.pc, lookup.method);
                    self.indirect_values.insert(s.ins.pc, value);
                }
            }
        }
    }

    fn interface_buffer(
        &mut self,
        g: &Graph,
        prior: &[Step],
        s: &Step,
        frame: (i64, [Option<i64>; 9]),
        bytes: u8,
        hidden: u8,
    ) -> Option<Indirect> {
        if reg(s.ins.operands.first()?)? == 8 {
            return None;
        }
        let target = op_id(s, 0)?;
        let descriptor = s.read(hidden)?;
        let pos = prior
            .iter()
            .rposition(|p| p.outputs.iter().any(|&(_, v)| v == target))?;
        let pair = &prior[pos];
        if pair.ins.mnemonic != "ldp"
            || stack::layout(&pair.ins) != Some((8, 2))
            || pair
                .ins
                .memory
                .as_ref()
                .is_none_or(|q| q.writeback || q.post_index || q.index.is_some())
            || pair.written(hidden) != Some(descriptor)
            || (0..hidden).any(|r| s.read(r).is_none() || frame.1[r as usize].is_some())
            || [0, 1, V0, V0 + 1]
                .iter()
                .any(|&r| s.written(r).is_some_and(|id| g.uses[id as usize] != 0))
        {
            return None;
        }
        // One local X8 definition. A surviving scratch value or a pointer
        // copied elsewhere before BLR cannot establish a private buffer.
        let ops = &prior[pos + 1..];
        if ops.iter().filter(|p| p.written(8).is_some()).count() != 1
            || ops.iter().any(|p| p.read(8).is_some())
        {
            return None;
        }
        let value = Self::indirect_copy(ops, s, pair.read(MEM)?, frame, (8, bytes))?;
        self.confirm_pair(s, *self.loads.get(&target)?, hidden)
            .then_some(value)
    }

    fn interface_copy(
        &mut self,
        ops: &[Step],
        s: &Step,
        frame: (i64, [Option<i64>; 9]),
        bytes: u8,
    ) -> Option<Indirect> {
        let read = |id| {
            ops.iter().find(|p| {
                matches!(p.ins.mnemonic.as_str(), "ldr" | "ldur" | "ldp")
                    && p.ins
                        .memory
                        .as_ref()
                        .is_some_and(|q| !q.writeback && !q.post_index && q.index.is_none())
                    && p.outputs.iter().any(|&(_, out)| out == id)
            })
        };
        let target = op_id(s, 0)?;
        read(target)?;
        read(s.read(2)?)?;
        let mem = ops.iter().find_map(|p| p.read(MEM))?;
        let value = Self::indirect_copy(ops, s, mem, frame, (1, bytes))?;
        self.confirm_pair(s, *self.loads.get(&target)?, 2)
            .then_some(value)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn real_upper_lanes_are_distinct_from_unknown_call_inputs() {
        let data = [0xd63f0120u32, 0x1e204045, 0x94000080, 0xd65f03c0] // BLR, fmov s5,s2, BL, ret
            .into_iter()
            .flat_map(u32::to_le_bytes)
            .collect::<Vec<_>>();
        let mask = crate::graph::bit(V0 + 3);
        let g = Graph::build(0x1000, &data, |_| mask, 0).unwrap();
        let real = upper_consumers(&g, |_| true);
        let all = upper_consumers(&g, |_| false);
        let lane = |n| g.steps[0].written(V0 + n).unwrap();
        assert!(real.contains(&lane(2)));
        assert!(!real.contains(&lane(3)));
        assert!(all.contains(&lane(3)));
    }

    #[test]
    fn interface_result_needs_private_x8_and_the_same_dispatch_pair() {
        let run = |ops: &[u32], target: u32, after: &[u32]| {
            let data = [0xd10203ffu32] // sub sp,sp,#128
                .into_iter()
                .chain(ops.iter().copied())
                .chain([target])
                .chain(after.iter().copied())
                .chain([0xd65f03c0])
                .flat_map(u32::to_le_bytes)
                .collect::<Vec<_>>();
            let g = Graph::build(0x1000, &data, |_| 0, 0).unwrap();
            let mut a = Analysis::default();
            a.track(&g);
            let i = ops.len() + 1;
            let s = &g.steps[i];
            let frame = stack::indirect_frames(&g)[&s.ins.pc];
            let result = a.interface_buffer(&g, &g.steps[1..i], s, frame, 32, 2);
            assert_eq!(result.is_some(), a.dispatch_reads.contains_key(&s.ins.pc));
            result.map(|v| (v.reg, v.offset, v.bytes))
        };
        let check = |ops: &[u32], after: &[u32]| run(ops, 0xd63f0120, after);
        let ops = [
            0xa9400809, // ldp x9,x2,[x0]
            0x910183e8, // add x8,sp,#96
            0xaa1503e0, // mov x0,x21
            0x2a1603e1, // mov w1,w22
        ];
        assert_eq!(check(&ops, &[0xad4307e0]), Some((8, -32, 32)));
        assert_eq!(run(&ops, 0xd63f0100, &[]), None); // BLR X8
        for (i, word) in [
            (0, 0x29400809), // narrow pair
            (0, 0xa9400c09), // wrong hidden register
            (0, 0xa9402402), // reversed pair
            (1, 0x110183e8), // truncated pointer
            (1, 0x9101a3e8), // beyond entry SP
            (1, 0x910183ea), // missing X8
            (2, 0x910183e0), // receiver is a stack alias
            (3, 0x910183e1), // argument points into buffer
        ] {
            let mut bad = ops;
            bad[i] = word;
            assert_eq!(check(&bad, &[]), None, "{word:x}");
        }
        for word in [
            0xaa0803ea, // X8 copied to another register
            0x910083e8, // X8 overwritten
            0xf90033e0, // store between pair and call
            0xaa0303e2, // descriptor overwritten
            0xd10043ff, // SP changed
            0x94000080, // intervening call
        ] {
            let mut bad = ops.to_vec();
            bad.push(word);
            assert_eq!(check(&bad, &[]), None, "{word:x}");
        }
        for word in [0xaa0003e3, 0xaa0103e3, 0x1e204002] {
            // live X0, X1 or V0
            assert_eq!(check(&ops, &[word]), None, "{word:x}");
        }
    }

    #[test]
    fn indirect_interface_argument_requires_complete_copy_and_same_slot() {
        let args = [
            0x910083e1, // add x1,sp,#32
            0xf9400149, // ldr x9,[x10]
            0x3d800be0, // str q0,[sp,#32]
            0xb90033e8, // str w8,[sp,#48]
            0xf9400542, // ldr x2,[x10,#8]
        ];
        let check = |ops: &[u32]| {
            let bytes = [0xd10203ffu32]
                .into_iter()
                .chain(ops.iter().copied())
                .chain([0xd63f0120, 0xd65f03c0])
                .flat_map(u32::to_le_bytes)
                .collect::<Vec<_>>();
            let g = Graph::build(0x1000, &bytes, |_| 0, 0).unwrap();
            let mut a = Analysis::default();
            a.track(&g);
            let i = g.steps.len() - 2;
            let s = &g.steps[i];
            let frame = stack::indirect_frames(&g)[&s.ins.pc];
            a.interface_copy(&g.steps[1..i], s, frame, 20)
                .map(|v| (v.reg, v.bytes, v.offset))
        };
        assert_eq!(check(&args), Some((1, 20, -96)));
        for (i, word) in [
            (0, 0x9100c3e1), // mismatched pointer
            (0, 0x110083e1), // truncated pointer
            (1, 0xb9400149), // narrow target
            (2, 0xfd0013e0), // missing bytes
            (3, 0xb9002fe8), // overlapping copy
            (3, 0xb9003348), // object store
            (4, 0xf9400562), // unrelated lookup
            (4, 0xf9400942), // wrong slot
        ] {
            let mut bad = args;
            bad[i] = word;
            assert_eq!(check(&bad), None, "{word:x}");
        }
        let mut bad = args.to_vec();
        bad.insert(3, 0x94000080);
        assert_eq!(check(&bad), None);
    }
}
