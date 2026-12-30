//! A verified interface lookup can pass a large closed value by copy.
//! Keep the physical stack writes and read the copy at the call.
use super::*;
use crate::graph::MEM;

impl Analysis {
    pub(super) fn interface_values(
        &mut self,
        g: &Graph,
        m: &Model<'_>,
        interfaces: &HashMap<Id, Interface>,
    ) {
        let frames = std::cell::OnceCell::new();
        for b in &g.blocks {
            for i in b.ops.clone() {
                let s = &g.steps[i];
                if s.ins.flow != Flow::CallIndirect
                    || self.calls.contains_key(&s.ins.pc)
                    || s.written(0).is_none_or(|id| g.uses[id as usize] != 0)
                {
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
                    || !lookup.strict
                    || self.context_classes.contains_key(&lookup.class)
                    || s.read(0).map(|v| self.root(v)) != Some(lookup.object)
                {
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
                let prior = &g.steps[b.ops.start.max(i.saturating_sub(32))..i];
                if let Some(value) = self.interface_copy(prior, s, frame, bytes) {
                    self.calls.insert(s.ins.pc, lookup.method);
                    self.indirect_values.insert(s.ins.pc, value);
                }
            }
        }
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
