//! A closed delegate inside an unboxed value may receive a bool through
//! a shared trampoline. Prove both registered offsets, a fresh non-null
//! receiver and its exact one-byte argument before exposing the call.
use super::*;

fn registered(m: &Model<'_>, ty: i32, offset: i64) -> Option<Field> {
    let info = m.info(ty as u32)?;
    let owner = m.md.types.get(info.definition? as usize)?;
    let all = fields(m, ty)?;
    if info.by_ref
        || info.kind != 0x11
        || owner.bitfield & 3 != 1
        || owner.flags & 0x18 != 0
        || owner.generic_container != -1
        || owner.field_count > 128
        || all.len() != owner.field_count as usize
        || all.iter().any(|f| f.is_static || f.width <= 0)
    {
        return None;
    }
    let field = container(all, offset, 1)?;
    let name = crate::model::ident(&m.md.fields.get(field.number)?.name);
    if all
        .iter()
        .filter(|f| crate::model::ident(&m.md.fields[f.number].name) == name)
        .count()
        != 1
        || container(all, field.offset, field.width)?.number != field.number
    {
        return None;
    }
    Some(field)
}

fn argument(head: &[Step], prior: &[Step], call: &Step, sp: i64, addr: i64) -> Option<bool> {
    // STRB Wt,[SP,#imm]; three pointer loads; ADD X1,SP,#imm; BLR Xt
    let [store, a, b, c, add] = prior else {
        return None;
    };
    let off = i64::from((store.ins.word >> 10) & 4095);
    if store.ins.word & 0xffc0_03e0 != 0x3900_03e0
        || add.ins.word & 0xffc0_03ff != 0x9100_03e1
        || add.written(1) != call.read(1)
        || store.read(SP) != add.read(SP)
        || i64::from((add.ins.word >> 10) & 4095) != off
        || sp.checked_add(off)? != addr
        || sp % 16 != 0
        || addr >= 0
        || store.written(MEM) != call.read(MEM)
        || [a, b, c]
            .iter()
            .any(|s| s.ins.word & 0xffc0_0000 != 0xf940_0000 || s.read(MEM) != call.read(MEM))
    {
        return None;
    }
    let src = (store.ins.word & 31) as u8;
    if src == 31 {
        return Some(false);
    }
    let id = store.read(src)?;
    let def = head
        .iter()
        .rev()
        .take(8)
        .find(|s| s.written(src) == Some(id))?;
    match def.ins.word & !31 {
        0x5280_0000 => Some(false),
        0x5280_0020 => Some(true),
        _ => None,
    }
}

impl Analysis {
    pub(in crate::infer) fn embedded_callbacks(&mut self, g: &Graph, m: &Model<'_>, method: usize) {
        let Some(owner) = m.md.methods.get(method) else {
            return;
        };
        if owner.flags & 16 != 0
            || !self.addressable_values[0]
            || self.ty(0) != Some(m.typedef(owner.declaring_type).byval_type)
        {
            return;
        }
        let frames = std::cell::OnceCell::new();
        for block in &g.blocks {
            let [pred] = block.preds[..] else {
                continue;
            };
            let head = &g.blocks[pred];
            let Some(i) = block
                .ops
                .start
                .checked_add(5)
                .filter(|&n| n < block.ops.end)
            else {
                continue;
            };
            let call = &g.steps[i];
            if call.ins.flow != Flow::CallIndirect
                || self.calls.contains_key(&call.ins.pc)
                || head.edges.get(1) != Some(&block.start)
            {
                continue;
            }
            let prior = &g.steps[block.ops.start..i];
            let before = &g.steps[head.ops.clone()];
            let prove = || {
                let [.., guard] = before else {
                    return None;
                };
                if guard.ins.word >> 24 != 0xb4 || head.edges.first() == Some(&block.start) {
                    return None;
                }
                let rx = op_id(guard, 0)?;
                let origin = self.loads.get(&rx)?;
                if origin.root != 0 || origin.index.is_some() || self.ty(rx).is_some() {
                    return None;
                }
                let register = reg(&guard.ins.operands[0])?;
                let load = before
                    .iter()
                    .rev()
                    .take(8)
                    .find(|s| s.written(register) == Some(rx))?;
                if load.ins.word & 0xffc0_0000 != 0xf940_0000 {
                    return None;
                }
                let offset = origin.offset.checked_add(16)?;
                let outer = registered(m, self.ty(0)?, offset)?;
                let delta = offset.checked_sub(outer.offset)?;
                let leaf = registered(m, outer.ty, delta.checked_add(16)?)?;
                let ty = m.info(leaf.ty as u32)?;
                if delta < 0
                    || delta.checked_add(8)? > outer.width
                    || leaf.offset != 16 + delta
                    || leaf.width != 8
                    || ty.kind != 0x15
                    || ty.attributes & 0x57 != 6
                    || !crate::layout::closed_element(m, ty)
                {
                    return None;
                }
                let (mid, sig, fields) = invoke(m, leaf.ty)?;
                let [p] = sig.parameters.as_slice() else {
                    return None;
                };
                let open = &m.md.methods[mid];
                let t = m.info(p.type_index as u32)?;
                if t.by_ref
                    || t.kind != 2
                    || m.info(open.parameters.first()?.type_index as u32)?.kind != 0x13
                    || m.info(sig.return_type as u32)?.kind != 1
                    || m.param_mask(&sig) != 3
                    || !generic::private_target(call, 2)
                {
                    return None;
                }
                let ids = arguments(call, 3)?;
                for (id, name) in ids
                    .into_iter()
                    .zip(["invoke_impl", "method_code", "method"])
                {
                    let word = self.loads.get(&id)?;
                    let f = field(m, leaf.ty, word.offset, 8, false)?;
                    if word.root != rx
                        || word.index.is_some()
                        || !fields.contains(&f.number)
                        || m.md.fields.get(f.number)?.name != name
                        || g.uses[id as usize] != 1
                        || !prior[1..4]
                            .iter()
                            .any(|s| s.outputs.iter().any(|&(_, out)| out == id))
                    {
                        return None;
                    }
                }
                let (sp, slots) = frames
                    .get_or_init(|| stack::indirect_frames(g))
                    .get(&call.ins.pc)?;
                let flag = argument(before, prior, call, *sp, slots[1]?)?;
                Some(((mid, sig, rx, ids), flag, outer.number, leaf))
            };
            if let Some((site, flag, number, leaf)) = prove() {
                self.embedded_args.insert(call.ins.pc, flag);
                self.embedded_receivers.insert(site.2, (number, leaf));
                self.tags[site.2 as usize] = Tag::Value(leaf.ty);
                self.record_delegate(g, call.ins.pc, site);
            }
        }
    }
}
#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn trampoline_needs_a_fresh_boolean_at_the_exact_frame_address() {
        let words = [
            0x52800029u32,
            0x3901a3e9,
            0xf9402100,
            0xf9400d09,
            0xf9401502,
            0x9101a3e1,
            0xd63f0120,
            0xd65f03c0,
        ];
        let check = |at: usize, word: u32, sp: i64, addr: i64| {
            let mut code = words;
            code[at] = word;
            let bytes: Vec<_> = code.into_iter().flat_map(u32::to_le_bytes).collect();
            let g = Graph::build(0x1000, &bytes, |_| 0, 0).unwrap();
            argument(&g.steps[..1], &g.steps[1..6], &g.steps[6], sp, addr)
        };
        assert_eq!(check(1, words[1], -224, -120), Some(true));
        assert_eq!(check(1, 0x3901a3ff, -224, -120), Some(false));
        for (at, word) in [
            (0, 0x52800049),
            (0, 0x52800028),
            (1, 0x3901a7e9),
            (5, 0x9101a7e1),
            (2, 0xb9402100),
        ] {
            assert_eq!(check(at, word, -224, -120), None);
        }
        assert_eq!(check(1, words[1], -224, -119), None);
        assert_eq!(check(1, words[1], -96, 8), None);
    }
}
