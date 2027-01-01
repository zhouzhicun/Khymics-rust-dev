//! Standalone inspection of runtime-supplied Invoke bodies. The export
//! still declares a C# delegate. Calling this.Invoke here would recurse.
use super::*;

fn trampoline(g: &Graph) -> Option<(&Step, &[Step])> {
    let [block] = g.blocks.as_slice() else {
        return None;
    };
    if !block.edges.is_empty() || !block.phis.is_empty() || block.switch.is_some() {
        return None;
    }
    let [prior @ .., br] = g.steps.as_slice() else {
        return None;
    };
    if !(3..=5).contains(&prior.len())
        || br.ins.flow != Flow::JumpIndirect
        || br.ins.mnemonic != "br"
        || br.read(1) != Some(1)
        || br.read(30) != Some(30)
        || br.read(SP) != Some(Id::from(SP))
        || br.read(MEM) != Some(Id::from(MEM))
        || prior.iter().any(|s| {
            let w = s.ins.word;
            let load = w & 0xffc0_03e0 == 0xf940_0000 && s.read(0) == Some(0);
            let mov = w & 0xffe0_ffe0 == 0xaa00_03e0;
            let r = (w & 31) as u8;
            !(load || mov) || !matches!(r, 0 | 2..=17) || s.written(r).is_none()
        })
    {
        return None;
    }
    let target = reg(br.ins.operands.first()?)?;
    if !(3..=17).contains(&target) {
        return None;
    }
    let mut live = vec![br.read(target)?, br.read(0)?, br.read(2)?];
    for s in prior.iter().rev() {
        let out = s.written((s.ins.word & 31) as u8)?;
        let pos = live.iter().position(|&id| id == out)?;
        live.swap_remove(pos);
        if s.ins.op != Op::Load {
            live.push(s.read(((s.ins.word >> 16) & 31) as u8)?);
        }
    }
    live.is_empty().then_some((br, prior))
}

impl Analysis {
    // Fully shared getter: X1 is the result buffer. Setter: X1 carries
    // the generic argument. Both receive the actual MethodInfo in X2.
    pub(in crate::infer) fn runtime_trampoline(
        &self,
        g: &Graph,
        m: &Model<'_>,
        method: usize,
    ) -> Option<(u64, i32, bool)> {
        let f = m.md.methods.get(method)?;
        if f.name != "Invoke"
            || f.impl_flags != 3
            || f.flags != 0x1c6
            || m.fully_shared_methods.get(method) != Some(&(1, 0))
        {
            return None;
        }
        let (br, prior) = trampoline(g)?;
        let owner = m.md.types.get(f.declaring_type as usize)?;
        let (mid, fields) = declaration(m, owner.byval_type)?;
        let c =
            m.md.generic_containers
                .get(owner.generic_container as usize)?;
        if mid != method
            || c.owner != f.declaring_type
            || c.is_method
            || c.parameter_count != 1
            || owner.flags & 0x1a0 != 0x100
        {
            return None;
        }
        let ret = m.info(f.return_type as u32)?;
        let (ty, result) = match f.parameters.as_slice() {
            [] => (f.return_type, true),
            [p] if ret.kind == 1 && !ret.by_ref => (p.type_index, false),
            _ => return None,
        };
        let t = m.info(ty as u32)?;
        if t.kind != 0x13 || t.by_ref || t.data != u64::from(c.parameter_start) {
            return None;
        }
        let param = m.md.generic_parameters.get(c.parameter_start as usize)?;
        if param.owner as i32 != owner.generic_container || param.number != 0 {
            return None;
        }
        for (id, expected) in [
            (op_id(br, 0)?, "invoke_impl"),
            (br.read(0)?, "method_code"),
            (br.read(2)?, "method"),
        ] {
            let (object, index) = self.delegate_read(
                m,
                prior,
                self.pointer_source(prior, id)?,
                br.read(MEM)?,
                None,
            )?;
            if object != 0 || !fields.contains(&index) || m.md.fields.get(index)?.name != expected {
                return None;
            }
        }
        Some((br.ins.pc, ty, result))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn shared_dispatch_retains_the_payload_and_all_three_field_reads() {
        let valid = |words: &[u32]| {
            let bytes = words
                .iter()
                .copied()
                .flat_map(u32::to_le_bytes)
                .collect::<Vec<_>>();
            let g = Graph::build(0x1000, &bytes, |_| 0, 0).unwrap();
            trampoline(&g).is_some()
        };
        let v = [0xf9402008, 0xf9400c03, 0xf9401402, 0xaa0803e0, 0xd61f0060];
        assert!(valid(&v));
        for (k, w) in [
            (0, 0xb9402008),
            (1, 0xf9400c23),
            (2, 0xf9401401),
            (3, 0x2a0803e0),
            (4, 0xd61f0040),
        ] {
            let mut wrong = v;
            wrong[k] = w;
            assert!(!valid(&wrong));
        }
    }
}
