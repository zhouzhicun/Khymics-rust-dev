use super::*;

impl Scan {
    pub(super) fn private_prefix(&self, g: &Graph, m: &Model<'_>, a: &Analysis) -> Option<i64> {
        if !self.pointer_slots.is_empty() || self.outgoing_end.is_some() {
            return None;
        }
        for &i in &self.unbounded {
            let s = &g.steps[i];
            let id = match s.ins.flow {
                Flow::Call(t) => m.unique(t),
                Flow::CallIndirect => a.calls.get(&s.ins.pc).copied(),
                _ => None,
            }?;
            let f = a
                .specialized
                .get(&s.ins.pc)
                .map_or(m.md.methods.get(id)?, |x| &x.0);
            // A scalar or homogeneous aggregate has an explicit register
            // assignment. Do not infer a split aggregate for an indirect
            // call, even if it would fit when passed as two words.
            if !crate::specialize::register_call(m, f)
                || f.parameters.iter().any(|p| {
                    !m.info(p.type_index as u32)
                        .is_some_and(|t| crate::layout::closed_element(m, t))
                        || matches!(s.ins.flow, Flow::CallIndirect)
                            && m.pair_size(p.type_index).is_some()
                })
            {
                return None;
            }
        }
        let mut limit = 0;
        for &(site, start) in &self.arguments {
            let Flow::Call(t) = g.steps[site.i].ins.flow else {
                return None;
            };
            if let Some(h) = m.helpers.get(&t) {
                if h.name != "il2cpp_value_box" || site.n != 1 || h.args != 2 {
                    return None;
                }
            } else {
                let f = m.md.methods.get(m.unique(t)?)?;
                let result = m.info(f.return_type as u32)?;
                if result.by_ref || f.generic_container >= 0 {
                    return None;
                }
                let payload = match site.n {
                    8 if result.kind == 0x11
                        && m.hfa(f.return_type).is_none()
                        && crate::layout::width(m, result)? > 16 =>
                    {
                        result
                    }
                    0 if f.flags & 16 == 0 => {
                        m.info(m.md.types.get(f.declaring_type as usize)?.byval_type as u32)?
                    }
                    _ => return None,
                };
                if payload.kind != 0x11
                    || !crate::layout::closed_element(m, payload)
                    || start.checked_add(crate::layout::width(m, payload)?)? > 0
                {
                    return None;
                }
            }
            limit = limit.min(start);
        }
        Some(limit)
    }
}
