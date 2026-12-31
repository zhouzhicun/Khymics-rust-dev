//! Register-only arithmetic on homogeneous floating-point aggregates.
use super::*;

// The entire leaf must be pure scalar FP, with no memory, calls,
// address-relative operands, or clobbers of V8..V15. Track the exact
// dependencies so unused incoming lanes cannot suggest a wider signature.
fn arithmetic(code: &[u8], bits: u8, lanes: u8) -> bool {
    if !matches!(bits, 32 | 64) || !(2..=4).contains(&lanes) || !code.len().is_multiple_of(4) {
        return false;
    }
    let Some((&last, body)) = code.as_chunks::<4>().0.split_last() else {
        return false;
    };
    if u32::from_le_bytes(last) != 0xd65f03c0 {
        return false;
    }
    let mut deps = [0u8; 32];
    for i in 0..2 * lanes {
        deps[i as usize] = 1 << i;
    }
    let mut outputs = 0u32;
    for &raw in body {
        let word = u32::from_le_bytes(raw);
        if (word >> 22 & 1 != 0) != (bits == 64)
            || !matches!(
                word & 0xffa0fc00,
                0x1e200800 | 0x1e201800 | 0x1e202800 | 0x1e203800
            )
        {
            return false;
        }
        let a = deps[((word >> 5) & 31) as usize];
        let b = deps[((word >> 16) & 31) as usize];
        let d = (word & 31) as usize;
        if a == 0 || b == 0 || (8..16).contains(&d) {
            return false;
        }
        deps[d] = a | b;
        outputs |= 1 << d;
    }
    let result = (1 << lanes) - 1;
    outputs & result == result
        && deps[..usize::from(lanes)]
            .iter()
            .fold(0u8, |s, &v| s | v)
            .count_ones()
            == u32::from(2 * lanes)
}

fn zero_metadata(prior: &[Step], call: &Step) -> bool {
    prior
        .iter()
        .rev()
        .take(24)
        .find(|p| p.written(0).is_some())
        .is_some_and(|p| {
            matches!(
                p.ins.word,
                0xaa1f03e0 | 0x2a1f03e0 | 0xd2800000 | 0x52800000
            ) && p.written(0) == call.read(0)
        })
}

// Follow exact SSA identities across scalar copies. A prior block may
// supply a direct result, but a merged value has no matching instruction
// output and stops the proof. Check each argument in field order.
fn operands(prior: &[Step], call: &Step, bits: u8, lanes: u8, typed: impl Fn(u64) -> bool) -> bool {
    let mov = if bits == 32 { 0x1e204000 } else { 0x1e604000 };
    for first in [V0, V0 + lanes] {
        let mut values = [0; 4];
        let needed = &mut values[..usize::from(lanes)];
        for (j, v) in needed.iter_mut().enumerate() {
            let Some(id) = call.read(first + j as u8) else {
                return false;
            };
            *v = id;
        }
        let mut complete = false;
        for step in prior.iter().rev().take(96) {
            if step.ins.op == Op::Opaque {
                return false;
            }
            if let Flow::Call(pc) = step.ins.flow
                && needed
                    .iter()
                    .enumerate()
                    .all(|(i, &id)| step.written(V0 + i as u8) == Some(id))
            {
                if !typed(pc) {
                    return false;
                }
                complete = true;
                break;
            }
            let w = step.ins.word;
            if w & 0xfffffc00 == mov {
                let Some(to) = step.written(V0 + (w & 31) as u8) else {
                    return false;
                };
                if let Some(v) = needed.iter_mut().find(|id| **id == to) {
                    let Some(from) = step.read(V0 + ((w >> 5) & 31) as u8) else {
                        return false;
                    };
                    *v = from;
                }
            }
        }
        if !complete {
            return false;
        }
    }
    true
}

fn resolve(m: &Model<'_>, t: u64) -> Option<(usize, u8, u8)> {
    let code = frame(m, t, 12)?;
    let first = u32::from_le_bytes(*code.first_chunk()?);
    let bits = if first & 0x400000 != 0 { 64 } else { 32 };
    let lanes = (2..=4).find(|&n| arithmetic(code, bits, n))?;
    let mid = matching_operator(m, t, code)?;
    let f = &m.md.methods[mid];
    let d = m.md.types.get(f.declaring_type as usize)?;
    if d.generic_container != -1
        || d.flags & 7 != 1
        || d.bitfield & 3 != 1
        || d.flags & 0x18 != 8
        || f.impl_flags & 0x20 != 0
        || m.hfa(f.return_type) != Some((bits, lanes))
        || m.hfa_members(f.return_type).is_none()
        || m.param_mask(f) != ((1u128 << (2 * lanes)) - 1) << V0
        || m.result_mask(f) != ((1u128 << lanes) - 1) << V0
        || !std::iter::once(f.return_type)
            .chain(f.parameters.iter().map(|p| p.type_index))
            .all(|ix| same_type(m, ix, f.declaring_type))
    {
        return None;
    }
    // Neither frame may contain a second registered entry. That
    // would make an overlapping, shared tail indistinguishable here.
    let original = m.addresses[mid]?;
    if [t, original].into_iter().any(|pc| {
        (4..code.len())
            .step_by(4)
            .any(|off| !m.unregistered(pc + off as u64))
    }) {
        return None;
    }
    Some((mid, bits, lanes))
}

fn same_type(m: &Model<'_>, ix: i32, owner: u32) -> bool {
    m.info(ix as u32)
        .is_some_and(|t| t.kind == 0x11 && !t.by_ref && t.definition == Some(owner))
}

impl Analysis {
    pub(crate) fn bind_register_operators(
        &mut self,
        g: &Graph,
        m: &Model<'_>,
        facts: &Facts,
        caller: usize,
    ) {
        let widths = std::cell::OnceCell::new();
        let mut proofs = HashMap::new();
        for b in &g.blocks {
            let steps = &g.steps[b.ops.clone()];
            for (i, s) in steps.iter().enumerate() {
                let Flow::Call(t) = s.ins.flow else {
                    continue;
                };
                if s.ins.word >> 26 != 0x25
                    || s.read(0).is_none()
                    || s.read(V0 + 3).is_none()
                    || self.calls.contains_key(&s.ins.pc)
                    || self.specialized.contains_key(&s.ins.pc)
                    || s.written(V0).is_none_or(|v| g.uses[v as usize] == 0)
                    || !zero_metadata(&steps[..i], s)
                    || facts.init.contains(&t)
                    || !m.unregistered(t)
                {
                    continue;
                }
                let Some((mid, bits, lanes)) = *proofs.entry(t).or_insert_with(|| resolve(m, t))
                else {
                    continue;
                };
                let method = &m.md.methods[mid];
                if mid != caller
                    && s.outputs.iter().all(|&(r, id)| {
                        r == MEM || (V0..V0 + lanes).contains(&r) || g.uses[id as usize] == 0
                    })
                    && operands(&g.steps[..b.ops.start + i], s, bits, lanes, |pc| {
                        m.unique(pc).is_some_and(|id| {
                            same_type(m, m.md.methods[id].return_type, method.declaring_type)
                        })
                    })
                    && super::super::direct_results::fp_result_matches(
                        m,
                        g,
                        s,
                        method,
                        widths.get_or_init(|| crate::graph::scalar::scalar_views(g, m, caller)),
                    )
                {
                    self.calls.insert(s.ins.pc, mid);
                    self.register_operators
                        .insert(s.ins.pc, operator(&method.name).unwrap());
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn every_argument_must_reach_an_output_of_matching_precision() {
        let valid = [0x1e222800, 0x1e232821, 0xd65f03c0]; // S0=S0+S2, S1=S1+S3
        let check = |ops: &[u32], b, n| {
            arithmetic(
                &ops.iter().flat_map(|x| x.to_le_bytes()).collect::<Vec<_>>(),
                b,
                n,
            )
        };
        assert!(check(&valid, 32, 2));
        assert!(check(&[0x1e622800, 0x1e632821, 0xd65f03c0], 64, 2));
        assert!(!check(&valid, 64, 2));
        assert!(!check(&valid, 32, 3));
        assert!(!check(&valid[..2], 32, 2));
        for bad in [
            0x1e222821,
            0x1e232801,
            0x1e232821 | 0x400000,
            0x1e232a01,
            0xbd000001,
            0x1e232828,
            0x94000001,
            0xd65f03c0,
        ] {
            assert!(!check(&[valid[0], bad, valid[2]], 32, 2), "{bad:x}");
        }
        assert!(!check(
            &[0x1e222800, 0x1e232821, 0x1e212820, 0x1e212821, 0xd65f03c0],
            32,
            2
        ));
    }

    #[test]
    fn both_operands_need_ordered_lanes_from_typed_calls() {
        // Copy one pair over a second call using callee-saved low lanes.
        let words = [
            0x94000200, 0x1e204008, 0x1e204029, 0x94000300, 0x1e204002, 0x1e204023, 0x1e204100,
            0x1e204121, 0xaa1f03e0, 0x94000400, 0xd65f03c0,
        ];
        let check = |words: &[u32], skip| {
            let bytes = words
                .iter()
                .flat_map(|x| x.to_le_bytes())
                .collect::<Vec<_>>();
            let g = Graph::build(0x1000, &bytes, |_| 1 | 15 << 32, 3 << 32).unwrap();
            zero_metadata(&g.steps[..9], &g.steps[9])
                && operands(&g.steps[..9], &g.steps[9], 32, 2, |pc| pc != skip)
        };
        assert!(check(&words, 0));
        assert!(!check(&words, 0x1800));
        assert!(!check(&words, 0x1c0c));
        for (index, word) in [
            (1, 0x1e204028),
            (2, 0x1e604029),
            (4, 0x1e204022),
            (5, 0x1e204003),
            (7, 0x1e204101),
            (8, 0xd2800020),
        ] {
            let mut bad = words;
            bad[index] = word;
            assert!(!check(&bad, 0), "{word:x}");
        }
    }

    #[test]
    fn a_phi_is_not_the_last_textual_producer() {
        // Both paths can reach the second call. One path overwrites S8.
        let words = [
            0x94000200u32,
            0x1e204008,
            0x1e204029,
            0xb4000040,
            0x1e204028,
            0x94000300,
            0x1e204002,
            0x1e204023,
            0x1e204100,
            0x1e204121,
            0xaa1f03e0,
            0x94000400,
            0xd65f03c0,
        ];
        let bytes = words
            .into_iter()
            .flat_map(u32::to_le_bytes)
            .collect::<Vec<_>>();
        let g = Graph::build(0x1000, &bytes, |_| 1 | 15 << 32, 3 << 32).unwrap();
        let i = g.steps.iter().position(|s| s.ins.pc == 0x102c).unwrap();
        assert!(
            g.blocks
                .iter()
                .flat_map(|b| &b.phis)
                .any(|p| p.reg == V0 + 8)
        );
        assert!(!operands(&g.steps[..i], &g.steps[i], 32, 2, |_| true));
    }
}
