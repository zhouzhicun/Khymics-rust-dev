//! Types for a compare-exchange retry. The loaded reference and the old
//! value returned by CAS are distinct *snapshots* of the same location.
//! Sharing a type never licenses replacing one read with the other.
use super::{
    Access, Analysis, CastDestination, Flow, Graph, HashMap, Id, Model, Op, Step,
    checked_cast::Checked, reg,
};
use crate::graph::{FLAGS, Phi};

fn inputs(phi: &Phi, latch: usize, result: Id, root: impl Fn(Id) -> Id) -> Option<(usize, Id)> {
    let &[a, b] = phi.args.as_slice() else {
        return None;
    };
    let ((Some(back), value), (Some(pre), init)) =
        (if a.0 == Some(latch) { (a, b) } else { (b, a) })
    else {
        return None;
    };
    (back == latch && pre != latch && root(value) == result).then(|| (pre, root(init)))
}

// Sign extension can give a sub-word load an X destination too. Read
// width belongs to the memory operand, not the resulting SSA register.
fn pointer_load(ins: &crate::arm64::Instruction) -> bool {
    ins.op == Op::Load
        && ins.operands.first().is_some_and(|r| r.starts_with('x'))
        && crate::stack::layout(ins) == Some((8, 1))
}

fn same_location(x: Access, y: Access) -> bool {
    match (x, y) {
        (Access::Member(i, f), Access::Member(j, g)) => i == j && f.number == g.number,
        (Access::Static(i, f), Access::Static(j, g)) => i == j && f.number == g.number,
        _ => false,
    }
}

// CMP must compare the references at pointer width. In particular Delegate
// equality, low-word equality and checking the replacement are all different.
fn retry(tail: &[Step], old: Id, observed: Id) -> Option<u64> {
    let [cmp, mov, br] = tail else { return None };
    let Flow::Conditional(pc) = br.ins.flow else {
        return None;
    };
    if br.ins.word & 0xff00_001f != 0x5400_0001
        || cmp.ins.word & 0xffe0_fc1f != 0xeb00_001f
        || mov.ins.word & 0xffff_ffe0 != 0xaa00_03e0
        || br.read(FLAGS)? != cmp.written(FLAGS)?
        || mov.read(0)? != observed
    {
        return None;
    }
    let a = cmp.read(((cmp.ins.word >> 5) & 31) as _)?;
    let b = cmp.read(((cmp.ins.word >> 16) & 31) as _)?;
    ((a, b) == (observed, old) || (a, b) == (old, observed)).then_some(pc)
}

impl Analysis {
    pub(crate) fn atomic_types(
        &self,
        g: &Graph,
        m: &Model<'_>,
        method: usize,
        checks: &HashMap<usize, Checked>,
    ) -> HashMap<Id, String> {
        let mut types = HashMap::new();
        if checks.is_empty() {
            return types;
        }
        for (i, call) in g.steps.iter().enumerate() {
            let Flow::Call(pc) = call.ins.flow else {
                continue;
            };
            if m.helpers.get(&pc) != Some(&crate::helpers::memory::CAS) {
                continue;
            }
            if let Some(group) = self.retry_types(g, m, method, checks, i) {
                types.extend(group);
            }
        }
        types
    }

    fn retry_types(
        &self,
        g: &Graph,
        m: &Model<'_>,
        method: usize,
        checks: &HashMap<usize, Checked>,
        i: usize,
    ) -> Option<Vec<(Id, String)>> {
        let call = &g.steps[i];
        let (location, ty) = self.atomic_field(m, call.read(0)?, method)?;
        let name = m.closed_type(ty)?;
        let expected = self.root(call.read(2)?);
        let replacement = self.root(call.read(1)?);
        let observed = call.written(0)?;
        let latch = g.blocks.partition_point(|b| b.ops.end <= i);
        let block = g.blocks.get(latch)?;
        let target = retry(g.steps.get(i + 1..block.ops.end)?, expected, observed)?;
        let head = &g.blocks[*g.index.get(&target)?];
        if head.ops.start >= i
            || i - head.ops.start > 128
            || block.edges.as_slice() != [target, g.steps[block.ops.end - 1].ins.pc.checked_add(4)?]
        {
            return None;
        }
        let phi = head.phis.iter().find(|p| p.id == expected)?;
        let (pre, seed) = inputs(phi, latch, observed, |v| self.root(v))?;
        let from = g.blocks.get(pre)?;
        if from.ops.len() > 256 || from.edges.as_slice() != [target] {
            return None;
        }
        let load = g.steps[from.ops.clone()].iter().find(|s| {
            s.ins.op == Op::Load
                && s.ins
                    .operands
                    .first()
                    .and_then(|r| reg(r))
                    .and_then(|r| s.written(r))
                    == Some(seed)
        })?;
        if !pointer_load(&load.ins) || !same_location(location, self.access(m, load, 0, 8)?) {
            return None;
        }
        // A throwing check either produces the replacement at a merge, or
        // guards the unmodified call result. Never narrow the latter before
        // the check; the helper's declared return type may be a base class.
        let mut result = vec![
            (seed, name.clone()),
            (expected, name.clone()),
            (observed, name.clone()),
        ];
        let t = m.info(ty as u32)?;
        for k in head.ops.clone() {
            let Some(check) = checks.get(&k) else {
                continue;
            };
            let other = m.info(check.ty as u32)?;
            if (t.kind, t.data, t.by_ref) != (other.kind, other.data, other.by_ref) {
                continue;
            }
            let value = self.root(check.value);
            let merged = match check.destination {
                CastDestination::Merge(dest) if dest == replacement => true,
                CastDestination::Guard if value == replacement => false,
                _ => continue,
            };
            let op = g.steps[head.ops.clone()]
                .iter()
                .find(|s| s.written(0) == Some(value))?;
            let Flow::Call(addr) = op.ins.flow else {
                return None;
            };
            let mid = m.unique(addr)?;
            let f = &m.md.methods[mid];
            let owner = m.typedef(f.declaring_type);
            if !matches!(m.image(mid), "mscorlib.dll" | "System.Private.CoreLib.dll")
                || owner.namespace != "System"
                || owner.name != "Delegate"
                || !matches!(f.name.as_ref(), "Combine" | "Remove")
                || f.flags & 16 == 0
                || f.generic_container != -1
                || f.parameters.len() != 2
                || self.root(op.read(0)?) != expected
                || !f
                    .parameters
                    .iter()
                    .map(|p| p.type_index)
                    .chain([f.return_type])
                    .all(|ty| {
                        m.info(ty as u32)
                            .is_some_and(|p| !p.by_ref && p.definition == Some(f.declaring_type))
                    })
            {
                return None;
            }
            if merged {
                result.push((replacement, name))
            }
            result.push((value, "global::System.Delegate".into()));
            return Some(result);
        }
        None
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn reference_seed_excludes_sign_extended_and_floating_loads() {
        let valid = |word| pointer_load(&crate::arm64::decode(word, 0x1000));
        assert!(valid(0xf940_0001)); // ldr x1, [x0]
        assert!(valid(0xf842_0e95)); // ldr x21, [x20, #32]!
        for word in [
            0xb980_0001,
            0x3980_0001,
            0x7980_0001,
            0xfd40_0001,
            0xf900_0001,
        ] {
            assert!(!valid(word));
        }
    }

    #[test]
    fn retry_phi_requires_a_single_observed_feedback_value() {
        let mut phi = Phi {
            reg: 19,
            id: 74,
            args: vec![(Some(1), 70), (Some(5), 88)],
        };
        let root = |id| if id == 88 { 82 } else { id };
        assert_eq!(inputs(&phi, 5, 82, root), Some((1, 70)));
        phi.args.reverse();
        assert_eq!(inputs(&phi, 5, 82, root), Some((1, 70)));
        assert_eq!(inputs(&phi, 5, 83, root), None);
        assert_eq!(inputs(&phi, 3, 82, root), None);
        phi.args.push((Some(3), 70));
        assert_eq!(inputs(&phi, 5, 82, root), None);
    }

    #[test]
    fn retry_requires_reference_width_non_equality_and_the_same_pair() {
        let bytes: Vec<_> = [0xeb0002bfu32, 0xaa0003f5, 0x54ffffc1, 0xd65f03c0]
            .into_iter()
            .flat_map(u32::to_le_bytes)
            .collect();
        let mut g = Graph::build(0x1000, &bytes, |_| 0, 1).unwrap();
        let tail = &mut g.steps[..3];
        let old = tail[0].read(21).unwrap();
        let observed = tail[0].read(0).unwrap();
        assert_eq!(retry(tail, old, observed), Some(0x1000));
        assert_eq!(retry(tail, old + 100, observed), None);
        for (k, bit) in [(0, 31), (1, 31), (2, 0)] {
            tail[k].ins.word ^= 1 << bit;
            assert_eq!(retry(tail, old, observed), None);
            tail[k].ins.word ^= 1 << bit;
        }
    }
}
