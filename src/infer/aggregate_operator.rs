//! Outlined binary operators with register or indirect aggregate results.
//! Match a complete, straight-line, relocation-free SIMD expression.
//! Operator identity comes from metadata. The arithmetic is never guessed.
use super::*;
use crate::graph::{MEM, V0, bit};
mod hfa;

pub(crate) fn operator(name: &str) -> Option<&'static str> {
    Some(match name {
        "op_Addition" => "+",
        "op_Subtraction" => "-",
        "op_Multiply" => "*",
        "op_Division" => "/",
        "op_Modulus" => "%",
        _ => return None,
    })
}

fn frame<'a>(m: &Model<'a>, pc: u64, min: usize) -> Option<&'a [u8]> {
    let f = m.native.function_frame(pc)?;
    let n = usize::try_from(f.end.checked_sub(pc)?).ok()?;
    if f.start != pc || f.has_lsda() || !(min..=1024).contains(&n) || !n.is_multiple_of(4) {
        return None;
    }
    m.native.bytes_at(pc, n)
}

// Each input byte must come from X0 or X1. Every byte of X8 must be
// written exactly once. Exclude uninitialized vector inputs and PC data.
fn expression(bytes: &[u8], size: u8) -> Option<()> {
    if !(17..=127).contains(&size) || !bytes.len().is_multiple_of(4) {
        return None;
    }
    let (&last, body) = bytes.as_chunks::<4>().0.split_last()?;
    if u32::from_le_bytes(last) != 0xd65f03c0 {
        return None;
    }
    let mut live = bit(0) | bit(1) | bit(8) | bit(MEM);
    let mut ranges = [0u128; 3];
    let mut compute = false;
    for &raw in body {
        let ins = crate::arm64::decode(u32::from_le_bytes(raw), 0);
        let (read, write) = ins.register_masks();
        if ins.flow != Flow::Next || read & !live != 0 || write & ((1u128 << V0) - 1) != 0 {
            return None;
        }
        if matches!(ins.op, Op::Load | Op::Store) {
            let addr = ins.memory.as_ref()?;
            if addr.writeback || addr.post_index || addr.index.is_some() {
                return None;
            }
            let index = match (ins.op, addr.base.as_str()) {
                (Op::Load, "x0") => 0,
                (Op::Load, "x1") => 1,
                (Op::Store, "x8") => 2,
                _ => return None,
            };
            let (stride, count) = stack::layout(&ins)?;
            let len = stride * count as i64;
            if addr.offset < 0
                || addr.offset + len > i64::from(size)
                || !ins.operands.first()?.starts_with(['q', 's', 'd'])
            {
                return None;
            }
            let mask = ((1u128 << len) - 1) << addr.offset;
            if index == 2 && mask & ranges[2] != 0 {
                return None;
            }
            ranges[index] |= mask;
        } else if matches!(ins.op, Op::Vector | Op::Float)
            && matches!(
                ins.mnemonic.as_str(),
                "fadd" | "fsub" | "fmul" | "fdiv" | "fmla" | "fmls" | "fneg"
            )
            && write != 0
            && read != 0
        {
            compute = true;
        } else {
            return None;
        }
        live |= write;
    }
    (compute && ranges == [(1u128 << size) - 1; 3]).then_some(())
}

fn matching_operator(m: &Model<'_>, target: u64, code: &[u8]) -> Option<usize> {
    let mut hits = m
        .binary_operators
        .get_or_init(|| {
            m.md.methods
                .iter()
                .enumerate()
                .filter_map(|(i, f)| {
                    (f.parameters.len() == 2
                        && f.flags & 0xc57 == 0x816
                        && f.generic_container == -1
                        && operator(&f.name).is_some()
                        && m.addresses[i].is_some())
                    .then_some(i)
                })
                .collect()
        })
        .iter()
        .filter(|&&mid| m.addresses[mid].and_then(|pc| frame(m, pc, code.len())) == Some(code));
    let &mid = hits.next()?;
    let addr = m.addresses[mid]?;
    if hits.next().is_some()
        || m.unique(addr) != Some(mid)
        || addr.abs_diff(target) < code.len() as u64
    {
        return None;
    }
    Some(mid)
}

fn resolve(m: &Model<'_>, target: u64) -> Option<(i32, &'static str, u8)> {
    let code = frame(m, target, 48)?;
    let mid = matching_operator(m, target, code)?;
    let f = &m.md.methods[mid];
    let d = m.md.types.get(f.declaring_type as usize)?;
    if d.generic_container != -1
        || d.bitfield & 3 != 1
        || d.flags & 0x18 != 8
        || f.impl_flags & 0x20 != 0
    {
        return None;
    }
    let ty = m.info(f.return_type as u32)?;
    if ty.kind != 0x11
        || ty.by_ref
        || ty.definition != Some(f.declaring_type)
        || !f.parameters.iter().all(|p| {
            m.info(p.type_index as u32)
                .is_some_and(|t| t.kind == ty.kind && !t.by_ref && t.definition == ty.definition)
        })
    {
        return None;
    }
    let size = crate::layout::indirect_size(m, ty)?;
    // Require a plain sequential floating-point record. A hidden reference
    // would need additional GC semantics even for a byte-identical copy.
    let mut end = 16;
    for field in crate::layout::fields(m, d.byval_type)?
        .iter()
        .filter(|f| !f.is_static)
    {
        let member = m.info(field.ty as u32)?;
        if member.by_ref || !matches!(member.kind, 12 | 13) || field.offset != end {
            return None;
        }
        end += field.width;
    }
    if end != i64::from(size) + 16 {
        return None;
    }
    expression(code, size)?;
    Some((d.byval_type, operator(&f.name)?, size))
}

// Require an actual local null MethodInfo and three SP-relative pointers.
// The ordinary unresolved ABI omits X8, so recover its original SSA id.
fn setup(prior: &[Step], s: &Step) -> Option<([i64; 3], Id)> {
    let mut ptrs = [None; 3];
    let mut result = None;
    let mut hidden = false;
    for p in prior.iter().rev().take(24) {
        if p.ins.flow != Flow::Next || p.ins.op == Op::Opaque || p.written(SP).is_some() {
            return None;
        }
        if !hidden && let Some(id) = p.written(2) {
            if s.read(2) != Some(id)
                || !matches!(
                    p.ins.word,
                    0xaa1f03e2 | 0x2a1f03e2 | 0xd2800002 | 0x52800002
                )
            {
                return None;
            }
            hidden = true;
        }
        for (i, r) in [0, 1, 8].into_iter().enumerate() {
            if ptrs[i].is_none()
                && let Some(id) = p.written(r)
            {
                let w = p.ins.word;
                if w & 0xffc0_03ff != 0x9100_03e0 | u32::from(r)
                    || (r != 8 && s.read(r) != Some(id))
                {
                    return None;
                }
                ptrs[i] = Some(i64::from((w >> 10) & 4095));
                if r == 8 {
                    result = Some(id)
                }
            }
        }
        if hidden && let [Some(a), Some(b), Some(out)] = ptrs {
            return Some(([a, b, out], result?));
        }
    }
    None
}

fn fits(slots: [i64; 3], capacity: i64, size: u8) -> bool {
    let Some(limit) = capacity.checked_add(slots[0]) else {
        return false;
    };
    let n = i64::from(size);
    slots.iter().enumerate().all(|(i, &p)| {
        p >= 0
            && p % 8 == 0
            && p.checked_add(n).is_some_and(|end| end <= limit)
            && slots[..i].iter().all(|&q| p.abs_diff(q) >= n as u64)
    })
}

impl Analysis {
    pub(crate) fn bind_aggregate_operators(&mut self, g: &mut Graph, m: &Model<'_>, facts: &Facts) {
        let frames = std::cell::OnceCell::new();
        let mut proofs = HashMap::new();
        let mut add = Vec::new();
        for b in &g.blocks {
            let steps = &g.steps[b.ops.clone()];
            for (i, s) in steps.iter().enumerate().skip(4) {
                let Flow::Call(t) = s.ins.flow else { continue };
                if s.ins.word >> 26 != 0x25
                    || self.calls.contains_key(&s.ins.pc)
                    || self.specialized.contains_key(&s.ins.pc)
                    || s.read(2).is_none()
                    || s.read(8).is_some()
                    || facts.init.contains(&t)
                    || !m.unregistered(t)
                    || s.outputs
                        .iter()
                        .any(|&(r, id)| r != MEM && g.uses[id as usize] != 0)
                {
                    continue;
                }
                let Some((ptrs, result)) = setup(&steps[..i], s) else {
                    continue;
                };
                let Some((ty, op, size)) = *proofs.entry(t).or_insert_with(|| resolve(m, t)) else {
                    continue;
                };
                if frames
                    .get_or_init(|| stack::argument_capacity(g, 0))
                    .get(&s.ins.pc)
                    .is_some_and(|&cap| fits(ptrs, cap, size))
                {
                    self.aggregate_operators.insert(s.ins.pc, (ty, op));
                    add.push((b.ops.start + i, result));
                }
            }
        }
        for (i, id) in add {
            let args = &mut g.steps[i].inputs;
            let pos = args.iter().position(|&(r, _)| r > 8).unwrap_or(args.len());
            args.insert(pos, (8, id));
            g.uses[id as usize] += 1;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn vector_leaf_requires_both_records_and_exact_result_writes() {
        // C = A + B for an eight-float value, in two independent vectors.
        let check = |change: Option<(usize, u32)>, width: u8| {
            let mut ops = [
                0xad400400u32,
                0xad400c22,
                0x4e22d400,
                0x4e23d421,
                0xad000500,
                0xd65f03c0,
            ];
            if let Some((i, w)) = change {
                ops[i] = w
            }
            let code = ops
                .into_iter()
                .flat_map(u32::to_le_bytes)
                .collect::<Vec<_>>();
            expression(&code, width).is_some()
        };
        assert!(check(None, 32));
        assert!(!check(None, 24)); // overrun
        assert!(!check(None, 48)); // incomplete copy
        for change in [
            (1, 0xad400c02), // second read uses X0
            (1, 0xad400c42), // external X2
            (2, 0x4e25d400), // V5 input
            (3, 0x94000020), // side effect
            (3, 0xad000500), // duplicate store
            (4, 0xad000520), // X9 destination
            (4, 0xad010500), // shifted result
            (5, 0xd61f0060), // indirect exit
        ] {
            assert!(!check(Some(change), 32), "{change:x?}")
        }
    }

    #[test]
    fn result_pointer_keeps_original_ssa_definition_and_rejects_clobbers() {
        let check = |change: Option<(usize, u32)>| {
            let mut ops = [
                0x910083e0u32,
                0x910003e1,
                0x910103e8,
                0xaa1f03e2,
                0xd503201f,
                0x94000008,
                0xd65f03c0,
            ];
            if let Some((i, w)) = change {
                ops[i] = w
            }
            let code = ops
                .into_iter()
                .flat_map(u32::to_le_bytes)
                .collect::<Vec<_>>();
            let g = Graph::build(0x1000, &code, |_| 7, 0).unwrap();
            let (ptrs, id) = setup(&g.steps[..5], &g.steps[5])?;
            (g.steps[2].written(8) == Some(id)).then_some(ptrs)
        };
        assert_eq!(check(None), Some([32, 0, 64]));
        for change in [
            (0, 0x110083e0), // truncated W0
            (1, 0x910003a1), // X29 base
            (2, 0xaa0003e8), // unrelated X8
            (3, 0xaa0103e2), // hidden MethodInfo is not null
            (4, 0xaa0103e8), // X8 clobber
            (4, 0xd10083ff), // intervening SP adjustment
            (4, 0x94000008), // intervening call
        ] {
            assert_eq!(check(Some(change)), None, "{change:x?}")
        }
    }
    #[test]
    fn result_and_inputs_must_be_aligned_local_and_nonoverlapping() {
        assert!(fits([32, 0, 64], 64, 32));
        assert!(!fits([32, 0, 64], 63, 32));
        assert!(!fits([32, 0, 56], 64, 32));
        assert!(!fits([32, 16, 64], 64, 32));
        assert!(!fits([32, 0, 68], 96, 32));
        assert!(!fits([32, 0, 64], i64::MAX, 32));
    }
}
