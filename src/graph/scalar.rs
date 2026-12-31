use super::*;
use crate::model::Model;

// For these operations an explicit S or D source reads a floating-point
// scalar. An indexed V source in the same instruction remains a vector.
pub(crate) fn float_inputs(op: &str) -> bool {
    matches!(
        op,
        "fadd"
            | "fsub"
            | "fmul"
            | "fdiv"
            | "fneg"
            | "fabs"
            | "fabd"
            | "fnmul"
            | "fmadd"
            | "fmsub"
            | "fnmadd"
            | "fnmsub"
            | "fsqrt"
            | "fcsel"
            | "fmin"
            | "fmax"
            | "fminnm"
            | "fmaxnm"
            | "fcmp"
            | "fcmpe"
            | "fccmp"
            | "fccmpe"
    )
}

/// A MOVI describes bits, not an FP type. Only propagate a scalar demand
/// when every reader agrees about its width. A mixed-width read, an
/// unaccounted vector consumer or an unresolved phi cycle keeps the vector.
pub(crate) fn scalar_views(
    g: &Graph,
    m: &Model<'_>,
    method: usize,
) -> std::collections::HashMap<Id, u8> {
    scalar_views_with(g, m, method, Vec::new())
}

/// Additional observations come from closed direct call signatures. They
/// must participate in the same width and use-count checks as all readers.
pub(crate) fn scalar_views_with(
    g: &Graph,
    m: &Model<'_>,
    method: usize,
    mut pending: Vec<(Id, u8)>,
) -> std::collections::HashMap<Id, u8> {
    use std::collections::HashMap;
    let shape = |ty: i32| {
        let t = m.info(ty as u32)?;
        if t.by_ref {
            return None;
        }
        match t.kind {
            12 => Some((32, 1)),
            13 => Some((64, 1)),
            _ => m.hfa(ty),
        }
    };
    let ret = shape(m.md.methods[method].return_type);
    let mut copies = HashMap::new();
    for step in &g.steps {
        let observe = |start: Reg, (bits, n): (u8, u8), todo: &mut Vec<(Id, u8)>| {
            for r in start..start + n {
                if let Some(id) = step.read(r) {
                    todo.push((id, bits));
                }
            }
        };
        if step.ins.flow == Flow::Return {
            if let Some(fp) = ret {
                observe(V0, fp, &mut pending);
            }
        } else if let Flow::Call(addr) | Flow::Jump(addr) = step.ins.flow {
            if step.inputs.iter().any(|&(r, _)| (V0..V0 + 8).contains(&r))
                && !g.index.contains_key(&addr)
                && !m.helpers.contains_key(&addr)
                && let Some(id) = m.unique(addr)
                && m.outgoing_stack(addr) == Some(0)
            {
                let sig = &m.md.methods[id];
                m.layout(sig, |i, r| {
                    if (V0..V0 + 8).contains(&r)
                        && let Some(fp) = shape(sig.parameters[i].type_index)
                    {
                        observe(r, fp, &mut pending);
                    }
                });
            }
        } else if step.ins.word & 0xffe0_fc00 == 0x4ea0_1c00
            && (step.ins.word >> 5) & 31 == (step.ins.word >> 16) & 31
        {
            // ORR Vd.16B,Vn.16B,Vn.16B is a bit-preserving MOV. Propagate
            // the demand, without inventing a scalar width for the copy.
            let dst = V0 + (step.ins.word & 31) as u8;
            let src = V0 + ((step.ins.word >> 5) & 31) as u8;
            if let (Some(out), Some(input)) = (step.written(dst), step.read(src)) {
                copies.insert(out, (input, 0));
            }
        } else if step.ins.mnemonic == "fmov" {
            // A same-width scalar FMOV propagates an observed scalar use.
            // A copy with any wider, narrower or vector reader does not.
            let [dst, src] = step.ins.operands.as_slice() else {
                continue;
            };
            let bits = match (dst.as_bytes().first(), src.as_bytes().first()) {
                (Some(b's'), Some(b's')) => 32,
                (Some(b'd'), Some(b'd')) => 64,
                _ => continue,
            };
            if let Some(out) = reg(dst).and_then(|r| step.written(r))
                && let Some(input) = reg(src).and_then(|r| step.read(r))
            {
                copies.insert(out, (input, bits));
            }
        } else if matches!(
            step.ins.mnemonic.as_str(),
            "fcvt"
                | "frintn"
                | "frinta"
                | "frintm"
                | "frintp"
                | "frintz"
                | "fcvtns"
                | "fcvtnu"
                | "fcvtas"
                | "fcvtau"
                | "fcvtms"
                | "fcvtmu"
                | "fcvtps"
                | "fcvtpu"
                | "fcvtzs"
                | "fcvtzu"
        ) {
            let Some(src) = step.ins.operands.get(1) else {
                continue;
            };
            let Some(dst) = step.ins.operands.first() else {
                continue;
            };
            let fp = step.ins.mnemonic == "fcvt" || step.ins.mnemonic.starts_with("frint");
            if (fp && !dst.starts_with(['s', 'd'])) || (!fp && !dst.starts_with(['w', 'x'])) {
                continue;
            }
            let bits = match src.as_bytes().first() {
                Some(b's') => 32,
                Some(b'd') => 64,
                _ => continue,
            };
            if let Some(input) = reg(src).and_then(|r| step.read(r)) {
                pending.push((input, bits));
            }
        } else if float_inputs(&step.ins.mnemonic) {
            let Some(dst) = step.ins.operands.first() else {
                continue;
            };
            let bits = match dst.as_bytes().first() {
                Some(b's') => 32,
                Some(b'd') => 64,
                _ => continue,
            };
            for &(src, v) in &step.inputs {
                // A scalar FMUL may still address an arbitrary lane of
                // another vector. Check each actual source occurrence.
                if (V0..V0 + 32).contains(&src)
                    && step.ins.operands.iter().all(|op| {
                        reg(op) != Some(src) || op.starts_with(if bits == 32 { 's' } else { 'd' })
                    })
                {
                    pending.push((v, bits));
                }
            }
        }
    }
    let mut widths = HashMap::new();
    if pending.is_empty() {
        return widths;
    }
    let joins: HashMap<_, _> = g
        .blocks
        .iter()
        .flat_map(|b| &b.phis)
        .filter(|p| (V0..V0 + 32).contains(&p.reg))
        .map(|p| (p.id, p))
        .collect();
    // Count recognized uses before propagating a width. An unaccounted
    // use conflicts with both widths. On a phi backedge, propagate each
    // bit at most once instead of waiting for a vote from the cycle.
    const CONFLICT: u8 = 32 | 64;
    let mut seen = HashMap::<Id, u32>::new();
    for &(id, _) in &pending {
        *seen.entry(id).or_default() += 1;
    }
    for (&out, &(input, _)) in &copies {
        seen.entry(out).or_default();
        *seen.entry(input).or_default() += 1;
    }
    for (&out, phi) in &joins {
        seen.entry(out).or_default();
        for &(_, arg) in &phi.args {
            *seen.entry(arg).or_default() += 1;
        }
    }
    for (id, count) in seen {
        if count == 0 || count != g.uses[id as usize] {
            pending.push((id, CONFLICT));
        }
    }
    while let Some((id, width)) = pending.pop() {
        let mask = widths.entry(id).or_insert(0u8);
        if *mask & width == width {
            continue;
        }
        *mask |= width;
        if let Some(&(input, bits)) = copies.get(&id) {
            pending.push((
                input,
                if bits == 0 || bits == width {
                    width
                } else {
                    CONFLICT
                },
            ));
        }
        if let Some(phi) = joins.get(&id) {
            pending.extend(phi.args.iter().map(|&(_, src)| (src, width)));
        }
    }
    widths.retain(|_, mask| matches!(*mask, 32 | 64));
    widths
}
