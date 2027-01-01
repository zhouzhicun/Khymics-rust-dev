//! IL2CPP may outline a copy of a static conversion at a private address.
//! Use the consumer to select the candidate type, then verify the entire
//! native body. Do not infer identity from a prefix, a symbol or a hash.
use super::*;
use crate::graph::{V0, bit};

fn same_body(a: u64, x: &[u8], b: u64, y: &[u8], known_call: impl Fn(u64) -> bool) -> bool {
    if a == b
        || x.len() != y.len()
        || !x.len().is_multiple_of(4)
        || !(32..=4096).contains(&x.len())
        || !x.ends_with(&0xd65f03c0u32.to_le_bytes())
    {
        return false;
    }
    let mut external = false;
    let mut prologue = true;
    let mut protected_end = 0;
    for (i, (l, r)) in x
        .as_chunks::<4>()
        .0
        .iter()
        .zip(y.as_chunks::<4>().0)
        .enumerate()
    {
        let u = u32::from_le_bytes(*l);
        let v = u32::from_le_bytes(*r);
        let off = (4 * i) as u64;
        // Reject all PC-derived data, including ADRP and literal loads.
        if u & 0x1f00_0000 == 0x1000_0000 || u & 0x3b00_0000 == 0x1800_0000 {
            return false;
        }
        if u >> 26 == 0x25 {
            let target = |base: u64, w: u32| {
                base.checked_add(off)?
                    .checked_add_signed(i64::from(((w << 6) as i32) >> 4))
            };
            let Some(addr) = target(a, u) else {
                return false;
            };
            if !known_call(addr)
                || v >> 26 != 0x25
                || Some(addr) != target(b, v)
                || addr.wrapping_sub(a) < x.len() as u64
                || addr.wrapping_sub(b) < y.len() as u64
            {
                return false;
            }
            external = true;
            prologue = false;
            continue;
        }
        if u != v {
            return false;
        }
        // All non-call transfers must be internal or a normal RET. BR, BLR,
        // exception returns and outbound tails cannot be rebased by relative PC.
        let Some(pc) = a.checked_add(off) else {
            return false;
        };
        let ins = crate::arm64::decode(u, pc);
        // BL writes a different LR at each site. Permit saving the caller's
        // LR on the stack in a straight-line prologue, never as payload.
        if ins.op == crate::arm64::Op::Opaque {
            return false;
        }
        if ins.register_masks().0 & bit(30) != 0 && u != 0xd65f03c0 {
            if !prologue || !(u & 0xffc0_03ff == 0xf900_03fe || u & 0xff40_7fff == 0xa900_7bfd) {
                return false;
            }
            protected_end = off + 4;
        }
        if u & 0x1c00_0000 == 0x1400_0000 {
            prologue = false;
            match ins.flow {
                Flow::Return if u == 0xd65f03c0 => {}
                Flow::Jump(t) | Flow::Conditional(t)
                    if (protected_end..x.len() as u64).contains(&t.wrapping_sub(a)) => {}
                _ => return false,
            }
        }
    }
    external
}

fn resolve(
    g: &Graph,
    m: &Model<'_>,
    index: usize,
    end: usize,
    target: u64,
) -> Option<(usize, u64)> {
    let s = &g.steps[index];
    let res = s.written(0)?;
    if g.uses[res as usize] != 1 {
        return None;
    }
    let last = end.min(index + 25);
    let rest = g.steps.get(index + 1..last)?;
    let next = rest.iter().position(|p| p.ins.flow != Flow::Next)?;
    let use_site = &rest[next];
    let Flow::Call(t) = use_site.ins.flow else {
        return None;
    };
    let mask = rest[..next]
        .iter()
        .find(|op| op.ins.word & !31 == 0x9240_7c00 && op.read(0) == Some(res))?;
    let r = (mask.ins.word & 31) as u8;
    let arg = mask.written(r)?;
    if r >= 8 || g.uses[arg as usize] != 1 || use_site.read(r) != Some(arg) {
        return None;
    }
    let user = &m.md.methods[m.unique(t)?];
    if user.generic_container >= 0 || m.typedef(user.declaring_type).generic_container >= 0 {
        return None;
    }
    let (_, _, ty) = m.abi_inputs(user).find(|&(reg, rx, _)| reg == r && !rx)?;
    let out = m.info(ty as u32)?;
    let owner = out.definition?;
    let d = m.typedef(owner);
    if out.by_ref
        || out.kind != 0x11
        || d.bitfield & 3 != 1
        || d.generic_container >= 0
        || d.flags & 7 != 1
        || d.method_count > 1024
        || m.boxed_size(owner)? != 20
        || m.closed_type(ty).is_none()
    {
        return None;
    }
    let size = |pc| {
        let frame = m.native.function_frame(pc)?;
        if frame.start != pc || frame.has_lsda() {
            return None;
        }
        frame.end.checked_sub(pc).map(|n| n as usize)
    };
    let n = size(target)?;
    if !(32..=4096).contains(&n) {
        return None;
    }
    let bytes = m.native.bytes_at(target, n)?;
    let mut found = None;
    for mid in d.method_start..d.method_start.checked_add(d.method_count)? {
        let mid = mid as usize;
        let f = m.md.methods.get(mid)?;
        // Emitting a static conversion is itself a managed type use.
        // A private native replica need not run a precise initializer.
        if f.name == ".cctor" && d.flags & 0x0010_0000 == 0 {
            return None;
        }
        let [p] = f.parameters.as_slice() else {
            continue;
        };
        if !matches!(f.name.as_ref(), "op_Implicit" | "op_Explicit")
            || f.flags & 0xc57 != 0x816
            || f.declaring_type != owner
            || f.generic_container != -1
        {
            continue;
        }
        let result = m.info(f.return_type as u32)?;
        if result.definition != Some(owner) || result.by_ref || result.kind != 0x11 {
            continue;
        }
        let Some((32 | 64, lanes @ 1..=4)) = m.hfa(p.type_index) else {
            continue;
        };
        if m.param_mask(f) != (bit(lanes) - 1) << V0
            || m.writable_hfa_members(p.type_index, true).is_none()
            || m.closed_type(p.type_index).is_none()
        {
            continue;
        }
        let Some(addr) = m.addresses[mid] else {
            continue;
        };
        if m.unique(addr) != Some(mid) || size(addr) != Some(n) {
            continue;
        }
        if same_body(target, bytes, addr, m.native.bytes_at(addr, n)?, |pc| {
            m.helpers.get(&pc).is_some_and(|h| h.math.is_some())
        }) {
            if found.is_some() {
                return None;
            }
            found = Some((mid, mask.ins.pc))
        }
    }
    found
}
impl Analysis {
    pub(crate) fn bind_replicas(&mut self, g: &Graph, m: &Model<'_>) {
        for b in &g.blocks {
            for i in b.ops.clone() {
                let s = &g.steps[i];
                if let Flow::Call(t) = s.ins.flow
                    && !self.calls.contains_key(&s.ins.pc)
                    && !self.specialized.contains_key(&s.ins.pc)
                    && m.unregistered(t)
                    && let Some((id, mask)) = resolve(g, m, i, b.ops.end, t)
                {
                    self.calls.insert(s.ins.pc, id);
                    self.conversions.insert(s.ins.pc, Some(id));
                    self.conversions.insert(mask, None);
                }
            }
        }
    }
}
#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn body_proof_rebases_external_calls_but_rejects_different_effects() {
        let bytes = |call, op| {
            [
                0xa9bf7bfdu32,
                op,
                0x34000040,
                call,
                0x2a0003e1,
                0x52800000,
                0xa8c17bfd,
                0xd65f03c0,
            ]
            .into_iter()
            .flat_map(u32::to_le_bytes)
            .collect::<Vec<_>>()
        };
        let same = |op, other, call| {
            same_body(
                0x2000,
                &bytes(0x97fffbfd, op),
                0x3000,
                &bytes(call, other),
                |_| true,
            )
        };
        assert!(same(0x52800000, 0x52800000, 0x97fff7fd));
        for op in [
            0x90000000, 0x58000001, 0x10000002, 0x14000019, 0xd61f0040, 0x2a1e03e0, 0x910003c0,
        ] {
            assert!(!same(op, op, 0x97fff7fd))
        }
        let after_call = |call| {
            let mut body = bytes(call, 0x52800000);
            body[16..20].copy_from_slice(&0x2a1e03e0u32.to_le_bytes());
            body
        };
        assert!(!same_body(
            0x2000,
            &after_call(0x97fffbfd),
            0x3000,
            &after_call(0x97fff7fd),
            |_| true
        ));
        assert!(!same(0x52800000, 0x52800020, 0x97fff7fd));
        assert!(!same(0x52800000, 0x52800000, 0x97fff7fc));
    }
}
