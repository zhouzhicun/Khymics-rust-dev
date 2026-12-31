//! A proven managed by-reference argument borrows the *place*, not the
//! value it held before the call. No prior store is forwarded past a call.
use super::*;
use crate::{graph::Step, metadata::MethodDef, native::TypeInfo};

fn signature<'a>(
    s: &Step,
    m: &'a Model<'_>,
    a: &'a Analysis,
) -> Option<(&'a MethodDef<'a>, &'a MethodDef<'a>)> {
    let direct = if let Flow::Call(target) = s.ins.flow {
        if m.helpers.contains_key(&target) {
            return None;
        }
        m.unique(target)
    } else {
        None
    };
    let id = direct.or_else(|| a.calls.get(&s.ins.pc).copied())?;
    let original = m.md.methods.get(id)?;
    let sig = a.specialized.get(&s.ins.pc).map_or(original, |v| &v.0);
    crate::specialize::register_call(m, sig).then_some((original, sig))
}

/// A resolved indirect call can still be wholly register-based. Only
/// accept one-register arguments here; leave value aggregates, generic
/// variables and any spill window to the conservative path.
pub(super) fn register_only(s: &Step, m: &Model<'_>, a: &Analysis) -> bool {
    signature(s, m, a).is_some_and(|(_, sig)| {
        let scalar = |idx: i32, result: bool| {
            m.info(idx as u32).is_some_and(|t| {
                if t.by_ref {
                    return !result;
                }
                if matches!(t.kind, 1..=14 | 0x18 | 0x19 | 0x1c) {
                    return true;
                }
                crate::infer::reference(m, t) && crate::layout::closed_element(m, t)
            })
        };
        scalar(sig.return_type, true) && sig.parameters.iter().all(|p| scalar(p.type_index, false))
    })
}

fn element(s: &Step, r: Reg, m: &Model<'_>, a: &Analysis) -> Option<i32> {
    let (original, sig) = signature(s, m, a)?;
    // A returned pointer might access the slot outside a proven borrow.
    // Restrict this pass to void and boolean-returning managed calls.
    let ret = m.info(sig.return_type as u32)?;
    if ret.by_ref || !matches!(ret.kind, 1 | 2) || r >= 8 || s.read(r).is_none() {
        return None;
    }
    let ((_, _, ty), p) = m
        .params(sig)
        .into_iter()
        .filter(|(_, name, _)| name != "this")
        .zip(&original.parameters)
        .find(|((reg, _, _), _)| *reg == r)?;
    // For a substituted reference T, only the original VAR/MVAR still
    // carries the by-reference flag. Use the same rule as Writer::arguments.
    let formal = m.info(p.type_index as u32)?;
    let t = m.info(ty as u32)?;
    (formal.by_ref
        && (t.by_ref || matches!(formal.kind, 0x13 | 0x1e))
        && crate::infer::reference(m, TypeInfo { by_ref: false, ..t })
        && crate::layout::closed_element(m, t))
    .then_some(ty)
}

impl Scan {
    pub(super) fn borrowed(
        &self,
        g: &Graph,
        m: &Model<'_>,
        a: &Analysis,
    ) -> Option<HashMap<i64, i32>> {
        if self.arguments.is_empty()
            || !self.pointer_slots.is_empty()
            || self.outgoing_end.is_some()
        {
            return None;
        }
        // Every escaped address must describe a full, aligned reference
        // slot. Reject aliases within one call, including non-adjacent args.
        let mut types = HashMap::new();
        for (n, &(site, start)) in self.arguments.iter().enumerate() {
            let slot = self.slots.get(&start)?;
            if start % 8 != 0
                || slot.blocked
                || slot.view != b'x'
                || slot.end - start != 8
                || self.arguments[..n]
                    .iter()
                    .rev()
                    .take_while(|(arg, _)| arg.i == site.i)
                    .any(|&(_, other)| other == start)
            {
                return None;
            }
            let ty = element(&g.steps[site.i], site.n as Reg, m, a)?;
            if let Some(prev) = types.insert(start, ty)
                && prev != ty
            {
                return None;
            }
        }
        // No unmodelled outgoing stack window may inspect the frame.
        for &i in &self.unbounded {
            signature(&g.steps[i], m, a)?;
        }
        for (&start, &ty) in &types {
            let slot = self.slots.get(&start)?;
            let target = m.info(ty as u32)?;
            for &site in &slot.sites {
                let s = &g.steps[site.i];
                if site.load(g) || s.ins.operands[site.n] == "xzr" {
                    continue;
                }
                let src = a.ty(a.root(s.read(site.reg(g)?)?))?;
                if !crate::layout::reference_store(m, m.info(src as u32)?, target) {
                    return None;
                }
            }
        }
        Some(types)
    }
}
