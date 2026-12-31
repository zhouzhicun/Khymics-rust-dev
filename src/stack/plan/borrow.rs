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

// After substitution each argument other than the borrow must occupy
// a single general register. An enum needs a verified integral backing
// field and matching storage, even if its register mask looks scalar.
fn word_parameter(m: &Model<'_>, ty: i32) -> bool {
    m.info(ty as u32).is_some_and(|t| {
        !t.by_ref
            && (matches!(t.kind, 2..=11 | 0x18 | 0x19)
                || crate::infer::reference(m, t)
                || crate::infer::enum_storage(m, ty).is_some())
    })
}

// For an instance call on a closed class the original VAR is an
// address, even though the substituted reference has no byref flag.
// Prove the receiver and hidden MethodInfo independently. Restrict
// the ABI to one X register per input, one out/ref and no stack window.
pub(super) fn closed_borrow(
    g: &Graph,
    site: Site,
    m: &Model<'_>,
    a: &Analysis,
    facts: &crate::usage::Facts,
) -> Option<i32> {
    let step = &g.steps[site.i];
    let Flow::Call(pc) = step.ins.flow else {
        return None;
    };
    if m.helpers.contains_key(&pc) || a.specialized.contains_key(&step.ins.pc) {
        return None;
    }
    let mid = m.unique(pc)?;
    let original = m.md.methods.get(mid)?;
    let hidden = u8::try_from(1 + original.parameters.len()).ok()?;
    if original.flags & 16 != 0
        || original.generic_container != -1
        || hidden > 7
        || site.n == 0
        || site.n >= usize::from(hidden)
        || step.read(site.n as Reg).is_none()
    {
        return None;
    }
    let formal = m.info(original.parameters[site.n - 1].type_index as u32)?;
    let ret = m.info(original.return_type as u32)?;
    if !formal.by_ref || formal.kind != 0x13 || ret.by_ref || !matches!(ret.kind, 1 | 2) {
        return None;
    }
    let spec = a.local_method_spec(
        &g.steps[g.blocks[site.block].ops.start..site.i],
        hidden,
        facts,
    )?;
    if m.native.method_spec(spec)? as usize != mid {
        return None;
    }
    let closed = a.class_result(m, step, spec, mid, false)?;
    let mask = (1u128 << hidden) - 1;
    if m.param_mask(original) != mask || m.param_mask(&closed) != mask {
        return None;
    }
    for (n, p) in original.parameters.iter().enumerate() {
        if n + 1 != site.n
            && (m.info(p.type_index as u32)?.by_ref
                || !word_parameter(m, closed.parameters[n].type_index))
        {
            return None;
        }
    }
    let ty = closed.parameters[site.n - 1].type_index;
    let t = m.info(ty as u32)?;
    (crate::infer::reference(m, t) && crate::layout::closed_element(m, t)).then_some(ty)
}

impl Scan {
    pub(super) fn borrowed(
        &self,
        g: &Graph,
        m: &Model<'_>,
        a: &Analysis,
        facts: Option<&crate::usage::Facts>,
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
        let mut validated = HashSet::new();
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
            let ty = element(&g.steps[site.i], site.n as Reg, m, a).or_else(|| {
                let ty = closed_borrow(g, site, m, a, facts?)?;
                validated.insert(site.i);
                Some(ty)
            })?;
            if let Some(prev) = types.insert(start, ty)
                && prev != ty
            {
                return None;
            }
        }
        // No unmodelled outgoing stack window may inspect the frame.
        for &i in &self.unbounded {
            if !validated.contains(&i) {
                signature(&g.steps[i], m, a)?;
            }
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

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn argument_alongside_borrow_needs_scalar_storage() {
        let eligible = |bits: u32, flags: u64| {
            let mut elf = crate::native::tests::example();
            elf[0x480..0x48b].copy_from_slice(b"Example.dll");
            for (at, word) in [(0x688, 0x8011_0000u64), (0x698, flags), (0x6e0, 20)] {
                elf[at..at + 8].copy_from_slice(&word.to_le_bytes());
            }
            let data = crate::input::Inputs {
                elf,
                metadata: crate::metadata::tests::fixture(31, 4),
            };
            let mut m = Model::load(&data).unwrap();
            let d = &mut m.md.types[0];
            d.bitfield = bits;
            d.byval_type = 0;
            d.generic_container = -1;
            d.field_count = 1;
            m.md.fields[0].name = "value__".into();
            m.md.fields[0].type_index = 1;
            word_parameter(&m, 0)
        };
        assert!(eligible(3, 0x0008_0006));
        assert!(!eligible(1, 0x0008_0006)); // ordinary record
        assert!(!eligible(3, 0x000c_0006)); // non-integral member
        assert!(!eligible(3, 0x2008_0006)); // borrowed member
        assert!(!eligible(3, 0x0008_0016)); // static member
    }
}
