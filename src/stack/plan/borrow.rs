//! A proven managed by-reference argument borrows the *place*, not the
//! value it held before the call. No prior store is forwarded past a call.
use super::*;
mod records;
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

// A non-borrowing call can share a generic implementation, so its open
// signature alone cannot bound the outgoing argument window. Check the
// actual receiver, MethodInfo and one-register ABI together.
fn fixed_member(
    g: &Graph,
    i: usize,
    m: &Model<'_>,
    facts: &crate::usage::Facts,
) -> Option<(usize, u32, u8)> {
    let call = g.steps.get(i)?;
    let Flow::Call(target) = call.ins.flow else {
        return None;
    };
    if m.helpers.contains_key(&target) {
        return None;
    }
    let mid = m.unique(target)?;
    let method = m.md.methods.get(mid)?;
    if method.flags & 16 != 0 || method.generic_container != -1 || method.parameters.len() > 6 {
        return None;
    }
    let hidden = 1 + method.parameters.len() as u8;
    let block = g.blocks.get(g.blocks.partition_point(|b| b.ops.end <= i))?;
    for prior in g.steps[block.ops.start..i].iter().rev().take(24) {
        if prior.ins.flow != Flow::Next || prior.ins.op == crate::arm64::Op::Opaque {
            return None;
        }
        if let Some(id) = prior.written(hidden) {
            let spec = *facts.specs.get(&id)?;
            return (facts.fixed_specs.contains(&id)
                && m.native.method_spec(spec)? as usize == mid)
                .then_some((mid, spec, hidden));
        }
    }
    None
}

fn closed_companion(
    g: &Graph,
    i: usize,
    m: &Model<'_>,
    a: &Analysis,
    facts: &crate::usage::Facts,
) -> Option<()> {
    let (mid, spec, hidden) = fixed_member(g, i, m, facts)?;
    let method = m.md.methods.get(mid)?;
    let call = &g.steps[i];
    let closed = a.class_result(m, call, spec, mid, false)?;
    let result = m.info(closed.return_type as u32)?;
    let mask = (1u128 << hidden) - 1;
    if result.by_ref
        || !(result.kind == 1 || word_parameter(m, closed.return_type))
        || m.param_mask(method) != mask
        || m.param_mask(&closed) != mask
        || (0..hidden).any(|r| call.read(r).is_none())
    {
        return None;
    }
    for (p, value) in method.parameters.iter().zip(&closed.parameters) {
        if m.info(p.type_index as u32)?.by_ref || !word_parameter(m, value.type_index) {
            return None;
        }
    }
    Some(())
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
        let mut inferred = false;
        for &i in &self.unbounded {
            if !validated.contains(&i) && signature(&g.steps[i], m, a).is_none() {
                closed_companion(g, i, m, a, facts?)?;
                inferred = true;
            }
        }
        // When extending a frame proof, hold the companion call and the
        // borrowed call to the same MethodInfo provenance requirement.
        if inferred {
            for &i in &validated {
                fixed_member(g, i, m, facts?)?;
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

#[cfg(test)]
mod companions {
    use super::*;
    use crate::{
        input::Inputs,
        metadata::{GenericContainer, GenericParameter},
        model::AddressMethods,
        usage::Facts,
    };
    fn accepts(actual: u64, fixed: bool, between: u32, formal: u64, mask: u128, spec: u32) -> bool {
        let mut elf = crate::native::tests::example();
        elf[0x480..0x48b].copy_from_slice(b"Example.dll");
        for (off, bits) in [
            (0x640, 0),
            (0x648, 0xffff_ffff),
            (0x670, actual),
            (0x680, 0),
            (0x688, 0x120000),
            (0x690, 0x700),
            (0x698, 0x150000),
            (0x6a0, 0),
            (0x6a8, formal),
            (0x6b0, 0),
            (0x6b8, 0x1c0000),
            (0x700, 0x680),
            (0x708, 0x720),
            (0x720, 1),
            (0x728, 0x730),
            (0x730, 0x6b0),
        ] {
            elf[off..off + 8].copy_from_slice(&bits.to_le_bytes());
        }
        let input = Inputs {
            elf,
            metadata: crate::metadata::tests::fixture(31, 4),
        };
        let mut m = Model::load(&input).unwrap();
        let d = &mut m.md.types[0];
        d.byval_type = 0;
        d.generic_container = 0;
        d.bitfield = 0;
        let f = &mut m.md.methods[0];
        f.generic_container = -1;
        f.parameters[0].type_index = 2;
        f.flags = 0;
        f.return_type = 3;
        let mut caller = f.clone();
        caller.flags = 16;
        caller.parameters[0].type_index = 1;
        m.md.methods.push(caller);
        m.md.generic_containers = vec![GenericContainer {
            owner: 0,
            is_method: false,
            parameter_start: 0,
            parameter_count: 1,
        }];
        m.md.generic_parameters = vec![GenericParameter {
            owner: 0,
            name: "T".into(),
            number: 0,
            constraint_start: 0,
            constraint_count: 0,
            flags: 0,
        }];
        m.address_map.insert(0x4100, AddressMethods::Single(0));
        let bytes = [0xf9400062u32, between, 0x9400003e, 0xd65f03c0]
            .into_iter()
            .flat_map(u32::to_le_bytes)
            .collect::<Vec<_>>();
        let g = Graph::build(0x4000, &bytes, |_| mask, 1).unwrap();
        let mut facts = Facts::default();
        let info = g.steps[0].written(2).unwrap();
        facts.specs.insert(info, spec);
        if fixed {
            facts.fixed_specs.insert(info);
        }
        let analysis = Analysis::new(&g, &m, m.md.methods.len() - 1, &facts);
        closed_companion(&g, 2, &m, &analysis, &facts).is_some()
    }
    #[test]
    fn generic_sibling_requires_an_exact_closed_register_only_call() {
        let nop = 0xd503201f;
        let var = 0x130000;
        assert!(accepts(0x6b0, true, nop, var, 3, 0));
        assert!(!accepts(0x680, true, nop, var, 3, 0)); // Different receiver instantiation
        assert!(!accepts(0x6b0, false, nop, var, 3, 0)); // Mutable MethodInfo
        assert!(!accepts(0x6b0, true, 0xaa1f03e2, var, 3, 0)); // Overwritten X2
        assert!(!accepts(0x6b0, true, nop, 0x2013_0002, 3, 0)); // Another byref
        assert!(!accepts(0x6b0, true, nop, var, 1, 0)); // Missing register
        assert!(!accepts(0x6b0, true, nop, var, 3, 1)); // Invalid MethodSpec
    }
}
