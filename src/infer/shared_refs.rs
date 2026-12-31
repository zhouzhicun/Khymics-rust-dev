//! Shared generic methods can have unregistered copies at BL.
//! Require the exact registered body plus a fixed, local MethodSpec operand.
//! For shared byref calls, the receiver and the final byref both refer to the current unboxed value.
use super::*;
mod field_getter;
mod property;
mod results;
pub(crate) use property::Predicate;
pub(crate) use results::ResultCall;

pub(crate) struct Borrows {
    pub field: usize,
    pub types: [i32; 2],
    pub metadata: Id,
}

fn page(pc: u64, w: u32) -> Option<u64> {
    let imm = ((w >> 5 & 0x7ffff) << 2) | (w >> 29 & 3);
    (pc & !4095).checked_add_signed(((i64::from(imm) << 43) >> 43) << 12)
}

// Relative branches must stay within each copy at identical offsets.
// An external tail can match only another B to the same absolute address,
// outside both copies. ADR and literal loads remain unsupported.
fn same_code(a: u64, b: u64, left: &[u8], right: &[u8], tails: bool) -> bool {
    let n = left.len();
    if n != right.len() || !n.is_multiple_of(4) || a.abs_diff(b) < n as u64 {
        return false;
    }
    let mut call = false;
    for (i, (x, y)) in left
        .as_chunks::<4>()
        .0
        .iter()
        .zip(right.as_chunks::<4>().0)
        .enumerate()
    {
        let (x, y) = (u32::from_le_bytes(*x), u32::from_le_bytes(*y));
        let pos = (i * 4) as u64;
        let local = |disp: i64| {
            pos.checked_add_signed(disp)
                .is_some_and(|off| off < n as u64)
        };
        let opcode = x >> 26;
        if opcode == 0x25 || tails && opcode == 5 && !local(i64::from((x << 6) as i32 >> 4)) {
            let target = |start: u64, w: u32| {
                (start + pos).checked_add_signed(i64::from((w << 6) as i32 >> 4))
            };
            let Some(t) = target(a, x) else { return false };
            if y >> 26 != opcode
                || target(b, y) != Some(t)
                || [a, b].iter().any(|p| t.wrapping_sub(*p) < n as u64)
            {
                return false;
            }
            call |= opcode == 0x25;
        } else if x & 0x9f00_0000 == 0x9000_0000 {
            let Some(t) = page(a + pos, x) else {
                return false;
            };
            if y & 0x9f00_001f != x & 0x9f00_001f
                || page(b + pos, y) != Some(t)
                || [a, b]
                    .iter()
                    .any(|p| t >= p & !4095 && t <= (*p + n as u64 - 1) & !4095)
            {
                return false;
            }
        } else if x != y
            || x & 0x9f00_0000 == 0x1000_0000
            || x & 0x3b00_0000 == 0x1800_0000
            || x >> 26 == 5 && !local(i64::from((x << 6) as i32 >> 4))
            || (x >> 24 == 0x54 || x & 0x7e00_0000 == 0x3400_0000)
                && !local(i64::from((x << 8) as i32 >> 11))
            || x & 0x7e00_0000 == 0x3600_0000 && !local(i64::from((x << 13) as i32 >> 16))
            || x & 0xffff_fc1f == 0xd61f_0000 && !(tails && field_getter::dispatch_tail(left, i))
        {
            return false;
        }
    }
    call
}

fn duplicate(m: &Model<'_>, id: usize, target: u64) -> Option<bool> {
    let registered = m.addresses.get(id).copied()??;
    registered_copy(m, id, registered, target)
}
fn registered_copy(m: &Model<'_>, id: usize, registered: u64, target: u64) -> Option<bool> {
    matching_copy(m, id, registered, target, false)
}
fn matching_copy(
    m: &Model<'_>,
    id: usize,
    registered: u64,
    target: u64,
    tails: bool,
) -> Option<bool> {
    if m.unique(registered) != Some(id)
        || m.address_map.contains_key(&target)
        || m.unique(target).is_some()
    {
        return None;
    }
    let a = m.native.function_frame(registered)?;
    let b = m.native.function_frame(target)?;
    // Identical instructions alone cannot prove equivalent landing pads.
    if tails && (a.has_lsda() || b.has_lsda()) {
        return None;
    }
    let size = usize::try_from(a.end.checked_sub(registered)?).ok()?;
    if a.start != registered || b.start != target || size > 2048 || b.end - target != size as u64 {
        return None;
    }
    Some(same_code(
        registered,
        target,
        m.native.bytes_at(registered, size)?,
        m.native.bytes_at(target, size)?,
        tails,
    ))
}

fn types(m: &Model<'_>, id: usize, spec: u32, caller: i32, receiver: i32) -> Option<[i32; 2]> {
    let f = m.md.methods.get(id)?;
    let c = m.md.generic_containers.get(f.generic_container as usize)?;
    let owner = m.typedef(f.declaring_type);
    let ret = m.info(f.return_type as u32)?;
    let &(class_arity, 2) = m.fully_shared_methods.get(id)? else {
        return None;
    };
    if m.native.method_spec(spec)? as usize != id
        || f.flags & 0x857 != 6
        || f.impl_flags & 0x20 != 0
        || owner.bitfield & 3 != 1
        || ret.kind != 1
        || ret.by_ref
        || !c.is_method
        || c.owner as usize != id
        || c.parameter_count != 2
        || f.parameters.len() != 2
    {
        return None;
    }
    let args = if owner.generic_container == -1 {
        if class_arity != 0 || owner.byval_type != receiver {
            return None;
        }
        m.native.method_arguments(spec, 2)?
    } else {
        let t = m.info(receiver as u32)?;
        let class =
            m.md.generic_containers
                .get(owner.generic_container as usize)?;
        if class.parameter_count != u32::from(class_arity)
            || class.is_method
            || class.owner != f.declaring_type
            || t.definition != Some(f.declaring_type)
            || t.kind != 0x15
            || !crate::layout::closed_element(m, t)
        {
            return None;
        }
        m.native
            .member_arguments(spec, t, class.parameter_count, 2)?
    };
    let mut types = [0; 2];
    for (i, p) in f.parameters.iter().enumerate() {
        let formal = m.info(p.type_index as u32)?;
        let num = c.parameter_start.checked_add(i as u32)?;
        let var = m.md.generic_parameters.get(num as usize)?;
        if formal.kind != 0x1e
            || !formal.by_ref
            || formal.attributes & 3 != 0
            || formal.data != u64::from(num)
            || var.owner as i32 != f.generic_container
            || usize::from(var.number) != i
        {
            return None;
        }
        let ty = *m
            .type_ids
            .get_or_init(|| m.native.type_indices())
            .get(&args[i])?;
        let info = m.info(ty as u32)?;
        if !matches!(info.kind, 0x11 | 0x15)
            || info.by_ref
            || m.typedef(info.definition?).bitfield & 3 != 1
            || !crate::layout::closed_element(m, info)
        {
            return None;
        }
        types[i] = ty;
    }
    (types[1] == caller).then_some(types)
}

// A fixed MethodInfo is a pointer, not a 32-bit metadata token. Follow
// only private full-width register moves, with no intervening call. Writes
// to a plain SP-relative local cannot alias a fixed image slot.
fn local_info(g: &Graph, prior: &[Step], call: &Step, meta: Id, mut hidden: u8) -> bool {
    use crate::graph::MEM;
    let Some(mut value) = call.read(hidden) else {
        return false;
    };
    let Some(mut memory) = call.read(MEM) else {
        return false;
    };
    for p in prior.iter().rev().take(16) {
        if p.ins.flow != Flow::Next || p.ins.op == Op::Opaque || p.written(SP).is_some() {
            return false;
        }
        if let Some(id) = p.written(hidden) {
            if id != value || g.uses[id as usize] != 1 {
                return false;
            }
            if id == meta {
                return p.ins.word & 0xffc0_001f == (0xf940_0000 | u32::from(hidden))
                    && p.read(MEM) == Some(memory);
            }
            if p.ins.word & 0xffe0_ffe0 != 0xaa00_03e0 {
                return false;
            }
            hidden = ((p.ins.word >> 16) & 31) as u8;
            let Some(prev) = p.read(hidden) else {
                return false;
            };
            value = prev;
        }
        if let Some(out) = p.written(MEM) {
            if out != memory
                || !matches!(p.ins.mnemonic.as_str(), "str" | "stp")
                || !p.ins.memory.as_ref().is_some_and(|mem| {
                    mem.base == "sp"
                        && mem.offset >= 0
                        && mem.index.is_none()
                        && !mem.writeback
                        && !mem.post_index
                })
            {
                return false;
            }
            let Some(prev) = p.read(MEM) else {
                return false;
            };
            memory = prev;
        }
    }
    false
}
impl Analysis {
    pub(super) fn bind_static_copies(&mut self, g: &Graph, m: &Model<'_>, facts: &Facts) {
        if facts.fixed_specs.is_empty() {
            return;
        }
        let mut checked = HashMap::new();
        for block in &g.blocks {
            let steps = &g.steps[block.ops.clone()];
            for (i, step) in steps.iter().enumerate().skip(1) {
                let Flow::Call(target) = step.ins.flow else {
                    continue;
                };
                let Some(meta) = step.read(0).map(|id| self.root(id)) else {
                    continue;
                };
                if !facts.fixed_specs.contains(&meta)
                    || g.uses[meta as usize] != 1
                    || step.ins.word >> 26 != 0x25
                    || self.calls.contains_key(&step.ins.pc)
                    || !local_info(g, &steps[..i], step, meta, 0)
                {
                    continue;
                }
                let Some(&spec) = facts.specs.get(&meta) else {
                    continue;
                };
                let Some(source) = m.static_source(spec, target) else {
                    continue;
                };
                let Some(&mid) = facts.methods.get(&meta) else {
                    continue;
                };
                if m.typedef(m.md.methods[mid].declaring_type)
                    .generic_container
                    != -1
                    || !*checked
                        .entry((source, target, mid))
                        .or_insert_with(|| registered_copy(m, mid, source, target) == Some(true))
                {
                    continue;
                }
                let Some((id, sig, suffix)) = crate::specialize::resolve_with(m, spec, true) else {
                    continue;
                };
                if id != mid
                    || m.param_mask(&sig) != 0
                    || m.result_mask(&sig) != 1
                    || !m
                        .info(sig.return_type as u32)
                        .is_some_and(|ty| !ty.by_ref && reference(m, ty))
                    || step.outputs.iter().any(|&(reg, id)| {
                        reg != 0 && reg != crate::graph::MEM && g.uses[id as usize] != 0
                    })
                {
                    continue;
                }
                self.calls.insert(step.ins.pc, mid);
                self.specialized.insert(step.ins.pc, (sig, suffix));
            }
        }
    }

    pub(super) fn bind_shared_refs(
        &mut self,
        g: &Graph,
        m: &Model<'_>,
        facts: &Facts,
        caller: usize,
    ) {
        let f = &m.md.methods[caller];
        let d = m.typedef(f.declaring_type);
        if facts.fixed_specs.is_empty()
            || !matches!(m.md.version, 29 | 31)
            || f.flags & 16 != 0
            || d.bitfield & 3 != 1
            || d.generic_container != -1
        {
            return;
        }
        let capacities = std::cell::OnceCell::new();
        let mut checked = HashMap::new();
        for block in &g.blocks {
            let steps = &g.steps[block.ops.clone()];
            for (i, step) in steps.iter().enumerate() {
                let Flow::Call(target) = step.ins.flow else {
                    continue;
                };
                let Some(meta) = step.read(3) else { continue };
                if !facts.fixed_specs.contains(&meta)
                    || g.uses[meta as usize] != 1
                    || self.calls.contains_key(&step.ins.pc)
                    || m.helpers.contains_key(&target)
                    || step.read(2).map(|x| self.root(x)) != Some(0)
                    || step.written(0).is_some_and(|v| g.uses[v as usize] != 0)
                {
                    continue;
                }
                let Some(&spec) = facts.specs.get(&meta) else {
                    continue;
                };
                let Some(&mid) = facts.methods.get(&meta) else {
                    continue;
                };
                let callee = &m.md.methods[mid];
                let owner = m.typedef(callee.declaring_type);
                let Some(arg) = step.read(0) else {
                    continue;
                };
                let generic = owner.generic_container != -1;
                let receiver = if !generic {
                    owner.byval_type
                } else {
                    // Recover the receiver from the concrete field. Recheck
                    // its width, uniqueness and writability with reference_access.
                    if !m.unregistered(target)
                        || step.ins.word >> 26 != 0x25
                        || facts.init.contains(&target)
                        || step
                            .outputs
                            .iter()
                            .any(|&(r, v)| r != crate::graph::MEM && g.uses[v as usize] != 0)
                        || !local_info(g, &steps[..i], step, meta, 3)
                    {
                        continue;
                    }
                    let origin = self.origin(arg);
                    if origin.root != 0 || origin.index.is_some() {
                        continue;
                    }
                    let Some(offset) = origin.offset.checked_add(16) else {
                        continue;
                    };
                    let Some(f) = fields(m, d.byval_type)
                        .and_then(|fs| fs.iter().find(|f| !f.is_static && f.offset == offset))
                    else {
                        continue;
                    };
                    f.ty
                };
                let Some(types) = types(m, mid, spec, d.byval_type, receiver) else {
                    continue;
                };
                let Some(Access::Member(0, member)) = m
                    .info(receiver as u32)
                    .and_then(|t| self.reference_access(m, arg, t))
                else {
                    continue;
                };
                let prior = &steps[i.saturating_sub(16)..i];
                let mut slot = false;
                let mut spec_load = false;
                for p in prior.iter().rev() {
                    if p.ins.flow != Flow::Next || p.ins.op == Op::Opaque || p.written(SP).is_some()
                    {
                        break;
                    }
                    if p.written(1).is_some()
                        && p.written(1) == step.read(1)
                        && p.ins.word & 0xffc0_03ff == 0x9100_03e1
                    {
                        slot = true;
                    }
                    if p.written(3) == Some(meta)
                        && p.ins.mnemonic == "ldr"
                        && p.ins.operands[0] == "x3"
                        && p.read(crate::graph::MEM) == step.read(crate::graph::MEM)
                    {
                        spec_load = true;
                    }
                }
                if generic {
                    // A preserved register may carry a pointer created in
                    // another block. Prove its entire range at the call.
                    let Some(bytes) = m.info(types[0] as u32).and_then(|t| width(m, t)) else {
                        continue;
                    };
                    slot = bytes > 0
                        && capacities
                            .get_or_init(|| stack::byref_capacity(g))
                            .get(&step.ins.pc)
                            .is_some_and(|&n| n >= bytes);
                }
                if slot
                    && spec_load
                    && *checked.entry((mid, target)).or_insert_with(|| {
                        if generic {
                            m.addresses[mid].and_then(|a| matching_copy(m, mid, a, target, true))
                                == Some(true)
                        } else {
                            duplicate(m, mid, target) == Some(true)
                        }
                    })
                {
                    self.calls.insert(step.ins.pc, mid);
                    self.shared_refs.insert(
                        step.ins.pc,
                        Borrows {
                            field: member.number,
                            types,
                            metadata: meta,
                        },
                    );
                }
            }
        }
    }
}

// A class-only shared body can be registered under a different concrete
// reference instantiation. Its generic arguments still need to be proved
// by the caller's actual receiver and the exact hidden MethodInfo.
fn reference_slot(m: &Model<'_>, mid: usize) -> Option<u8> {
    let f = m.md.methods.get(mid)?;
    let arity = *m.reference_owners.get(mid)?;
    // A static call, constructor or overridable virtual dispatch would
    // have a different invocation or dispatch contract in managed code.
    if !(1..=32).contains(&arity)
        || f.flags & 0x810 != 0
        || f.flags & 0x60 == 0x40
        || f.generic_container != -1
        || !(1..=6).contains(&f.parameters.len())
        || !m
            .info(f.return_type as u32)
            .is_some_and(|t| t.kind == 1 && !t.by_ref)
    {
        return None;
    }
    Some(1 + f.parameters.len() as u8)
}

impl Analysis {
    fn reference_signature(
        &self,
        m: &Model<'_>,
        call: &Step,
        spec: u32,
        mid: usize,
        hidden: u8,
    ) -> Option<crate::metadata::MethodDef<'static>> {
        if reference_slot(m, mid) != Some(hidden) || m.native.method_spec(spec)? as usize != mid {
            return None;
        }
        let receiver = m.info(self.ty(call.read(0)?)? as u32)?;
        let owner = m.typedef(m.md.methods[mid].declaring_type);
        if owner.flags & 0x20 != 0
            || !reference(m, receiver)
            || !crate::layout::closed_element(m, receiver)
        {
            return None;
        }
        let args = crate::layout::arguments(m, receiver, owner)?;
        if args.len() != usize::from(m.reference_owners[mid])
            || !args
                .iter()
                .all(|&ty| m.info(ty as u32).is_some_and(|t| reference(m, t)))
        {
            return None;
        }
        let sig = self.class_result(m, call, spec, mid, true)?;
        if m.param_mask(&sig) != (1u128 << hidden) - 1 || m.result_mask(&sig) != 0 {
            return None;
        }
        for (i, param) in sig.parameters.iter().enumerate() {
            let expected = m.info(param.type_index as u32)?;
            let actual = m.info(self.ty(call.read(1 + i as u8)?)? as u32)?;
            if !reference(m, expected)
                || !reference(m, actual)
                || expected.kind != actual.kind
                || expected.data != actual.data
                || expected.definition != actual.definition
            {
                return None;
            }
        }
        Some(sig)
    }

    pub(super) fn bind_reference_copies(&mut self, g: &Graph, m: &Model<'_>, facts: &Facts) {
        let slots = facts
            .fixed_specs
            .iter()
            .filter_map(|id| reference_slot(m, *facts.methods.get(id)?))
            .fold(0u8, |mask, reg| mask | 1 << reg);
        if slots == 0 {
            return;
        }
        let mut checked = HashMap::new();
        for b in &g.blocks {
            let steps = &g.steps[b.ops.clone()];
            for (i, s) in steps.iter().enumerate().skip(1) {
                let Flow::Call(target) = s.ins.flow else {
                    continue;
                };
                if s.ins.word >> 26 != 0x25
                    || self.calls.contains_key(&s.ins.pc)
                    || facts.init.contains(&target)
                    || !m.unregistered(target)
                    || s.outputs
                        .iter()
                        .any(|&(r, v)| r != crate::graph::MEM && g.uses[v as usize] != 0)
                {
                    continue;
                }
                let mut found = None;
                for &(r, supplied) in &s.inputs {
                    if r >= 8 || slots & (1 << r) == 0 {
                        continue;
                    }
                    let meta = self.root(supplied);
                    if !facts.fixed_specs.contains(&meta)
                        || g.uses[meta as usize] != 1
                        || !local_info(g, &steps[..i], s, meta, r)
                    {
                        continue;
                    }
                    let (Some(&spec), Some(&mid)) =
                        (facts.specs.get(&meta), facts.methods.get(&meta))
                    else {
                        continue;
                    };
                    let Some(sig) = self.reference_signature(m, s, spec, mid, r) else {
                        continue;
                    };
                    if !*checked.entry((target, mid)).or_insert_with(|| {
                        m.addresses
                            .get(mid)
                            .copied()
                            .flatten()
                            .is_some_and(|source| {
                                matching_copy(m, mid, source, target, true) == Some(true)
                            })
                    }) {
                        continue;
                    }
                    if found.is_some() {
                        found = None;
                        break;
                    }
                    found = Some((mid, sig));
                }
                if let Some((mid, sig)) = found {
                    self.calls.insert(s.ins.pc, mid);
                    self.specialized.insert(s.ins.pc, (sig, String::new()));
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        input::Inputs,
        metadata::{GenericContainer, GenericParameter},
    };
    #[test]
    fn static_info_requires_an_unmodified_local_pointer() {
        let accepts = |words: &[u32]| {
            let code: Vec<_> = words
                .iter()
                .copied()
                .chain([0x94000100, 0xd65f03c0])
                .flat_map(u32::to_le_bytes)
                .collect();
            let g = Graph::build(0x1000, &code, |_| 1, 0).unwrap();
            let call = &g.steps[words.len()];
            local_info(&g, &g.steps[..words.len()], call, call.read(0).unwrap(), 0)
        };
        let load = 0xf9400020; // LDR X0,[X1]
        assert!(accepts(&[load]));
        assert!(accepts(&[load, 0xaa0303e2])); // MOV X2,X3
        assert!(!accepts(&[]));
        assert!(!accepts(&[0xb9400020])); // LDR W0,[X1]
        assert!(!accepts(&[load, 0xf9000023])); // STR X3,[X1]
        assert!(!accepts(&[load, 0xaa0203e0])); // MOV X0,X2
        assert!(!accepts(&[load, 0x94000100])); // BL
    }

    #[test]
    fn copies_require_identical_targets_and_registers() {
        let bytes = |words: [u32; 4]| {
            words
                .into_iter()
                .flat_map(u32::to_le_bytes)
                .collect::<Vec<_>>()
        };
        let a = [0x94001000, 0x90000043, 0x54ffffe0, 0xd65f03c0];
        let b = [0x94000800, 0xd0000023, 0x54ffffe0, 0xd65f03c0];
        let same = |x, y| same_code(0x1000, 0x3000, &bytes(x), &bytes(y), false);
        assert!(same(a, b)); // BL 0x5000, ADRP X3,0x9000, B.EQ -4
        assert!(!same(a, a));
        for op in [0x94000801, 0x14000800] {
            let mut bad = b;
            bad[0] = op;
            assert!(!same(a, bad));
        }
        for op in [0xd0000024, 0xd0000043, 0x90000043] {
            let mut bad = b;
            bad[1] = op;
            assert!(!same(a, bad));
        }
        for op in [
            0x10000000, 0x58000000, 0x14000002, 0x54000040, 0x36000040, 0xd61f0000,
        ] {
            let (mut x, mut y) = (a, b);
            x[2] = op;
            y[2] = op;
            assert!(!same(x, y), "{op:x}");
        }
        let (mut x, mut y) = (a, b);
        x[0] = 0x94000000;
        y[0] = 0x97fff800;
        assert!(!same(x, y)); // both target the first copy
        assert!(!same_code(
            0x1000,
            0x3000,
            &bytes(a),
            &bytes(b)[..12],
            false
        ));
    }

    #[test]
    fn method_info_follows_only_private_x_moves_and_disjoint_local_writes() {
        let check = |between, copy| {
            let code: Vec<_> = [0xf9400068u32, between, copy, 0x94000020, 0xd65f03c0]
                .into_iter()
                .flat_map(u32::to_le_bytes)
                .collect();
            let g = Graph::build(0x1000, &code, |_| 7, 0).unwrap();
            local_info(
                &g,
                &g.steps[..3],
                &g.steps[3],
                g.steps[0].written(8).unwrap(),
                2,
            )
        };
        let copy = 0xaa0803e2; // MOV X2,X8
        assert!(check(0xd503201f, copy));
        assert!(check(0x2d0107e0, copy)); // STP S0,S1,[SP,#8]
        assert!(!check(0xd503201f, 0x2a0803e2)); // MOV W2,W8
        assert!(!check(0xd503201f, 0xaa0807e2)); // shifted ORR
        assert!(!check(0xf9000061, copy)); // STR X1,[X3]
        assert!(!check(0xaa0803e4, copy)); // second use
        assert!(!check(0xd10043ff, copy)); // changing SP
        assert!(!check(0x94000080, copy)); // another call
    }

    #[test]
    fn external_tail_needs_same_absolute_target_and_kind() {
        let test = |a: u32, b: u32, tails: bool| {
            let code = |bl: u32, branch: u32| {
                [bl, branch, 0xd65f03c0]
                    .into_iter()
                    .flat_map(u32::to_le_bytes)
                    .collect::<Vec<_>>()
            };
            same_code(
                0x1000,
                0x3000,
                &code(0x94001000, a),
                &code(0x94000800, b),
                tails,
            )
        };
        // BL 0x5000, B 0x6000. The raw branch words differ between copies.
        assert!(test(0x140013ff, 0x14000bff, true));
        assert!(!test(0x140013ff, 0x14000bff, false));
        assert!(!test(0x140013ff, 0x14000c00, true));
        assert!(!test(0x140013ff, 0x94000bff, true));
        assert!(!test(0x140007ff, 0x17ffffff, true)); // points into second copy
        assert!(!test(0x140013ff, 0x140013ff, true)); // identical word, different PC
        assert!(test(0x14000001, 0x14000001, true)); // local target in both
    }

    #[test]
    fn reference_copy_needs_closed_class_and_exact_argument_registers() {
        let mut elf = crate::native::tests::example();
        elf[0x480..0x48b].copy_from_slice(b"Example.dll");
        let mut put = |offset: usize, value: u64| {
            elf[offset..offset + 8].copy_from_slice(&value.to_le_bytes())
        };
        put(0x530, 5);
        put(0x538, 0x800);
        for (i, v) in [0x680, 0x690, 0x6a0, 0x6b0, 0x740].into_iter().enumerate() {
            put(0x800 + i * 8, v);
        }
        put(0x640, 0);
        put(0x648, 0xffffffff);
        put(0x670, 0x6b0);
        put(0x680, 0);
        put(0x688, 0x120000);
        put(0x690, 0x700);
        put(0x698, 0x150000);
        put(0x6a0, 0);
        put(0x6a8, 0x130000);
        put(0x6b0, 0);
        put(0x6b8, 0x1c0000);
        put(0x700, 0x680);
        put(0x708, 0x720);
        put(0x720, 1);
        put(0x728, 0x730);
        put(0x730, 0x6b0);
        put(0x748, 0x10000);
        let data = Inputs {
            elf,
            metadata: crate::metadata::tests::fixture(31, 4),
        };
        let mut m = Model::load(&data).unwrap();
        let d = &mut m.md.types[0];
        d.generic_container = 0;
        d.byval_type = 0;
        d.bitfield = 0;
        d.flags = 0;
        let f = &mut m.md.methods[0];
        f.generic_container = -1;
        f.parameters[0].type_index = 2;
        f.flags = 0x66;
        f.return_type = 4;
        m.md.generic_containers = vec![GenericContainer {
            owner: 0,
            is_method: false,
            parameter_start: 0,
            parameter_count: 1,
        }];
        m.md.generic_parameters = vec![GenericParameter {
            owner: 0,
            number: 0,
            name: "T".into(),
            constraint_start: 0,
            constraint_count: 0,
            flags: 0,
        }];
        m.reference_owners[0] = 1;
        let bytes: Vec<_> = [0x94000020u32, 0xd65f03c0]
            .into_iter()
            .flat_map(u32::to_le_bytes)
            .collect();
        let g = Graph::build(0x1000, &bytes, |_| 7, 0).unwrap();
        let valid = |m: &Model<'_>, receiver, arg, slot, spec| {
            let mut a = Analysis {
                tags: vec![Tag::Unknown; g.uses.len()],
                ..Default::default()
            };
            a.tags[0] = Tag::Value(receiver);
            a.tags[1] = Tag::Value(arg);
            a.reference_signature(m, &g.steps[0], spec, 0, slot)
                .is_some()
        };
        assert!(valid(&m, 1, 3, 2, 0));
        assert!(!valid(&m, 0, 3, 2, 0)); // open receiver
        assert!(!valid(&m, 1, 1, 2, 0)); // wrong reference
        assert!(!valid(&m, 1, 3, 3, 0)); // wrong hidden register
        assert!(!valid(&m, 1, 3, 2, 1)); // unknown spec
        m.md.methods[0].flags = 0x46;
        assert!(!valid(&m, 1, 3, 2, 0)); // overridable
        m.md.methods[0].flags = 6;
        m.reference_owners[0] = 0;
        assert!(!valid(&m, 1, 3, 2, 0)); // no registered reference body
    }

    #[test]
    fn byref_instantiation_checks_the_parameter_owner_and_order() {
        let mut elf = crate::native::tests::example();
        elf[0x480..0x48b].copy_from_slice(b"Example.dll");
        let mut put = |p: usize, v: u64| elf[p..p + 8].copy_from_slice(&v.to_le_bytes());
        put(0x640, 0xffff_ffff_0000_0000);
        put(0x660, 2);
        put(0x670, 0x680);
        put(0x678, 0x680);
        put(0x680, 0);
        put(0x688, 0x8011_0000);
        put(0x690, 0);
        put(0x698, 0x201e0000);
        put(0x6a0, 1);
        put(0x6a8, 0x201e0000);
        put(0x6b0, 0);
        put(0x6b8, 0x10000);
        let input = Inputs {
            elf,
            metadata: crate::metadata::tests::fixture(31, 4),
        };
        let mut m = Model::load(&input).unwrap();
        m.md.types[0].generic_container = -1;
        m.md.types[0].bitfield = 1;
        m.md.types[0].byval_type = 0;
        m.md.generic_containers = vec![GenericContainer {
            owner: 0,
            is_method: true,
            parameter_start: 0,
            parameter_count: 2,
        }];
        m.md.generic_parameters = (0..2)
            .map(|number| GenericParameter {
                owner: 0,
                name: format!("T{number}"),
                constraint_start: 0,
                constraint_count: 0,
                number,
                flags: 0,
            })
            .collect();
        let f = &mut m.md.methods[0];
        f.generic_container = 0;
        f.flags = 6;
        f.return_type = 3;
        f.impl_flags = 0;
        f.parameters = vec![f.parameters[0].clone(); 2];
        f.parameters[0].type_index = 1;
        f.parameters[1].type_index = 2;
        m.fully_shared_methods = vec![(0, 2)];
        assert_eq!(types(&m, 0, 0, 0, 0), Some([0, 0]));
        assert_eq!(types(&m, 0, 0, 2, 0), None);
        m.fully_shared_methods[0] = (0, 1);
        assert_eq!(types(&m, 0, 0, 0, 0), None);
        m.fully_shared_methods[0] = (0, 2);
        m.md.generic_parameters[1].owner = 1;
        assert_eq!(types(&m, 0, 0, 0, 0), None);
        m.md.generic_parameters[1].owner = 0;
        m.md.methods[0].parameters.swap(0, 1);
        assert_eq!(types(&m, 0, 0, 0, 0), None);
        m.md.methods[0].parameters[0].type_index = 0;
        assert_eq!(types(&m, 0, 0, 0, 0), None);
    }
}
