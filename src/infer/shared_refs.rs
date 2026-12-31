//! Shared generic methods can have unregistered copies at BL.
//! Require the exact registered body plus a fixed, local MethodSpec operand.
//! For shared byref calls, the receiver and the final byref both refer to the current unboxed value.
use super::*;

pub(crate) struct Borrows {
    pub field: usize,
    pub types: [i32; 2],
    pub metadata: Id,
}

fn page(pc: u64, w: u32) -> Option<u64> {
    let imm = ((w >> 5 & 0x7ffff) << 2) | (w >> 29 & 3);
    (pc & !4095).checked_add_signed(((i64::from(imm) << 43) >> 43) << 12)
}

// Normalize only calls and page addresses. Relative branches must stay
// within each copy at identical offsets. Other PC-relative forms (ADR,
// literal loads) cannot be compared byte-for-byte.
fn same_code(a: u64, b: u64, left: &[u8], right: &[u8]) -> bool {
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
        if x >> 26 == 0x25 {
            let target = |start: u64, w: u32| {
                (start + pos).checked_add_signed(i64::from((w << 6) as i32 >> 4))
            };
            let Some(t) = target(a, x) else { return false };
            if y >> 26 != 0x25
                || target(b, y) != Some(t)
                || [a, b].iter().any(|p| t.wrapping_sub(*p) < n as u64)
            {
                return false;
            }
            call = true;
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
            || x & 0xffff_fc1f == 0xd61f_0000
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
    if m.unique(registered) != Some(id)
        || m.address_map.contains_key(&target)
        || m.unique(target).is_some()
    {
        return None;
    }
    let a = m.native.function_range(registered)?;
    let b = m.native.function_range(target)?;
    let size = usize::try_from(a.end.checked_sub(registered)?).ok()?;
    if a.start != registered || b.start != target || size > 2048 || b.end - target != size as u64 {
        return None;
    }
    Some(same_code(
        registered,
        target,
        m.native.bytes_at(registered, size)?,
        m.native.bytes_at(target, size)?,
    ))
}

fn types(m: &Model<'_>, id: usize, spec: u32, caller: i32) -> Option<[i32; 2]> {
    let f = m.md.methods.get(id)?;
    let c = m.md.generic_containers.get(f.generic_container as usize)?;
    let owner = m.typedef(f.declaring_type);
    let ret = m.info(f.return_type as u32)?;
    if *m.fully_shared_methods.get(id)? != 2
        || f.flags & 0x857 != 6
        || f.impl_flags & 0x20 != 0
        || owner.generic_container != -1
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
    let args = m.native.method_arguments(spec, 2)?;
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

// For a parameterless static method, the hidden MethodInfo is in X0.
// It must be the actual full-width load in this block and memory version.
fn local_static_info(prior: &[Step], call: &Step, meta: Id) -> bool {
    for p in prior.iter().rev().take(16) {
        if p.ins.flow != Flow::Next || p.ins.op == Op::Opaque || p.written(SP).is_some() {
            return false;
        }
        if let Some(id) = p.written(0) {
            return id == meta
                && p.ins.word & 0xffc0_001f == 0xf940_0000
                && p.read(crate::graph::MEM).is_some()
                && p.read(crate::graph::MEM) == call.read(crate::graph::MEM);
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
                let Some(meta) = step.read(0) else { continue };
                if !facts.fixed_specs.contains(&meta)
                    || g.uses[meta as usize] != 1
                    || step.ins.word >> 26 != 0x25
                    || self.calls.contains_key(&step.ins.pc)
                    || !local_static_info(&steps[..i], step, meta)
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
                if m.native.method_spec(spec).map(|v| v as usize) != Some(mid) {
                    continue;
                }
                let Some(types) = types(m, mid, spec, d.byval_type) else {
                    continue;
                };
                let callee = &m.md.methods[mid];
                let owner = m.typedef(callee.declaring_type);
                let Some(Access::Member(0, member)) = step
                    .read(0)
                    .and_then(|v| self.reference_access(m, v, m.info(owner.byval_type as u32)?))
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
                if slot
                    && spec_load
                    && *checked
                        .entry((mid, target))
                        .or_insert_with(|| duplicate(m, mid, target) == Some(true))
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
            local_static_info(&g.steps[..words.len()], call, call.read(0).unwrap())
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
        let same = |x, y| same_code(0x1000, 0x3000, &bytes(x), &bytes(y));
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
        assert!(!same_code(0x1000, 0x3000, &bytes(a), &bytes(b)[..12]));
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
        m.fully_shared_methods = vec![2];
        assert_eq!(types(&m, 0, 0, 0), Some([0, 0]));
        assert_eq!(types(&m, 0, 0, 2), None);
        m.fully_shared_methods[0] = 1;
        assert_eq!(types(&m, 0, 0, 0), None);
        m.fully_shared_methods[0] = 2;
        m.md.generic_parameters[1].owner = 1;
        assert_eq!(types(&m, 0, 0, 0), None);
        m.md.generic_parameters[1].owner = 0;
        m.md.methods[0].parameters.swap(0, 1);
        assert_eq!(types(&m, 0, 0, 0), None);
        m.md.methods[0].parameters[0].type_index = 0;
        assert_eq!(types(&m, 0, 0, 0), None);
    }
}
