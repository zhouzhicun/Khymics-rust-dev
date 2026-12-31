//! Project a closed record only when its address is a single managed
//! ref/out parameter. The call, not the earlier zero store, supplies the
//! memory version read by subsequent field loads.
use super::*;
use crate::{graph::MEM, infer::Field, model::ident};

fn record_type(
    g: &Graph,
    site: Site,
    m: &Model<'_>,
    a: &Analysis,
    facts: &crate::usage::Facts,
) -> Option<i32> {
    let (mid, spec, hidden) = fixed_member(g, site.i, m, facts)?;
    let method = m.md.methods.get(mid)?;
    let step = &g.steps[site.i];
    let result = m.info(method.return_type as u32)?;
    if site.n == 0
        || site.n >= usize::from(hidden)
        || result.by_ref
        || !matches!(result.kind, 1 | 2)
        || m.param_mask(method) != (1u128 << hidden) - 1
        || (0..hidden).any(|r| step.read(r).is_none())
        || a.specialized.contains_key(&step.ins.pc)
    {
        return None;
    }
    let receiver = m.info(a.ty(step.read(0)?)? as u32)?;
    let d = m.md.types.get(method.declaring_type as usize)?;
    let container = m.md.generic_containers.get(d.generic_container as usize)?;
    if receiver.definition != Some(method.declaring_type)
        || !crate::infer::reference(m, receiver)
        || container.owner != method.declaring_type
        || container.is_method
        || !(1..=32).contains(&container.parameter_count)
        || m.native
            .class_arguments(receiver, container.parameter_count)?
            != m.native.owner_arguments(spec, container.parameter_count)?
    {
        return None;
    }
    let args = crate::layout::arguments(m, receiver, d)?;
    let mut slot = None;
    for (n, p) in method.parameters.iter().enumerate() {
        let formal = m.info(p.type_index as u32)?;
        let actual = if formal.kind == 0x13 {
            let i = u32::try_from(formal.data).ok()?;
            let var = m.md.generic_parameters.get(i as usize)?;
            if var.owner as i32 != d.generic_container
                || container
                    .parameter_start
                    .checked_add(u32::from(var.number))?
                    != i
            {
                return None;
            }
            *args.get(usize::from(var.number))?
        } else {
            p.type_index
        };
        if n + 1 == site.n {
            if !formal.by_ref || formal.kind != 0x13 || formal.attributes & 3 == 1 {
                return None;
            }
            slot = Some(actual);
        } else if formal.by_ref
            || !word_parameter(m, actual)
            || !crate::layout::closed_element(m, m.info(actual as u32)?)
        {
            return None;
        }
    }
    slot
}

// A pair of references can still have automatic layout. In that case
// require the registered constructor to establish both stores in order.
fn members<'a>(m: &'a Model<'_>, ty: i32) -> Option<&'a [Field]> {
    let t = m.info(ty as u32)?;
    let d = m.md.types.get(t.definition? as usize)?;
    if !crate::layout::closed_element(m, t) || t.by_ref || d.bitfield & 3 != 1 || d.field_count != 2
    {
        return None;
    }
    match d.flags & 0x18 {
        0 => crate::layout::reference_record(m, ty, 16)?,
        8 if crate::layout::complete_value(m, t, 16) => (),
        _ => return None,
    }
    let fs = crate::layout::fields(m, ty)?;
    let [first, second] = fs else { return None };
    for (n, f) in fs.iter().enumerate() {
        let ty = m.info(f.ty as u32)?;
        let raw = m.md.fields.get(f.number)?;
        if f.is_static
            || f.offset != 16 + 8 * n as i64
            || f.width != 8
            || !crate::infer::reference(m, ty)
            || !crate::layout::closed_element(m, ty)
            || ident(&raw.name) != raw.name
            || m.info(raw.type_index as u32)?.attributes & 0x57 != 6
        {
            return None;
        }
    }
    (m.md.fields[first.number].name != m.md.fields[second.number].name).then_some(fs)
}

fn exact_load(s: &Step, version: Id) -> Option<Id> {
    let mem = s.ins.memory.as_ref()?;
    if !matches!(s.ins.mnemonic.as_str(), "ldr" | "ldur")
        || !s.ins.operands.first()?.starts_with('x')
        || mem.base != "sp"
        || mem.index.is_some()
        || mem.writeback
        || mem.post_index
        || s.read(MEM)? != version
    {
        return None;
    }
    s.written(reg(&s.ins.operands[0])?)
}

// A managed reference is not an integer representation of the pointer.
// Follow full-width copies and joins until a reference consumer. In
// particular, a W read or pointer arithmetic must keep the raw load.
fn reference_uses(g: &Graph, m: &Model<'_>, source: Id, ty: i32, caller: usize) -> Option<()> {
    if g.steps.len() > 1024 || g.uses[source as usize] == 0 {
        return None;
    }
    let mut seen = HashSet::new();
    let mut work = vec![source];
    while let Some(id) = work.pop() {
        if !seen.insert(id) {
            continue;
        }
        if seen.len() > 16 {
            return None;
        }
        for phi in g.blocks.iter().flat_map(|b| &b.phis) {
            if phi.args.iter().any(|&(_, v)| v == id) {
                work.push(phi.id);
            }
        }
        for s in &g.steps {
            for &(r, v) in &s.inputs {
                if v != id {
                    continue;
                }
                match s.ins.flow {
                    Flow::Return if r == 0 => {
                        let ret = m.info(m.md.methods.get(caller)?.return_type as u32)?;
                        if !crate::layout::reference_store(m, m.info(ty as u32)?, ret) {
                            return None;
                        }
                    }
                    Flow::Call(pc) if r == 0 => {
                        let method = m.md.methods.get(m.unique(pc)?)?;
                        if method.flags & 16 != 0 {
                            return None;
                        }
                        let mut owner = m.info(ty as u32)?.definition?;
                        for _ in 0..16 {
                            if owner == method.declaring_type {
                                break;
                            }
                            owner = m
                                .info(m.md.types.get(owner as usize)?.parent_type as u32)?
                                .definition?;
                        }
                        if owner != method.declaring_type {
                            return None;
                        }
                    }
                    _ if matches!(s.ins.mnemonic.as_str(), "cbz" | "cbnz")
                        && s.ins.operands.first()?.starts_with('x') => {}
                    Flow::Next
                        if matches!(s.ins.mnemonic.as_str(), "mov" | "csel")
                            && s.ins.operands.first()?.starts_with('x') =>
                    {
                        let dst = s.written(reg(&s.ins.operands[0])?)?;
                        work.push(dst);
                    }
                    _ => return None,
                }
            }
        }
    }
    Some(())
}

impl Scan {
    pub(in crate::stack::plan) fn borrowed_fields(
        &self,
        g: &Graph,
        p: &mut Plan,
        m: &Model<'_>,
        a: &Analysis,
        facts: &crate::usage::Facts,
        caller: usize,
    ) -> Option<()> {
        let [(site, start)] = self.arguments.as_slice() else {
            return None;
        };
        let offset = start.checked_add(8)?;
        let call = &g.steps[site.i];
        let pointer = call.read(site.n as Reg)?;
        if self.outgoing_end.is_some()
            || !self.pointer_slots.is_empty()
            || self.call_sp? > *start
            || *start % 8 != 0
            || *start > -16
            || g.uses[pointer as usize] != 1
            || !self.addresses.contains_key(&pointer)
            || self.unbounded.iter().any(|&i| i != site.i)
            || p.action(call.ins.pc, site.n) != Action::Keep
        {
            return None;
        }
        let lo = self.slots.get(start)?;
        let hi = self.slots.get(&offset)?;
        if lo.blocked
            || hi.blocked
            || lo.view != b'x'
            || hi.view != b'x'
            || lo.end != offset
            || hi.end != offset + 8
        {
            return None;
        }
        let first = lo.sites.iter().copied().find(|s| !s.load(g))?;
        let zero = &g.steps[first.i];
        let mem = zero.ins.memory.as_ref()?;
        if first.n != 0
            || zero.ins.mnemonic != "stp"
            || zero.ins.operands[0] != "xzr"
            || zero.ins.operands[1] != "xzr"
            || mem.base != "sp"
            || mem.index.is_some()
            || mem.writeback
            || mem.post_index
        {
            return None;
        }
        let ty = record_type(g, *site, m, a, facts)?;
        let fields = members(m, ty)?;
        let mut events = Slot {
            end: offset + 8,
            view: b'x',
            blocked: false,
            sites: vec![first, *site],
        };
        let mut reads = vec![];
        let version = call.written(MEM)?;
        for (n, slot) in [lo, hi].into_iter().enumerate() {
            for &s in &slot.sites {
                let step = &g.steps[s.i];
                if p.action(step.ins.pc, s.n) != Action::Keep {
                    return None;
                }
                if s.i == first.i && s.n == n {
                    continue;
                }
                let id = exact_load(step, version)?;
                if reads.len() >= 4 {
                    return None;
                }
                reference_uses(g, m, id, fields[n].ty, caller)?;
                reads.push((step.ins.pc, id, fields[n]));
                events.sites.push(s);
            }
        }
        if reads.is_empty() || uninitialized(g, &[(*start, &events, false)], &self.pops) != 0 {
            return None;
        }
        let local = p.locals;
        p.record = Some(HashMap::from([(
            first.i,
            RecordOp::Statement(format!("__stack{local} = default;")),
        )]));
        p.silent.insert(pointer);
        p.actions
            .insert((call.ins.pc, site.n), Action::Borrow(local));
        for (pc, id, f) in reads {
            p.actions.insert(
                (pc, 0),
                Action::Result {
                    local,
                    field: f.number as u32,
                    null_test: false,
                },
            );
            p.reference_loads.insert(id);
            p.borrowed_loads.insert(id, f.ty);
        }
        p.typed.insert(local, ty);
        p.locals += 1;
        Some(())
    }
}
#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn reads_need_the_calls_unchanged_memory_version_and_an_exact_x_register() {
        let check = |between, load| {
            let bytes = [0x94000040u32, between, load, 0xd65f03c0]
                .into_iter()
                .flat_map(u32::to_le_bytes)
                .collect::<Vec<_>>();
            let g = Graph::build(0x1000, &bytes, |_| 3, 1).unwrap();
            exact_load(&g.steps[2], g.steps[0].written(MEM).unwrap()).is_some()
        };
        let nop = 0xd503201f;
        let load = 0xf94007e0;
        assert!(check(nop, load));
        assert!(!check(0x9400003f, load)); // Another call
        assert!(!check(0xf90007e1, load)); // Overwrite
        assert!(!check(nop, 0xb9400be0)); // Truncate to W0
        assert!(!check(nop, 0xfd4007e0)); // Reinterpret as D0
        assert!(!check(nop, 0xf84087e0)); // Pop
        assert!(!check(nop, 0xf9400420)); // Different base
    }

    #[test]
    fn reference_reads_reject_an_integer_use_through_a_copy() {
        let mut elf = crate::native::tests::example();
        elf[0x480..0x48b].copy_from_slice(b"Example.dll");
        let input = crate::input::Inputs {
            elf,
            metadata: crate::metadata::tests::fixture(31, 4),
        };
        let model = Model::load(&input).unwrap();
        let accepts = |transfer, branch| {
            let code = [0xf94003e8u32, transfer, branch, 0xd503201f, 0xd65f03c0]
                .into_iter()
                .flat_map(u32::to_le_bytes)
                .collect::<Vec<_>>();
            let graph = Graph::build(0x1000, &code, |_| 0, 0).unwrap();
            reference_uses(&graph, &model, graph.steps[0].written(8).unwrap(), 0, 0).is_some()
        };
        let mov = 0xaa08_03e9; // mov x9,x8
        let cbz = 0xb400_0049; // cbz x9, +8
        assert!(accepts(mov, cbz));
        assert!(!accepts(mov, 0x3400_0049)); // cbz w9
        assert!(!accepts(0x2a08_03e9, cbz)); // mov w9,w8
        assert!(!accepts(0x9100_2109, cbz)); // add x9,x8,#8
    }
}
