//! A ref to a stack record can be mutated by the call. Only the declared
//! field type survives it. Always retain the subsequent physical load.
use super::*;
use crate::arm64::Flow;
use crate::graph::{Id, MEM};
use crate::model::Model;

fn returned_reference(m: &Model<'_>, call: &Step, load: &Step, state: &State) -> Option<(Id, i32)> {
    let Flow::Call(target) = call.ins.flow else {
        return None;
    };
    // An ordinary aligned LDR Xd,[SP,#imm], not a pointer alias or
    // writeback. The first memory version after the call is required.
    if load.ins.word & 0xffc0_03e0 != 0xf940_03e0
        || load.read(MEM)? != call.written(MEM)?
        || m.helpers.contains_key(&target)
    {
        return None;
    }
    let out = load.written(reg(load.ins.operands.first()?)?)?;
    let id = m.unique(target)?;
    let method = m.md.methods.get(id)?;
    let [p] = method.parameters.as_slice() else {
        return None;
    };
    let class = m.md.types.get(method.declaring_type as usize)?;
    let arg = m.info(p.type_index as u32)?;
    let ret = m.info(method.return_type as u32)?;
    if method.generic_container != -1
        || class.generic_container != -1
        || method.flags & 0x2400 != 0
        || ret.by_ref
        || !matches!(ret.kind, 1..=14 | 0x1c)
        || !arg.by_ref
        || arg.kind != 0x11
        || m.addresses.get(id).copied()?? != target
    {
        return None;
    }
    let r = usize::from(method.flags & 16 == 0);
    call.read(r as u8)?;
    let base = state.offsets[r]?;
    let sp = state.offsets[SP as usize]?;
    let d = m.md.types.get(arg.definition? as usize)?;
    let t = m.info(d.byval_type as u32)?;
    if sp >= 0
        || sp % 16 != 0
        || base < sp
        || base % 8 != 0
        || t.kind != 0x11
        || t.by_ref
        || t.definition != arg.definition
        || d.bitfield & 3 != 1
        || d.flags & 0x10 != 0
        || d.generic_container != -1
    {
        return None;
    }
    let bytes = crate::layout::width(m, t)?;
    let place = sp.checked_add(load.ins.memory.as_ref()?.offset)?;
    let end = base.checked_add(bytes)?;
    if place < base || place.checked_add(8)? > end || end > 0 {
        return None;
    }
    let offset = place.checked_sub(base)?.checked_add(16)?;
    let fs = crate::layout::fields(m, d.byval_type)?;
    let field = crate::infer::container(fs, offset, 8)?;
    (field.width == 8
        && field.offset == offset
        && crate::infer::reference(m, m.info(field.ty as u32)?))
    .then_some((out, field.ty))
}

// A normal return through a single managed out T supplies a fresh
// reference type. Keep the memory read. Never forward the pre-call word,
// or use an in/ref argument as evidence of a definite assignment.
fn out_reference(m: &Model<'_>, call: &Step, load: &Step, state: &State) -> Option<(Id, i32)> {
    let Flow::Call(target) = call.ins.flow else {
        return None;
    };
    let id = m.unique(target)?;
    let method = m.md.methods.get(id)?;
    let class = m.md.types.get(method.declaring_type as usize)?;
    let ret = m.info(method.return_type as u32)?;
    if m.helpers.contains_key(&target)
        || method.generic_container != -1
        || class.generic_container != -1
        || method.flags & 0x2400 != 0
        || ret.by_ref
        || !(matches!(ret.kind, 1 | 2)
            || crate::infer::reference(m, ret) && crate::layout::closed_element(m, ret))
        || m.addresses.get(id).copied()?? != target
        || !crate::specialize::register_call(m, method)
        || load.ins.word & 0xffc0_03e0 != 0xf940_03e0
        || load.read(MEM)? != call.written(MEM)?
    {
        return None;
    }
    let sp = state.offsets[SP as usize]?;
    let place = sp.checked_add(load.ins.memory.as_ref()?.offset)?;
    if sp >= 0 || sp % 16 != 0 || place < sp || place % 8 != 0 || place.checked_add(8)? > 0 {
        return None;
    }
    let mut found = None;
    for (r, receiver, ty) in m.abi_inputs(method) {
        let t = m.info(ty as u32)?;
        if !t.by_ref {
            if r < 8 && state.derived & (1 << r) != 0 {
                return None;
            }
            continue;
        }
        if receiver
            || r >= 8
            || call.read(r).is_none()
            || state.offsets[r as usize]? != place
            || found.is_some()
            || t.kind != 0x12
            || t.attributes & 3 != 2
        {
            return None;
        }
        let d = m.md.types.get(t.definition? as usize)?;
        let byval = m.info(d.byval_type as u32)?;
        if byval.by_ref
            || byval.kind != t.kind
            || byval.definition != t.definition
            || d.bitfield & 1 != 0
            || d.generic_container != -1
        {
            return None;
        }
        found = Some(d.byval_type);
    }
    Some((load.written(reg(load.ins.operands.first()?)?)?, found?))
}

// Beyond a basic block, an address computed from a different frame
// must never inherit the field type. Require the same SP SSA name and
// the exact post-call memory version, including both sides of a join.
fn candidates(g: &Graph, b: usize, i: usize) -> impl Iterator<Item = &Step> {
    let block = &g.blocks[b];
    let call = &g.steps[i];
    let sp = g.steps[block.ops.start..i]
        .iter()
        .rev()
        .take(12)
        .find_map(|s| s.written(SP).or_else(|| s.read(SP)));
    // The short scan is only a search bound. The SSA check, not
    // adjacency in the decoded stream, rules out other reaching writes.
    g.steps[i + 1..]
        .iter()
        .take(32)
        .take_while(|s| {
            s.written(SP).is_none()
                && s.written(MEM).is_none()
                && !matches!(
                    s.ins.op,
                    crate::arm64::Op::Opaque | crate::arm64::Op::Atomic
                )
        })
        .enumerate()
        .filter_map(move |(n, s)| {
            if s.ins.word & 0xffc0_03e0 != 0xf940_03e0
                || s.read(MEM)? != call.written(MEM)?
                || (i + 1 + n >= block.ops.end && s.read(SP)? != sp?)
            {
                return None;
            }
            Some(s)
        })
}

pub(crate) fn returned_references(g: &Graph, m: &Model<'_>) -> HashMap<Id, i32> {
    let mut types = HashMap::new();
    if !g
        .steps
        .iter()
        .any(|s| s.ins.word & 0xffc0_03e0 == 0xf940_03e0)
    {
        return types;
    }
    walk(g, |b, i, state, _| {
        let call = &g.steps[i];
        if !matches!(call.ins.flow, Flow::Call(_)) || state.derived & 255 == 0 {
            return;
        }
        for load in candidates(g, b, i) {
            if let Some((id, ty)) = returned_reference(m, call, load, state)
                && crate::infer::delegate_invoke(m, ty).is_some()
            {
                types.insert(id, ty);
            } else if let Some((id, ty)) = out_reference(m, call, load, state) {
                types.insert(id, ty);
            }
        }
    });
    types
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{input::Inputs, model::AddressMethods};
    #[test]
    fn managed_out_slot_supplies_only_the_fresh_declared_reference_type() {
        let run = |flags: u64, prior: u32, update: u32, read: u32, duplicate: bool| {
            let mut elf = crate::native::tests::example();
            elf[0x480..0x48b].copy_from_slice(b"Example.dll");
            for (at, word) in [
                (0x688, 0x0012_0000u64),
                (0x698, flags),
                (0x6a8, 0x000c_0000), // float parameter in v0
                (0x6b8, 0x0001_0000),
            ] {
                elf[at..at + 8].copy_from_slice(&word.to_le_bytes());
            }
            let input = Inputs {
                elf,
                metadata: crate::metadata::tests::fixture(31, 4),
            };
            let mut m = Model::load(&input).unwrap();
            m.md.types[0].bitfield = 0;
            m.md.types[0].generic_container = -1;
            m.md.types[0].byval_type = 0;
            let f = &mut m.md.methods[0];
            f.flags = 6;
            f.return_type = 3;
            f.generic_container = -1;
            f.parameters[0].type_index = 2;
            let mut out = f.parameters[0].clone();
            out.type_index = 1;
            f.parameters.push(out.clone());
            if duplicate {
                f.parameters.push(out);
            }
            m.addresses[0] = Some(0x1100);
            m.address_map.insert(0x1100, AddressMethods::Single(0));
            let words = [
                0xd10083ffu32,
                prior,
                0x910023e1,
                0x9400003d,
                update,
                read,
                0xd65f03c0,
            ];
            let bytes = words
                .into_iter()
                .flat_map(u32::to_le_bytes)
                .collect::<Vec<_>>();
            let g = Graph::build(0x1000, &bytes, |pc| m.call_mask(pc), 0).unwrap();
            returned_references(&g, &m)
                .get(&g.steps[5].written(8).unwrap())
                .copied()
        };
        const NOP: u32 = 0xd503201f;
        const LOAD: u32 = 0xf94007e8; // ldr x8,[sp,#8]
        const OUT: u64 = 0x2012_0002;
        assert_eq!(run(OUT, 0xf90007e0, NOP, LOAD, false), Some(0));
        for mode in [0, 1, 3] {
            assert_eq!(run(0x2012_0000 | mode, NOP, NOP, LOAD, false), None);
        }
        assert_eq!(run(OUT, 0x910023e2, NOP, LOAD, true), None);
        assert_eq!(run(OUT, 0x910023e0, NOP, LOAD, false), None);
        for (update, read) in [
            (0xf90007e0, LOAD), // later store
            (0x9400003c, LOAD), // intervening call
            (0xd10043ff, LOAD), // different frame
            (NOP, 0xf9400be8),  // different slot
            (NOP, 0xb9400be8),  // truncated pointer
        ] {
            assert_eq!(run(OUT, NOP, update, read, false), None);
        }
    }

    #[test]
    fn joined_reload_requires_the_calls_memory_and_stack_versions() {
        let check = |left: u32, right: u32| {
            // Prepare a ref parameter, call, branch and merge at LDR.
            let words = [
                0xd10083ff_u32,
                0x910023e1,
                0x9400003e,
                0xb4000060,
                left,
                0x14000002,
                right,
                0xf94007e8,
                0xd65f03c0,
            ];
            let bytes = words
                .into_iter()
                .flat_map(u32::to_le_bytes)
                .collect::<Vec<_>>();
            let g = Graph::build(0x1000, &bytes, |_| 3, 0).unwrap();
            candidates(&g, 0, 2).map(|s| s.ins.pc).collect::<Vec<_>>()
        };
        const NOP: u32 = 0xd503201f;
        assert_eq!(check(NOP, 0xaa0003f3), [0x101c]);
        for op in [0xf90007ff, 0xd10043ff, 0xd63f0120, 0x94000030, 0xffff_ffff] {
            assert!(check(op, NOP).is_empty());
            assert!(check(NOP, op).is_empty());
        }
    }
    #[test]
    fn ref_call_recovers_the_post_call_type_only_inside_the_record() {
        let mut elf = crate::native::tests::example();
        elf[0x480..0x48b].copy_from_slice(b"Example.dll");
        for (at, word) in [
            (0x688, 0x80110000u64),
            (0x698, 0x20110000),
            (0x6a0, 0),
            (0x6a8, 0x1c0000),
            (0x6b8, 0x10000),
            (0x6e0, 24),
        ] {
            elf[at..at + 8].copy_from_slice(&word.to_le_bytes());
        }
        let input = Inputs {
            elf,
            metadata: crate::metadata::tests::fixture(31, 4),
        };
        let mut m = Model::load(&input).unwrap();
        m.md.types[0].bitfield = 1;
        m.md.types[0].flags = 8;
        m.md.types[0].generic_container = -1;
        m.md.types[0].byval_type = 0;
        m.md.types[0].field_count = 1;
        m.md.fields[0].type_index = 2;
        m.md.methods[0].flags = 6;
        m.md.methods[0].return_type = 3;
        m.md.methods[0].parameters[0].type_index = 1;
        m.md.methods[0].generic_container = -1;
        m.addresses[0] = Some(0x1100);
        m.address_map.insert(0x1100, AddressMethods::Single(0));
        let run = |m: &Model<'_>, ptr, op, read| {
            let words = [0xd10083ffu32, ptr, 0x9400003e, op, read, 0xd65f03c0];
            let bytes = words
                .into_iter()
                .flat_map(u32::to_le_bytes)
                .collect::<Vec<_>>();
            let g = Graph::build(0x1000, &bytes, |_| 3, 0).unwrap();
            let mut result = None;
            walk(&g, |_, i, state, _| {
                if i == 2 {
                    result = returned_reference(m, &g.steps[i], &g.steps[4], state);
                }
            });
            result.map(|(id, t)| {
                assert_eq!(Some(id), g.steps[4].written(8));
                t
            })
        };
        const PTR: u32 = 0x910023e1; // add x1,sp,#8
        const NOP: u32 = 0xd503201f;
        const LOAD: u32 = 0xf94007e8; // ldr x8,[sp,#8]
        assert_eq!(run(&m, PTR, NOP, LOAD), Some(2));
        for (pointer, op, read) in [
            (PTR, NOP, 0xf94003e8),        // preceding word
            (PTR, NOP, 0xf9400be8),        // past end
            (PTR, NOP, 0xb9400be8),        // truncated pointer
            (PTR, 0xf90007ff, LOAD),       // memory no longer from BL
            (0x910083e1, NOP, 0xf94013e8), // outside frame
        ] {
            assert_eq!(run(&m, pointer, op, read), None);
        }
        m.md.methods[0].parameters[0].type_index = 0;
        assert_eq!(run(&m, PTR, NOP, LOAD), None);
        m.md.methods[0].parameters[0].type_index = 1;
        m.md.types[0].flags = 16;
        assert_eq!(run(&m, PTR, NOP, LOAD), None);
    }
}
