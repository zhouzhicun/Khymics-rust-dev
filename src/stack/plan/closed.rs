//! Closed value-type constructors can take V0 even though the open VAR
//! signature places its first input (actually MethodInfo) in X1.
use super::*;
use crate::graph::{MEM, Step, V0};
use crate::usage::Facts;

// A complete leaf directly establishes the physical ABI. The stores must
// cover the arguments and the validity byte, with no unmodelled effects.
fn stores(code: &[u8], kinds: &[u8]) -> bool {
    let Some(body) = code.strip_suffix(&0xd65f03c0u32.to_le_bytes()) else {
        return false;
    };
    let (words, tail) = body.as_chunks::<4>();
    if !tail.is_empty() || words.len() > 3 {
        return false;
    }
    let mut seen = 0;
    let mut flag = None;
    for &raw in words {
        let op = u32::from_le_bytes(raw);
        // A single MOVZ of 1 may use any available caller-saved
        // temporary other than the pointer and the first argument.
        if op & !31 == 0x52800020 {
            let tmp = op & 31;
            if !(2..=17).contains(&tmp) || flag.replace(tmp).is_some() {
                return false;
            }
            continue;
        }
        let ins = crate::arm64::decode(op, 0);
        let Some(mem) = ins.memory.as_ref() else {
            return false;
        };
        if mem.base != "x0"
            || mem.writeback
            || mem.post_index
            || mem.index.is_some()
            || !matches!(
                ins.mnemonic.as_str(),
                "strb" | "str" | "stp" | "stur" | "sturb"
            )
        {
            return false;
        }
        let Some((width, lanes)) = layout(&ins) else {
            return false;
        };
        for (n, operand) in ins.operands.iter().take(lanes).enumerate() {
            let off = mem.offset + width * n as i64;
            let bit = match (kinds, off, width, operand.as_str()) {
                ([2 | 8 | 9 | 12], 0, 1, _)
                    if flag.is_some() && reg(operand).map(u32::from) == flag =>
                {
                    1
                }
                ([2], 1, 1, "w1") | ([8 | 9], 4, 4, "w1") | ([12], 4, 4, "s0") => 2,
                ([8 | 9, 8 | 9], 0, 4, "w1") => 1,
                ([8 | 9, 8 | 9], 4, 4, "w2") => 2,
                _ => return false,
            };
            if seen & bit != 0 {
                return false;
            }
            seen |= bit;
        }
    }
    seen == 3 && flag.is_some() == (kinds.len() == 1)
}

fn same(m: &Model<'_>, a: i32, b: i32) -> bool {
    m.info(a as u32)
        .zip(m.info(b as u32))
        .is_some_and(|(x, y)| !x.by_ref && !y.by_ref && x.kind == y.kind && x.data == y.data)
}

fn scalar(m: &Model<'_>, s: &Step) -> Option<Id> {
    let v = s.written(V0)?;
    if let Flow::Call(pc) = s.ins.flow {
        let f = m.unique(pc)?;
        let ret = m.info(m.md.methods[f].return_type as u32)?;
        return (m.return_mask(f) == 1 << V0 && !ret.by_ref && ret.kind == 12).then_some(v);
    }
    (s.ins.operands.first()?.as_str() == "s0"
        && matches!(
            s.ins.mnemonic.as_str(),
            "ldr" | "ldur" | "fadd" | "fsub" | "fmul" | "fdiv" | "fmov" | "fneg" | "fcvt"
        ))
    .then_some(v)
}

struct Binding {
    ty: i32,
    bytes: i64,
    inputs: Vec<(Id, i32)>,
    fp: Option<(Id, Id)>,
}

fn signature(m: &Model<'_>, g: &Graph, site: Site, facts: &Facts) -> Option<Binding> {
    let call = &g.steps[site.i];
    let Flow::Call(pc) = call.ins.flow else {
        return None;
    };
    let mid = m.unique(pc)?;
    let md = m.md.methods.get(mid)?;
    let d = m.md.types.get(md.declaring_type as usize)?;
    let c = m.md.generic_containers.get(d.generic_container as usize)?;
    let n = c.parameter_count;
    let ret = m.info(md.return_type as u32)?;
    if md.name != ".ctor"
        || md.flags & 0x3c57 != 0x1806
        || md.generic_container != -1
        || d.bitfield & 3 != 1
        || d.field_count != 2
        || c.owner != md.declaring_type
        || c.is_method
        || !(1..=2).contains(&n)
        || md.parameters.len() != n as usize
        || ret.kind != 1
        || ret.by_ref
        || m.helpers.contains_key(&pc)
    {
        return None;
    }
    for (i, p) in md.parameters.iter().enumerate() {
        let formal = m.info(p.type_index as u32)?;
        let index = c.parameter_start.checked_add(i as u32)?;
        let gp = m.md.generic_parameters.get(index as usize)?;
        if formal.by_ref
            || formal.kind != 0x13
            || formal.data != u64::from(index)
            || gp.owner as i32 != d.generic_container
            || usize::from(gp.number) != i
        {
            return None;
        }
    }
    let before = &g.steps[g.blocks[site.block].ops.start..site.i];
    let mut binding = None;
    for reg in 1..=n as u8 + 1 {
        let Some(hidden) = before
            .iter()
            .rev()
            .take(24)
            .take_while(|x| x.ins.flow == Flow::Next)
            .find_map(|x| x.written(reg))
        else {
            continue;
        };
        let Some(&spec) = facts.specs.get(&hidden) else {
            continue;
        };
        if !facts.fixed_specs.contains(&hidden) || m.native.method_spec(spec)? as usize != mid {
            continue;
        }
        if binding.replace((reg, hidden, spec)).is_some() {
            return None;
        }
    }
    let (hidden, id, spec) = binding?;
    let args = m.native.owner_arguments(spec, n)?;
    let ids = m.type_ids.get_or_init(|| m.native.type_indices());
    let actual = args
        .iter()
        .map(|p| ids.get(p).copied())
        .collect::<Option<Vec<_>>>()?;
    let ty = crate::layout::constructed_type(m, Some(md.declaring_type), &actual)?;
    let t = m.info(ty as u32)?;
    if t.by_ref || t.kind != 0x15 || m.native.class_arguments(t, n)? != args {
        return None;
    }
    let sig = crate::specialize::class_call(m, ty, mid, &actual)?;
    let kinds = actual
        .iter()
        .map(|&idx| m.info(idx as u32).map(|x| x.kind))
        .collect::<Option<Vec<_>>>()?;
    let bytes = crate::layout::width(m, t)?;
    let frame = m.native.function_range(pc)?;
    let len = frame.end.checked_sub(pc)?;
    if frame.start != pc
        || len > 16
        || !stores(m.native.bytes_at(pc, len as usize)?, &kinds)
        || bytes != if kinds == [2] { 2 } else { 8 }
        || sig
            .parameters
            .iter()
            .zip(&actual)
            .any(|(p, &idx)| !same(m, p.type_index, idx))
    {
        return None;
    }
    let mut inputs = vec![];
    let mut fp = None;
    if kinds == [12] {
        if hidden != 1 || call.read(1)? != id || g.uses[id as usize] != 1 || call.read(V0).is_some()
        {
            return None;
        }
        let step = before
            .iter()
            .rev()
            .take(24)
            .find(|s| s.written(V0).is_some())?;
        let value = scalar(m, step)?;
        if g.uses[value as usize] != 0 {
            return None;
        }
        fp = Some((id, value));
        inputs.push((value, actual[0]));
    } else {
        if hidden != n as u8 + 1 || g.uses[id as usize] != 0 {
            return None;
        }
        if kinds == [2] {
            let normalize = before.iter().rev().find(|x| x.written(1).is_some())?;
            // AND W1, Wn, #1. A full byte without normalization need not be Boolean.
            if normalize.ins.word & !0x3e0 != 0x12000001 {
                return None;
            }
        }
        for (i, &idx) in actual.iter().enumerate() {
            inputs.push((call.read(i as u8 + 1)?, idx));
        }
    }
    Some(Binding {
        ty,
        bytes,
        inputs,
        fp,
    })
}

impl Scan {
    pub(super) fn closed_constructor(
        &self,
        g: &Graph,
        p: &mut Plan,
        m: &Model<'_>,
        a: &Analysis,
        caller: usize,
        facts: &Facts,
    ) -> Option<()> {
        let &[(site, start)] = self.arguments.as_slice() else {
            return None;
        };
        if site.n != 0
            || self.returns != 1
            || self.call_sp? > start
            || self.unbounded.iter().any(|&i| i != site.i)
            || !self.pointer_slots.is_empty()
            || self.outgoing_end.is_some()
            || self.pops.len() != 1
        {
            return None;
        }
        let call = &g.steps[site.i];
        let addr = call.read(0)?;
        if a.specialized.contains_key(&call.ins.pc)
            || !self.addresses.contains_key(&addr)
            || g.uses[addr as usize] != 1
        {
            return None;
        }
        let Binding {
            ty,
            bytes,
            inputs,
            fp,
        } = signature(m, g, site, facts)?;
        let end = start.checked_add(bytes)?;
        let slot = self.slots.get(&start)?;
        let &[init, load] = slot.sites.as_slice() else {
            return None;
        };
        let store = &g.steps[init.i];
        let read = &g.steps[load.i];
        let (pop, off) = self.pops[0];
        if start % bytes != 0
            || end > 0
            || slot.end != end
            || init.block != site.block
            || init.i >= site.i
            || load.i <= site.i
            || off != 0
            || pop.block != load.block
            || pop.i <= load.i
            || !matches!(store.ins.mnemonic.as_str(), "str" | "strh" | "stur")
            || !matches!(read.ins.mnemonic.as_str(), "ldr" | "ldrh" | "ldur")
            || store.ins.operands[0] != if bytes == 2 { "wzr" } else { "xzr" }
            || !read.ins.operands[0].starts_with(if bytes == 2 { 'w' } else { 'x' })
            || store.written(MEM)? != call.read(MEM)?
            || [store, read].iter().any(|s| {
                layout(&s.ins) != Some((bytes, 1))
                    || !s
                        .ins
                        .memory
                        .as_ref()
                        .is_some_and(|x| x.base == "sp" && !x.writeback && x.index.is_none())
            })
        {
            return None;
        }
        let mut saves = Vec::new();
        let mut regs = HashSet::new();
        for (&at, other) in self.slots.iter().rev() {
            if at == start {
                continue;
            }
            if other.blocked
                || (at < end && other.end > start)
                || !regs.insert(self.preserved(g, other)?)
            {
                return None;
            }
            saves.push((at, other, true));
        }
        let produced = read.written(load.reg(g)?)?;
        let block = &g.blocks[load.block];
        let ret_index = block.ops.end - 1;
        let ret = &g.steps[ret_index];
        if ret.ins.flow != Flow::Return
            || !regs.contains(&30)
            || g.uses[produced as usize] != 1
            || uninitialized(g, &saves, &self.pops) != 0
        {
            return None;
        }
        let local = p.locals;
        let mut ops = HashMap::from([(site.i, RecordOp::Closed { local, inputs })]);
        let mut load_action = Action::Drop;
        if ret.read(0) == Some(produced) {
            if bytes != 8
                || read.read(MEM)? != call.written(MEM)?
                || !same(m, m.md.methods[caller].return_type, ty)
                || m.return_mask(caller) != 1
            {
                return None;
            }
            ops.insert(ret_index, RecordOp::Return(local));
        } else {
            // All other stack addresses have already been excluded and
            // the leaf cannot leak this one. Validate the post-call load
            // on every incoming path and the exact typed destination.
            // The unique zero write and call are in the same basic block.
            // An initialized path to the read necessarily ran the constructor.
            if uninitialized(g, &[(start, slot, false)], &self.pops) != 0 {
                return None;
            }
            let dest = g.steps[load.i + 1..ret_index]
                .iter()
                .find(|s| s.inputs.iter().any(|&(_, v)| v == produced))?;
            if !matches!(dest.ins.mnemonic.as_str(), "str" | "strh" | "stur")
                || dest.read(reg(&dest.ins.operands[0])?) != Some(produced)
                || layout(&dest.ins) != Some((bytes, 1))
            {
                return None;
            }
            let crate::infer::Access::Static(_, field) = a.access(m, dest, 0, bytes)? else {
                return None;
            };
            if !same(m, field.ty, ty) {
                return None;
            }
            load_action = Action::Load(local);
        }
        for (_, save, _) in saves {
            for access in &save.sites {
                p.actions
                    .insert((g.steps[access.i].ins.pc, access.n), Action::Drop);
            }
        }
        p.actions.insert((store.ins.pc, 0), Action::Drop);
        p.actions.insert((read.ins.pc, 0), load_action);
        p.silent.insert(addr);
        p.record = Some(ops);
        p.typed.insert(local, ty);
        p.locals += 1;
        if let Some((meta, v)) = fp {
            p.boxed_loads.push(meta);
            p.scalar_input = Some(v);
        }
        Some(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    fn accepts(words: &[u32], types: &[u8]) -> bool {
        stores(
            &words
                .iter()
                .flat_map(|v| v.to_le_bytes())
                .collect::<Vec<_>>(),
            types,
        )
    }

    #[test]
    fn leaf_abi_comes_from_complete_typed_stores() {
        let ret = 0xd65f03c0;
        let one = 0x5280002b; // movz w11,#1
        let byte = 0x3900000b;
        let fp = 0xbd000400;
        assert!(accepts(&[one, byte, fp, ret], &[12]));
        assert!(accepts(&[fp, one, byte, ret], &[12]));
        assert!(accepts(&[one, 0xb9000401, byte, ret], &[8]));
        assert!(accepts(&[one, 0x39000401, byte, ret], &[2]));
        for words in [
            [one, byte, 0xb9000401, ret], // wrong bank
            [one, byte, 0xbd000420, ret], // writes outside receiver
            [one, byte, 0xbd000000, ret], // overlaps flag
            [one, byte, 0xbd000401, ret], // wrong lane
            [one, 0x39000008, fp, ret],   // wrong flag producer
            [byte, one, fp, ret],         // stale flag
            [one, byte, fp, 0x9400002a],  // a call cannot terminate this leaf
        ] {
            assert!(!accepts(&words, &[12]));
        }
    }

    #[test]
    fn record_arguments_allow_reordered_stores_but_not_reordered_lanes() {
        let ret = 0xd65f03c0;
        assert!(accepts(&[0x29000801, ret], &[8, 9]));
        assert!(accepts(&[0xb9000402, 0xb9000001, ret], &[8, 8]));
        assert!(!accepts(&[0x29000402, ret], &[8, 8]));
        assert!(!accepts(&[0xb9000001, 0xb9000001, ret], &[8, 8]));
        assert!(!accepts(&[0x29000801, 0x94000008, ret], &[8, 8]));
        assert!(!accepts(&[0x29000801, ret], &[8, 12]));
    }
}
