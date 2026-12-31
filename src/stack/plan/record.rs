//! A zero-initialized record may be borrowed twice by the same call:
//! a mutable receiver inside it and the enclosing record by ref.
//! Keep both aliases on one typed local. Never forward a pre-call value.
use super::*;
use crate::{
    graph::{MEM, Step},
    infer::Field,
    model::ident,
    native::TypeInfo,
};

pub(crate) enum RecordOp {
    Closed {
        local: usize,
        inputs: Vec<(Id, i32)>,
    },
    Construct {
        method: usize,
        local: usize,
    },
    Return(usize),
    Skip,
    Statement(String),
    Read(String),
}

fn same(a: TypeInfo, b: TypeInfo) -> bool {
    !a.by_ref && !b.by_ref && a.kind == b.kind && a.data == b.data
}

fn target(s: &Step) -> Option<u64> {
    if let Flow::Call(t) = s.ins.flow {
        Some(t)
    } else {
        None
    }
}

// The hidden MethodInfo follows the receiver and sole byref parameter.
// It may not be part of the ordinary managed argument mask.
fn record_type(
    m: &Model<'_>,
    facts: &crate::usage::Facts,
    before: &[Step],
    id: usize,
) -> Option<i32> {
    let md = m.md.methods.get(id)?;
    let [param] = md.parameters.as_slice() else {
        return None;
    };
    let arg = m.info(param.type_index as u32)?;
    let ret = m.info(md.return_type as u32)?;
    let c = m.md.generic_containers.get(md.generic_container as usize)?;
    let gp = m.md.generic_parameters.get(c.parameter_start as usize)?;
    if md.flags & 0x2457 != 6
        || ret.by_ref
        || ret.kind != 1
        || !c.is_method
        || c.parameter_count != 1
        || c.owner as usize != id
        || gp.number != 0
        || gp.owner as i32 != md.generic_container
        || arg.kind != 0x1e
        || !arg.by_ref
        || arg.attributes & 3 != 0
        || arg.data != u64::from(c.parameter_start)
    {
        return None;
    }
    let hidden = before.iter().rev().find_map(|s| s.written(2))?;
    let spec = *facts.specs.get(&hidden)?;
    if !facts.fixed_specs.contains(&hidden) || m.native.method_spec(spec)? as usize != id {
        return None;
    }
    let ptr = *m.native.method_arguments(spec, 1)?.first()?;
    let t = m.native.type_at(ptr)?;
    let d = m.md.types.get(t.definition? as usize)?;
    (t.kind == 0x11
        && d.generic_container == -1
        && d.bitfield & 3 == 1
        && same(t, m.info(d.byval_type as u32)?))
    .then_some(d.byval_type)
}

// Account for every instance field, including fields that are only zeroed.
// Registered offsets, not declaration order, define the actual storage.
fn members<'a>(m: &'a Model<'_>, ty: i32, bytes: i64) -> Option<&'a [Field]> {
    let t = m.info(ty as u32)?;
    let d = m.md.types.get(t.definition? as usize)?;
    let mut seen = HashSet::new();
    let fields = crate::layout::fields(m, ty)?;
    if t.by_ref
        || t.kind != 0x11
        || d.bitfield & 3 != 1
        || d.generic_container != -1
        || fields.len() != d.field_count as usize
        || fields.len() > 64
        || crate::layout::width(m, t)? != bytes
    {
        return None;
    }
    for (i, f) in fields.iter().enumerate() {
        let end = f.offset.checked_add(f.width)?;
        if f.width <= 0
            || f.offset < 16
            || end > 16 + bytes
            || f.is_static
            || m.info(f.ty as u32)?.by_ref
            || fields[..i]
                .iter()
                .any(|o| o.offset < end && f.offset < o.offset + o.width)
            || !seen.insert(ident(&m.md.fields.get(f.number)?.name))
        {
            return None;
        }
    }
    Some(fields)
}

fn field(m: &Model<'_>, fs: &[Field], offset: i64, width: i64) -> Option<(TypeInfo, String)> {
    let f = fs
        .iter()
        .find(|f| f.offset == offset + 16 && f.width == width)?;
    let t = m.info(f.ty as u32)?;
    (t.attributes & 0x77 == 6).then(|| (t, ident(&m.md.fields[f.number].name)))
}

fn trivial_load(code: &[u8], offset: i64) -> bool {
    (0..32768).contains(&offset)
        && offset % 8 == 0
        && code.len() == 8
        && code[..4] == (0xf9400000u32 | ((offset as u32 / 8) << 10)).to_le_bytes()
        && code[4..] == 0xd65f03c0u32.to_le_bytes()
}

// A private field must not be named directly. Only a unique accessible
// accessor whose complete implementation is the same load and RET qualifies.
fn accessor(m: &Model<'_>, ty: i32, offset: i64, ret: TypeInfo) -> Option<String> {
    let fs = members(m, ty, 16)?;
    let f = fs
        .iter()
        .find(|f| f.offset == 16 + offset && f.width == 8)?;
    if !same(ret, m.info(f.ty as u32)?) || !crate::infer::reference(m, ret) {
        return None;
    }
    // A card mark on the first word must refer to a real reference.
    if fs.len() != 2
        || fs.iter().any(|f| {
            f.width != 8
                || !m
                    .info(f.ty as u32)
                    .is_some_and(|info| crate::infer::reference(m, info))
        })
    {
        return None;
    }
    let d = m.md.types.get(m.info(ty as u32)?.definition? as usize)?;
    let mut name = None;
    for n in d.method_start..d.method_start.checked_add(d.method_count)? {
        let md = m.md.methods.get(n as usize)?;
        if Some(md.declaring_type) != m.info(ty as u32)?.definition
            || md.flags & 0x2c57 != 0x806
            || md.generic_container != -1
            || !md.parameters.is_empty()
            || !md.name.starts_with("get_")
            || !same(ret, m.info(md.return_type as u32)?)
        {
            continue;
        }
        let pc = m.addresses.get(n as usize).copied()??;
        if trivial_load(m.native.bytes_at(pc, 8)?, offset)
            && name.replace(ident(&md.name)).is_some()
        {
            return None;
        }
    }
    name
}

fn dirty(m: &Model<'_>, s: &Step) -> Option<()> {
    let h = m.helpers.get(&target(s)?)?;
    (h.name == "il2cpp_codegen_write_barrier_dirty" && h.args == 1 && !h.returns).then_some(())
}

fn clear(mask: &mut u128, off: i64, width: i64, bytes: i64) -> Option<()> {
    if off < 0 || width <= 0 || off.checked_add(width)? > bytes || bytes > 128 || width > 128 {
        return None;
    }
    let bits = (u128::MAX >> (128 - width)) << off;
    if *mask & bits != 0 {
        return None;
    }
    *mask |= bits;
    Some(())
}

impl Scan {
    pub(super) fn borrowed_record(
        &self,
        g: &Graph,
        p: &mut Plan,
        m: &Model<'_>,
        facts: &crate::usage::Facts,
        id: usize,
    ) -> Option<()> {
        let [marks @ .., (receiver, at), (borrow, base)] = self.arguments.as_slice() else {
            return None;
        };
        let block = &g.blocks[borrow.block];
        let call = &g.steps[borrow.i];
        if !self.unbounded.is_empty()
            || self.outgoing_end.is_some()
            || !self.pointer_slots.is_empty()
            || self.returns != 1
            || self.call_sp != Some(*base)
            || *base >= 0
            || at <= base
            || receiver.i != borrow.i
            || receiver.n != 0
            || borrow.n != 1
            || call.read(0).is_none()
            || call.read(1).is_none()
            || marks.is_empty()
            || marks[0].1 != *at
            || marks
                .iter()
                .any(|(s, _)| s.block != borrow.block || s.n != 0)
            || block.ops.len() > 192
            || !block.edges.is_empty()
            || g.steps[block.ops.end - 1].ins.flow != Flow::Return
        {
            return None;
        }
        let invoke = m.unique(target(call)?)?;
        let md = m.md.methods.get(invoke)?;
        let ty = record_type(m, facts, &g.steps[block.ops.start..borrow.i], invoke)?;
        let bytes = crate::layout::width(m, m.info(ty as u32)?)?;
        let end = base.checked_add(bytes)?;
        if !(16..=128).contains(&bytes)
            || end > 0
            || at.checked_add(16)? > end
            || self.slots.range(..*base).any(|(_, s)| s.end > *base)
        {
            return None;
        }
        // A positive offset can read an incoming stack argument. It is
        // not in the local slot map and must retain its original address.
        if g.steps.iter().any(|s| {
            s.ins.memory.is_some()
                && p.get(&s.ins.pc).is_none()
                && s.inputs.iter().any(|(_, v)| self.addresses.contains_key(v))
        }) {
            return None;
        }
        // Refuse to retire any address calculation when a frame address
        // reaches a join or an independent raw stack access.
        if g.blocks.iter().any(|b| {
            b.phis
                .iter()
                .any(|phi| phi.args.iter().any(|(_, v)| self.addresses.contains_key(v)))
        }) || self.slots.iter().any(|(&addr, slot)| {
            !(*base..end).contains(&addr)
                && slot
                    .sites
                    .iter()
                    .any(|s| p.action(g.steps[s.i].ins.pc, s.n) != Action::Drop)
        }) {
            return None;
        }
        let fields = members(m, ty, bytes)?;
        let (t, member) = field(m, fields, at - base, 16)?;
        if t.definition != Some(md.declaring_type) || t.kind != 0x11 {
            return None;
        }
        let local = format!("__stack{}", p.locals);
        let place = format!("{local}.{member}");
        let mut ops = HashMap::new();
        let mut sites = BTreeMap::new();
        for (&addr, slot) in self.slots.range(*base..end) {
            for s in &slot.sites {
                let step = &g.steps[s.i];
                let mem = step.ins.memory.as_ref()?;
                if s.block != borrow.block
                    || mem.base != "sp"
                    || mem.index.is_some()
                    || mem.writeback
                    || mem.post_index
                    || p.action(step.ins.pc, s.n) != Action::Keep
                    || slot.end > end
                {
                    return None;
                }
                if s.n == 0 {
                    sites.insert(s.i, addr);
                }
            }
        }
        let mut calls = block
            .ops
            .clone()
            .filter(|&i| matches!(g.steps[i].ins.flow, Flow::Call(_) | Flow::CallIndirect));
        let factory = calls.next()?;
        let create = &g.steps[factory];
        let producer = m.md.methods.get(m.unique(target(create)?)?)?;
        if producer.flags & 0x2457 != 0x16
            || producer.generic_container != -1
            || !producer.parameters.is_empty()
            || producer.declaring_type != md.declaring_type
            || !same(t, m.info(producer.return_type as u32)?)
            || m.result_mask(producer) != 3
            || m.pair_size(producer.return_type) != Some(16)
        {
            return None;
        }
        for (s, _) in marks {
            if calls.next() != Some(s.i) {
                return None;
            }
            dirty(m, &g.steps[s.i])?;
            ops.insert(s.i, RecordOp::Skip);
        }
        if calls.next() != Some(borrow.i) || calls.next().is_some() {
            return None;
        }
        if ops.keys().copied().chain([factory, borrow.i]).any(|i| {
            g.steps[i]
                .outputs
                .iter()
                .any(|&(r, out)| r != MEM && !(i == factory && r < 2) && g.uses[out as usize] != 0)
        }) {
            return None;
        }
        let caller = m.md.methods.get(id)?;
        let params = m.params(caller);
        let mut constants = crate::fold::Constants::default();
        for step in &g.steps[block.ops.start..borrow.i] {
            if matches!(step.ins.mnemonic.as_str(), "movn" | "movz" | "movi")
                && let Some(&(r, _)) = step.outputs.first()
            {
                constants.fold(step, r);
            }
        }
        let mut cleared = 0;
        let mut barrier = marks.iter();
        let mut read = false;
        let mut pair = false;
        for (i, addr) in sites {
            let s = &g.steps[i];
            let (width, count) = layout(&s.ins)?;
            let mnemonic = s.ins.mnemonic.as_str();
            let op = if i < factory {
                if !matches!(mnemonic, "str" | "stp")
                    || (0..count).any(|n| constants.stored_bits(s, n) != Some(0))
                {
                    return None;
                }
                let first = cleared == 0;
                clear(&mut cleared, addr - base, width * count as i64, bytes)?;
                if first {
                    RecordOp::Statement(format!("{local} = default;"))
                } else {
                    RecordOp::Skip
                }
            } else if i > borrow.i {
                if read
                    || mnemonic != "ldr"
                    || width != 8
                    || s.ins.operands[0] != "x0"
                    || s.read(MEM)? != call.written(MEM)?
                    || s.written(0)? != g.steps[block.ops.end - 1].read(0)?
                    || g.uses[s.written(0)? as usize] != 1
                {
                    return None;
                }
                let getter = accessor(
                    m,
                    producer.return_type,
                    addr - at,
                    m.info(caller.return_type as u32)?,
                )?;
                read = true;
                RecordOp::Read(format!("{place}.{getter}()"))
            } else if mnemonic == "stp" && width == 8 && addr == *at && !pair {
                if s.read(MEM)? != create.written(MEM)?
                    || !s.ins.operands[0].starts_with('x')
                    || !s.ins.operands[1].starts_with('x')
                {
                    return None;
                }
                for n in 0..2 {
                    let out = create.written(n)?;
                    if s.read(reg(&s.ins.operands[n as usize])?)? != out
                        || g.uses[out as usize] != 1
                    {
                        return None;
                    }
                }
                let (mark, dst) = barrier.next()?;
                if addr != *dst || s.written(MEM)? != g.steps[mark.i].read(MEM)? {
                    return None;
                }
                pair = true;
                RecordOp::Skip
            } else if mnemonic == "str" && pair {
                let (field, name) = field(m, fields, addr - base, width)?;
                let input = |view| {
                    let root = boxing::origin(
                        g,
                        Site {
                            i,
                            block: borrow.block,
                            n: 0,
                        },
                        view,
                    )?;
                    let (_, label, idx) = params.iter().find(|(r, _, _)| *r < 8 && *r == root)?;
                    same(field, m.info(*idx as u32)?).then(|| label.clone())
                };
                let value = if width == 8
                    && s.ins.operands[0].starts_with('x')
                    && crate::infer::reference(m, field)
                {
                    let (mark, dst) = barrier.next()?;
                    if addr != *dst || s.written(MEM)? != g.steps[mark.i].read(MEM)? {
                        return None;
                    }
                    input(b'x')?
                } else if width == 4 && field.kind == 8 && s.ins.operands[0].starts_with('w') {
                    match constants.stored_bits(s, 0) {
                        Some(bits) => (bits as i32).to_string(),
                        None => input(b'w')?,
                    }
                } else {
                    return None;
                };
                RecordOp::Statement(format!("{local}.{name} = {value};"))
            } else {
                return None;
            };
            ops.insert(i, op);
        }
        if !pair || !read || barrier.next().is_some() || cleared != (u128::MAX >> (128 - bytes)) {
            return None;
        }
        ops.insert(
            factory,
            RecordOp::Statement(format!(
                "{place} = {}.{}();",
                m.ty(producer.return_type),
                ident(&producer.name)
            )),
        );
        ops.insert(
            borrow.i,
            RecordOp::Statement(format!(
                "{place}.{}<{}>(ref {local});",
                ident(&md.name),
                m.ty(ty)
            )),
        );
        p.silent.extend(self.addresses.keys().copied());
        p.typed.insert(p.locals, ty);
        p.locals += 1;
        p.record = Some(ops);
        Some(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn zero_initialization_needs_a_complete_cover_and_no_overlapping_bytes() {
        let mut covered = 0;
        for (off, len) in [(32, 32), (64, 32), (0, 16), (16, 16)] {
            assert_eq!(clear(&mut covered, off, len, 128), Some(()));
        }
        assert_ne!(covered, u128::MAX);
        for (off, len) in [(-1, 16), (96, 33), (80, 32), (112, 0), (i64::MAX, 16)] {
            assert_eq!(clear(&mut covered, off, len, 128), None);
        }
        assert_eq!(clear(&mut covered, 96, 32, 128), Some(()));
        assert_eq!(covered, u128::MAX);
    }

    #[test]
    fn getter_must_reproduce_one_exact_x0_load() {
        let mut code = [0xf9400400u32, 0xd65f03c0]
            .into_iter()
            .flat_map(u32::to_le_bytes)
            .collect::<Vec<_>>();
        assert!(trivial_load(&code, 8));
        for off in [-8, 0, 7, 16, 32776] {
            assert!(!trivial_load(&code, off));
        }
        for word in [0xf9400401u32, 0xf9400420, 0xb9400800, 0xf9000400] {
            code[..4].copy_from_slice(&word.to_le_bytes());
            assert!(!trivial_load(&code, 8));
        }
        code[..4].copy_from_slice(&0xf9400400u32.to_le_bytes());
        code[4..].copy_from_slice(&0xd503201fu32.to_le_bytes());
        assert!(!trivial_load(&code, 8));
    }

    #[test]
    fn record_borrow_requires_live_fixed_method_info_and_matching_owned_ref_parameter() {
        use crate::metadata::{GenericContainer, GenericParameter};
        let mut elf = crate::native::tests::example();
        elf[0x480..0x48b].copy_from_slice(b"Example.dll");
        for (off, value) in [
            (0x640, 0xffff_ffff_0000_0000u64),
            (0x670, 0x680),
            (0x688, 0x8011_0000),
            (0x698, 0x0001_0000),
            (0x6a0, 0),
            (0x6a8, 0x201e_0000),
        ] {
            elf[off..off + 8].copy_from_slice(&value.to_le_bytes());
        }
        let data = crate::input::Inputs {
            elf,
            metadata: crate::metadata::tests::fixture(31, 4),
        };
        let mut m = Model::load(&data).unwrap();
        let d = &mut m.md.types[0];
        d.bitfield = 1;
        d.generic_container = -1;
        d.byval_type = 0;
        let f = &mut m.md.methods[0];
        f.flags = 6;
        f.generic_container = 0;
        f.return_type = 1;
        f.parameters.truncate(1);
        f.parameters[0].type_index = 2;
        m.md.generic_containers = vec![GenericContainer {
            owner: 0,
            is_method: true,
            parameter_start: 0,
            parameter_count: 1,
        }];
        m.md.generic_parameters = vec![GenericParameter {
            owner: 0,
            name: "T".into(),
            constraint_start: 0,
            constraint_count: 0,
            number: 0,
            flags: 0,
        }];
        let code = [0xf9400062u32, 0xaa1f03e2, 0xd65f03c0]
            .into_iter()
            .flat_map(u32::to_le_bytes)
            .collect::<Vec<_>>();
        let g = Graph::build(0x1000, &code, |_| 0, 1).unwrap();
        let mut facts = crate::usage::Facts::default();
        let hidden = g.steps[0].written(2).unwrap();
        facts.specs.insert(hidden, 0);
        let valid =
            |m: &Model<'_>, facts: &crate::usage::Facts, n| record_type(m, facts, &g.steps[..n], 0);
        assert_eq!(valid(&m, &facts, 1), None); // Mutable usage
        facts.fixed_specs.insert(hidden);
        assert_eq!(valid(&m, &facts, 1), Some(0));
        assert_eq!(valid(&m, &facts, 2), None); // X2 clobbered
        m.md.generic_parameters[0].owner = 1;
        assert_eq!(valid(&m, &facts, 1), None);
        m.md.generic_parameters[0].owner = 0;
        m.md.methods[0].parameters[0].type_index = 0;
        assert_eq!(valid(&m, &facts, 1), None);
    }
}
