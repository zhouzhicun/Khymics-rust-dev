//! A missing concrete entry is not a method. A verified abstract declaration
//! can still describe a runtime virtual call through that exact slot.
use super::*;
use crate::graph::MEM;

// The native type record for OBJECT and STRING uses a primitive kind.
// Its data word is usable as a TypeDef only after round-tripping through
// the definition's own by-value registration.
fn intrinsic(m: &Model<'_>, t: TypeInfo, slot: u32) -> Option<usize> {
    let class = u32::try_from(t.data).ok()?;
    let d = m.md.types.get(class as usize)?;
    let own = m.info(d.byval_type as u32)?;
    if own.kind != t.kind
        || own.data != t.data
        || own.by_ref
        || d.bitfield & 1 != 0
        || d.generic_container != -1
        || d.flags & 0x20 != 0
        || slot >= d.vtable_count
    {
        return None;
    }
    let token = *m
        .md
        .vtable_methods
        .get(d.vtable_start.checked_add(slot)? as usize)?;
    if token >> 29 != 3 || (m.md.version > 24 && token & 1 == 0) {
        return None;
    }
    let mid = ((token & 0x1fff_ffff) >> u32::from(m.md.version > 24)) as usize;
    let f = m.md.methods.get(mid)?;
    (f.declaring_type == class
        && u32::from(f.slot) == slot
        && f.flags & 0x457 == 0x46
        && indirect::register_call(m, f))
    .then_some(mid)
}

pub(super) fn declaration(m: &Model<'_>, ty: i32, slot: u32) -> Option<usize> {
    declaration_for(m, ty, slot, None)
}

// The current receiver of an open generic class has exactly the caller's
// type arguments. Restrict this proof to an abstract declaration on that
// class with reference-only inputs and a reference or void result. A VAR
// or an unknown value type could change the native calling convention.
fn declaration_for(
    m: &Model<'_>,
    mut ty: i32,
    slot: u32,
    receiver_owner: Option<u32>,
) -> Option<usize> {
    if slot >= u32::from(u16::MAX) {
        return None;
    }
    let mut inherited = None;
    for depth in 0..16 {
        let t = m.info(ty as u32)?;
        if depth == 0 && !t.by_ref && matches!(t.kind, 0xe | 0x1c) {
            return intrinsic(m, t, slot);
        }
        let class = t.definition?;
        let d = m.md.types.get(class as usize)?;
        if t.kind != 0x12
            || t.by_ref
            || d.flags & 0x20 != 0
            || d.bitfield & 1 != 0
            || slot >= d.vtable_count
        {
            return None;
        }
        let token = *m
            .md
            .vtable_methods
            .get(d.vtable_start.checked_add(slot)? as usize)?;
        let generic = d.generic_container != -1;
        if generic {
            let c = m.md.generic_containers.get(d.generic_container as usize)?;
            if depth != 0
                || receiver_owner != Some(class)
                || d.byval_type != ty
                || c.is_method
                || c.owner != class
                || c.parameter_count == 0
                || token != 1
            {
                return None;
            }
        }
        if inherited.is_some_and(|word| word != token) {
            return None;
        }
        // Follow an inherited abstract slot only through abstract classes
        // carrying the same marked Invalid token. A local declaration or a
        // different entry ends the search, even if its signature is unusable.
        let mid =
            if token == 1 && matches!(m.md.version, 27 | 29 | 31 | 39) && d.flags & 0x180 == 0x80 {
                let start = d.method_start as usize;
                let end = start.checked_add(d.method_count as usize)?;
                let mut possible =
                    m.md.methods
                        .get(start..end)?
                        .iter()
                        .enumerate()
                        .filter(|(_, f)| u32::from(f.slot) == slot);
                let Some((ordinal, f)) = possible.next() else {
                    if generic {
                        return None;
                    }
                    inherited = Some(token);
                    ty = d.parent_type;
                    continue;
                };
                if possible.next().is_some() || f.flags & 0x470 != 0x440 {
                    return None;
                }
                // Slot uniqueness does not imply that a C# call using
                // dynamic arguments selects the same overload.
                if generic {
                    let name = crate::model::ident(&f.name);
                    if m.md.methods[start..end]
                        .iter()
                        .enumerate()
                        .any(|(i, other)| {
                            i != ordinal
                                && other.parameters.len() == f.parameters.len()
                                && crate::model::ident(&other.name) == name
                        })
                    {
                        return None;
                    }
                }
                start + ordinal
            } else if token >> 29 == 3 && (m.md.version == 24 || token & 1 != 0) {
                let mid = Analysis::virtual_method(m, ty, slot)?;
                if m.md.methods.get(mid)?.declaring_type != class {
                    // Require a matching entry at each ancestor. A different
                    // token or a conflicting local override stops the proof.
                    let start = d.method_start as usize;
                    let end = start.checked_add(d.method_count as usize)?;
                    if m.md
                        .methods
                        .get(start..end)?
                        .iter()
                        .any(|f| u32::from(f.slot) == slot)
                    {
                        return None;
                    }
                    inherited = Some(token);
                    ty = d.parent_type;
                    continue;
                }
                mid
            } else {
                return None;
            };
        let f = m.md.methods.get(mid)?;
        if generic {
            let ret = m.info(f.return_type as u32)?;
            if !(reference(m, ret) || ret.kind == 1 && !ret.by_ref)
                || f.parameters
                    .iter()
                    .any(|p| !m.info(p.type_index as u32).is_some_and(|t| reference(m, t)))
            {
                return None;
            }
        }
        return (f.declaring_type == class && indirect::register_call(m, f)).then_some(mid);
    }
    None
}

// A local spill between the receiver's class load and a dispatch read
// changes MEM, not the managed object or its metadata. Follow only the
// exact version chain back to a full pointer load. Prove that every store
// uses the call's SP and lies entirely inside its allocated frame.
pub(super) fn private_read(
    prior: &[Step],
    call: &Step,
    id: Id,
    sp: impl Fn() -> Option<i64>,
) -> bool {
    let Some(mut mem) = call.read(MEM) else {
        return false;
    };
    let mut stable = true;
    for p in prior.iter().rev() {
        if p.outputs.iter().any(|&(_, out)| out == id) {
            return p.ins.op == Op::Load
                && p.read(MEM) == Some(mem)
                && p.ins
                    .memory
                    .as_ref()
                    .is_some_and(|q| !q.writeback && !q.post_index && q.index.is_none());
        }
        stable &= p.written(SP).is_none();
        if let Some(next) = p.written(MEM) {
            let Some(q) = p.ins.memory.as_ref() else {
                return false;
            };
            let Some((bytes, count)) = stack::layout(&p.ins) else {
                return false;
            };
            let Some(before) = p.read(MEM) else {
                return false;
            };
            if !stable
                || next != mem
                || !matches!(p.ins.mnemonic.as_str(), "str" | "stur" | "stp")
                || q.base != "sp"
                || q.index.is_some()
                || q.writeback
                || q.post_index
                || q.offset < 0
                || p.read(SP).is_none()
                || sp()
                    .and_then(|sp| sp.checked_add(q.offset))
                    .and_then(|base| base.checked_add(bytes * count as i64))
                    .is_none_or(|end| end > 0)
            {
                return false;
            }
            mem = before;
        }
    }
    false
}

// A type test may branch many times before the class pointer is
// used for dispatch. A direct, full-width SSA definition feeding the
// vtable pair dominates that use. Retain the original class read and
// require the same memory version on every path to the call.
fn earlier_class(earlier: &[Step], call: &Step, class: Id) -> bool {
    let Some(memory) = call.read(MEM) else {
        return false;
    };
    earlier.iter().rev().any(|p| {
        p.ins.word & 0xffff_fc00 == 0xf940_0000
            && p.written((p.ins.word & 31) as u8) == Some(class)
            && p.read(MEM) == Some(memory)
    })
}

// Some compilers load the slot through the *other* input of an
// exact class comparison. Only the equality edge proves that alias.
// The caller must still verify both slot words in the destination.
fn equal_class(g: &Graph, block: &crate::graph::Block, class: Id) -> Option<Id> {
    let [pred] = *block.preds.as_slice() else {
        return None;
    };
    let parent = g.blocks.get(pred)?;
    let [taken, fall] = *parent.edges.as_slice() else {
        return None;
    };
    let [.., cmp, branch] = &g.steps[parent.ops.clone()] else {
        return None;
    };
    let equal_edge = match branch.ins.mnemonic.as_str() {
        "b.eq" => taken,
        "b.ne" => fall,
        _ => return None,
    };
    if parent.ops.end > block.ops.start
        || taken == fall
        || equal_edge != block.start
        || cmp.ins.word & 0xffe0_fc1f != 0xeb00_001f
    {
        return None;
    }
    let a = op_id(cmp, 0)?;
    let b = op_id(cmp, 1)?;
    match (a == class, b == class) {
        (true, false) => Some(b),
        (false, true) => Some(a),
        _ => None,
    }
}

impl Analysis {
    pub(super) fn rebind_virtuals(
        &mut self,
        g: &Graph,
        m: &Model<'_>,
        method: usize,
        facts: &Facts,
    ) {
        let Some(l) = layout(m.md.version) else {
            return;
        };
        let mut candidates = Vec::new();
        for block in &g.blocks {
            for i in block.ops.clone() {
                let s = &g.steps[i];
                if s.ins.flow != Flow::CallIndirect
                    || s.ins.mnemonic != "blr"
                    || self.calls.contains_key(&s.ins.pc)
                {
                    continue;
                }
                let Some(target) = op_id(s, 0) else { continue };
                let Some(&load) = self.loads.get(&target) else {
                    continue;
                };
                let Some(rx) = s.read(0).map(|v| self.root(v)) else {
                    continue;
                };
                let Some(off) = load.offset.checked_sub(l.vtable) else {
                    continue;
                };
                let Ok(slot) = u32::try_from(off / 16) else {
                    continue;
                };
                if off < 0 || off % 16 != 0 || load.index.is_some() {
                    continue;
                }
                let is_class = |id| {
                    self.loads.get(&id).is_some_and(|base| {
                        base.offset == 0 && base.index.is_none() && base.root == rx
                    })
                };
                let class = if is_class(load.root) {
                    load.root
                } else if let Some(alias) =
                    equal_class(g, block, load.root).filter(|&id| is_class(id))
                {
                    alias
                } else {
                    continue;
                };
                candidates.push((
                    s,
                    load,
                    slot,
                    rx,
                    class,
                    &g.steps[block.ops.start.max(i.saturating_sub(24))..i],
                    &g.steps[i.saturating_sub(96)..block.ops.start.max(i.saturating_sub(24))],
                ));
            }
        }
        // Restrict the extra work to previously unresolved paired virtual
        // reads. New return types can unlock the next call in a chain.
        let seed = candidates.first().and_then(|c| {
            if !candidates.iter().all(|d| d.3 == c.3 && d.1.root == d.4) {
                return None;
            }
            self.loop_seed(g, m, c.3, candidates.len())
        });
        let frames = std::cell::OnceCell::new();
        for _ in 0..8 {
            let mut tentative = Vec::new();
            let expected = candidates.len();
            let before = self.calls.len();
            candidates.retain(|&(s, load, slot, rx, class, prior, earlier)| {
                let Some(ty) = self.ty(rx).or_else(|| seed.map(|p| p.ty)) else {
                    return true;
                };
                let caller = &m.md.methods[method];
                let owner = (rx == 0 && caller.flags & 16 == 0).then_some(caller.declaring_type);
                let Some(mid) = declaration_for(m, ty, slot, owner) else {
                    return false;
                };
                // A live X0 result contradicts a void managed declaration.
                // Do not invent a value for its normal or phi consumers.
                if m.return_mask(mid) == 0
                    && s.written(0).is_some_and(|out| g.uses[out as usize] != 0)
                {
                    return false;
                }
                let mask = m.param_mask(&m.md.methods[mid]);
                let hidden = (mask & 255).count_ones() as u8;
                let Some(info) = s.read(hidden) else {
                    return false;
                };
                let Some(target) = op_id(s, 0) else {
                    return false;
                };
                let read = |id| {
                    private_read(prior, s, id, || {
                        frames
                            .get_or_init(|| stack::indirect_frames(g))
                            .get(&s.ins.pc)
                            .map(|x| x.0)
                    })
                };
                if hidden < 8
                    && (mask & 255) == (1u128 << hidden) - 1
                    && reg(&s.ins.operands[0]).is_some_and(|r| r > hidden)
                    && read(target)
                    && read(self.root(info))
                    && (read(class)
                        || earlier_class(earlier, s, class)
                            && s.inputs
                                .iter()
                                .fold(0u128, |bits, &(r, _)| bits | crate::graph::bit(r))
                                & mask
                                == mask)
                {
                    if seed.is_some() {
                        if let Some(pair) = self.checked_pair(s, load, hidden) {
                            tentative.push((s.ins.pc, pair, mid));
                        }
                    } else if self.confirm_pair(s, load, hidden) {
                        self.calls.insert(s.ins.pc, mid);
                    }
                }
                false
            });
            // An unverified call could overwrite the stack copy that
            // seeds the next iteration. Accept this cycle all or nothing.
            if let Some(p) = seed
                && tentative.len() == expected
            {
                self.reference_spills.insert(p.reload, p.source);
                for (pc, pair, mid) in tentative {
                    if self.root(pair.0) == pair.0 {
                        self.dispatch_reads.insert(pc, pair);
                    }
                    self.calls.insert(pc, mid);
                }
            }
            if self.calls.len() == before {
                break;
            }
            self.solve(g, m, method, facts);
            if candidates.is_empty() {
                break;
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::input::Inputs;

    fn input() -> Inputs {
        let mut elf = crate::native::tests::example();
        elf[0x480..0x48b].copy_from_slice(b"Example.dll");
        let mut put =
            |off: usize, value: u64| elf[off..off + 8].copy_from_slice(&value.to_le_bytes());
        put(0x550, 2);
        put(0x558, 0x700);
        put(0x560, 2);
        put(0x568, 0x710);
        put(0x700, 0x8a0);
        put(0x708, 0x8c0);
        put(0x710, 0x8e0);
        put(0x718, 0x8f0);
        put(0x680, 0);
        put(0x688, 0x120000);
        put(0x690, 1);
        put(0x698, 0x120000);
        put(0x6a0, 0);
        put(0x6a8, 0x1c0000);
        put(0x6b0, 0);
        put(0x6b8, 0x80000);
        Inputs {
            elf,
            metadata: crate::metadata::tests::fixture(31, 4),
        }
    }

    fn hierarchy(input: &Inputs) -> Model<'_> {
        let mut m = Model::load(input).unwrap();
        let base = &mut m.md.types[0];
        base.byval_type = 0;
        base.flags = 0x80;
        base.bitfield = 0;
        base.generic_container = -1;
        base.parent_type = -1;
        base.method_start = 0;
        base.method_count = 1;
        base.vtable_start = 0;
        base.vtable_count = 1;
        let mut derived = base.clone();
        derived.byval_type = 1;
        derived.parent_type = 0;
        derived.method_count = 0;
        derived.vtable_start = 1;
        m.md.types.push(derived);
        let f = &mut m.md.methods[0];
        f.slot = 0;
        f.flags = 0x440;
        f.declaring_type = 0;
        f.generic_container = -1;
        f.return_type = 3;
        f.parameters.clear();
        m.md.vtable_methods = vec![1, 1];
        m
    }

    #[test]
    fn loop_receiver_requires_every_call_and_the_same_private_slot() {
        let data = input();
        let m = hierarchy(&data);
        // The first adjacent pair is valid even in the negative tests.
        // A single conflicting edge invalidates both provisional bindings.
        let check = |store: u32, change: u32, pair: u32, reload: u32| {
            let words = [
                0xd10083ffu32,
                0xaa0003f3,
                store, // sub sp,... ; mov x19,x0 ; str
                0xf9400269,
                0xaa1303e0,
                0xa9538528,
                0xd63f0100, // x9=class; x0=x19; pair; blr
                change,
                0xf9400269,
                0xaa1303e0,
                pair,
                0xd63f0100,
                reload,
                0x35fffec0, // cbnz w0, -40
                0x910083ff,
                0xd65f03c0,
            ];
            let bytes = words
                .into_iter()
                .flat_map(u32::to_le_bytes)
                .collect::<Vec<_>>();
            let g = Graph::build(0x1000, &bytes, |_| 0, 1).unwrap();
            let a = Analysis::new(&g, &m, 0, &Facts::default());
            (a.calls.len(), a.dispatch_reads.len())
        };
        const SAVE: u32 = 0xf90007f3;
        const LOAD: u32 = 0xf94007f3;
        const PAIR: u32 = 0xa9538528;
        const NOP: u32 = 0xd503201f;
        assert_eq!(check(SAVE, NOP, PAIR, LOAD), (2, 2));
        assert_eq!(check(SAVE, 0xb90013e1, PAIR, LOAD), (2, 2)); // disjoint write
        for (store, change, pair, reload) in [
            (NOP, NOP, PAIR, LOAD),
            (0xf90007f4, NOP, PAIR, LOAD),  // wrong source
            (SAVE, 0xb9000fe1, PAIR, LOAD), // partial overwrite
            (SAVE, 0x910023e5, PAIR, LOAD), // address escapes
            (SAVE, 0x94000030, PAIR, LOAD), // unknown outgoing stack
            (SAVE, 0xd63f0180, PAIR, LOAD), // unverified branch-and-link
            (SAVE, NOP, 0xa9538928, LOAD),  // MethodInfo register mismatch
            (SAVE, NOP, 0xa9548528, LOAD),  // undeclared slot
            (SAVE, NOP, PAIR, 0xf9400bf3),  // other frame word
            (SAVE, NOP, PAIR, 0xb9400bf3),  // truncation
        ] {
            assert_eq!(
                check(store, change, pair, reload),
                (0, 0),
                "{store:x} {change:x} {pair:x} {reload:x}"
            );
        }
    }

    #[test]
    fn generic_abstract_reference_uses_the_original_receiver_only() {
        let input = input();
        let mut m = hierarchy(&input);
        m.md.types[0].generic_container = 0;
        m.md.generic_containers = vec![crate::metadata::GenericContainer {
            owner: 0,
            is_method: false,
            parameter_start: 0,
            parameter_count: 1,
        }];
        m.md.methods[0].return_type = 2;
        let test = |m: &Model<'_>| declaration_for(m, 0, 0, Some(0));
        assert_eq!(test(&m), Some(0));
        assert_eq!(declaration_for(&m, 0, 0, None), None);
        assert_eq!(declaration_for(&m, 0, 0, Some(1)), None);
        assert_eq!(declaration_for(&m, 1, 0, Some(1)), None);
        m.md.methods[0].return_type = 3; // value signature
        assert_eq!(test(&m), None);
        m.md.methods[0].return_type = 2;
        m.md.vtable_methods[0] = 0x60000001;
        assert_eq!(test(&m), None);
        m.md.vtable_methods[0] = 1;
        m.md.generic_containers[0].is_method = true;
        assert_eq!(test(&m), None);
        m.md.generic_containers[0].is_method = false;
        m.md.methods.push(m.md.methods[0].clone());
        m.md.types[0].method_count = 2;
        assert_eq!(test(&m), None);
        // A different slot can collide at C# overload resolution.
        m.md.methods[1].slot = 1;
        m.md.methods[1].flags = 0x46;
        assert_eq!(test(&m), None);
        m.md.methods[1].name.to_mut().push('_');
        assert_eq!(test(&m), Some(0));
    }

    #[test]
    fn delegate_store_requires_a_typed_nonoverlapping_field() {
        let mut input = input();
        input.elf[0x8a0..0x8a4].copy_from_slice(&48u32.to_le_bytes());
        let mut m = hierarchy(&input);
        m.md.types[0].field_count = 1;
        m.md.types[0].field_start = 0;
        m.md.fields[0].type_index = 3;
        let code = [0xb9003279u32, 0xd65f03c0]
            .into_iter()
            .flat_map(u32::to_le_bytes)
            .collect::<Vec<_>>();
        let g = Graph::build(0x1000, &code, |_| 0, 0).unwrap();
        let mut a = Analysis {
            tags: vec![Tag::Unknown; g.uses.len()],
            ..Default::default()
        };
        let allowed = |a: &Analysis, off| {
            a.separate_store(&m, Origin::plain(1).plus(off).unwrap(), &g.steps[0])
                .is_some()
        };
        assert!(!allowed(&a, 40));
        a.tags[19] = Tag::Value(0);
        assert!(allowed(&a, 40));
        assert!(allowed(&a, 52));
        for off in [41, 48, 51] {
            assert!(!allowed(&a, off));
        }
    }

    #[test]
    fn inherited_abstract_slot_requires_an_unbroken_missing_entry_chain() {
        let input = input();
        let mut m = hierarchy(&input);
        assert_eq!(declaration(&m, 0, 0), Some(0));
        assert_eq!(declaration(&m, 1, 0), Some(0));
        assert_eq!(declaration(&m, 1, 1), None);
        for word in [0, 2, 0xc0000001, 0x60000000] {
            m.md.vtable_methods[1] = word;
            assert_eq!(declaration(&m, 1, 0), None);
        }
        m.md.vtable_methods[1] = 1;
        m.md.types[1].parent_type = 1;
        assert_eq!(declaration(&m, 1, 0), None);
        m.md.types[1].parent_type = 0;
        m.md.types[0].generic_container = 0;
        assert_eq!(declaration(&m, 1, 0), None);
        m.md.types[0].generic_container = -1;
        m.md.types[0].flags |= 0x20;
        assert_eq!(declaration(&m, 1, 0), None);
        m.md.types[0].flags = 0x80;
        m.md.methods[0].flags = 0x40;
        assert_eq!(declaration(&m, 1, 0), None);
    }

    #[test]
    fn a_local_slot_blocks_inherited_lookup_even_when_unusable() {
        let input = input();
        let mut m = hierarchy(&input);
        let mut local = m.md.methods[0].clone();
        local.declaring_type = 1;
        local.flags = 0x40;
        m.md.types[1].method_start = 1;
        m.md.types[1].method_count = 1;
        m.md.methods.push(local);
        assert_eq!(declaration(&m, 1, 0), None);
        m.md.methods[1].flags = 0x440;
        assert_eq!(declaration(&m, 1, 0), Some(1));
        m.md.methods.push(m.md.methods[1].clone());
        m.md.types[1].method_count = 2;
        assert_eq!(declaration(&m, 1, 0), None);
    }

    #[test]
    fn inherited_slot_still_requires_a_same_receiver_pair_and_memory_version() {
        let input = input();
        let m = hierarchy(&input);
        let bind = |base: u32, pair: u32, between: u32| {
            let bytes = [base, pair, between, 0xd63f0100, 0xd65f03c0]
                .into_iter()
                .flat_map(u32::to_le_bytes)
                .collect::<Vec<_>>();
            let g = Graph::build(0x1000, &bytes, |_| 0, 1).unwrap();
            let mut a = Analysis {
                tags: vec![Tag::Unknown; g.uses.len()],
                ..Default::default()
            };
            a.tags[0] = Tag::Value(1);
            a.track(&g);
            a.rebind_virtuals(&g, &m, 0, &Facts::default());
            a.calls.get(&0x100c).copied()
        };
        // ldr x9,[x0] ; ldp x8,x1,[x9,#312] ; nop ; blr x8
        assert_eq!(bind(0xf9400009, 0xa9538528, 0xd503201f), Some(0));
        assert_eq!(bind(0xf9400049, 0xa9538528, 0xd503201f), None);
        assert_eq!(bind(0xf9400009, 0xa9538928, 0xd503201f), None);
        assert_eq!(bind(0xf9400009, 0xa9538528, 0xf900013f), None);
    }

    #[test]
    fn guarded_class_use_tracks_exact_comparison_and_memory_version() {
        let data = input();
        let m = hierarchy(&data);
        let bind = |head: u32, cmp: u32, branch: u32, skip: u32, prior: u32, pair: u32| {
            // Load the class from x0. Compare it with x10, then load the
            // vtable pair through x9 (original) or x10 (equal edge only).
            let bytes = [
                head, 0xf9400009, cmp, branch, skip, prior, pair, 0xd63f0100, 0xd65f03c0,
            ]
            .into_iter()
            .flat_map(u32::to_le_bytes)
            .collect::<Vec<_>>();
            let g = Graph::build(0x1000, &bytes, |_| 0, 1).unwrap();
            let mut a = Analysis {
                tags: vec![Tag::Unknown; g.uses.len()],
                ..Default::default()
            };
            a.tags[0] = Tag::Value(1);
            a.track(&g);
            a.rebind_virtuals(&g, &m, 0, &Facts::default());
            a.calls.get(&0x101c).copied()
        };
        let (nop, ret, cmp, eq, ne, same, alias) = (
            0xd503201f, 0xd65f03c0, 0xeb0a013f, 0x54000040, 0x54000041, 0xa9538528, 0xa9538548,
        );
        assert_eq!(bind(nop, cmp, eq, ret, nop, same), Some(0));
        assert_eq!(bind(nop, cmp, ne, ret, nop, same), Some(0));
        assert_eq!(bind(nop, cmp, eq, ret, nop, alias), Some(0));
        assert_eq!(bind(nop, 0xeb09015f, eq, ret, nop, alias), Some(0));
        assert_eq!(bind(nop, cmp, ne, ret, nop, alias), None);
        assert_eq!(bind(nop, cmp, eq, nop, nop, alias), None); // bypass
        assert_eq!(bind(nop, 0x6b0a013f, eq, ret, nop, alias), None); // low word only
        assert_eq!(bind(nop, cmp | 0x400, eq, ret, nop, alias), None); // shifted
        for pair in [same, alias] {
            assert_eq!(bind(nop, cmp, eq, ret, 0xf900013f, pair), None); // store
            assert_eq!(bind(nop, cmp, eq, ret, 0xaa0203e0, pair), None); // different receiver
            assert_eq!(bind(nop, cmp, eq, ret, nop, pair + 0x400), None); // wrong info register
        }
        // B.NE selects the other block; the equality path falls through.
        assert_eq!(bind(nop, cmp, 0x540000a1, nop, nop, alias), Some(0));
    }

    #[test]
    fn virtual_pair_can_cross_only_in_frame_stores() {
        let input = input();
        let m = hierarchy(&input);
        let bind = |store: u32, next: u32| {
            // class = [x0]; {target, info} = [class+312]; blr target
            let bytes = [
                0xd10083ff, 0xf9400009, store, 0xa9538528, next, 0xd63f0100, 0xd65f03c0,
            ]
            .into_iter()
            .flat_map(u32::to_le_bytes)
            .collect::<Vec<_>>();
            let g = Graph::build(0x1000, &bytes, |_| 0, 1).unwrap();
            let mut a = Analysis {
                tags: vec![Tag::Unknown; g.uses.len()],
                ..Default::default()
            };
            a.tags[0] = Tag::Value(1);
            a.track(&g);
            a.rebind_virtuals(&g, &m, 0, &Facts::default());
            a.calls.get(&0x1014).copied()
        };
        let local = 0xf9000fff; // str xzr,[sp,#24], ends at entry SP
        assert_eq!(bind(0xa9007fff, local), Some(0)); // stp xzr,xzr,[sp]
        for word in [
            0xf90013ff, // caller's stack
            0xa901ffff, // second lane outside frame
            0xf900013f, // class write
            0xf900001f, // receiver write
            0xf81f83ff, // negative displacement
            0x94000080, // intervening call
            0xd10043ff, // changed SP
        ] {
            assert_eq!(bind(local, word), None, "{word:x}");
        }
    }

    #[test]
    fn inherited_concrete_entry_must_match_all_the_way_to_its_owner() {
        let input = input();
        let mut m = hierarchy(&input);
        m.md.types[0].flags = 0;
        m.md.types[1].flags = 0;
        m.md.methods[0].flags = 0x46;
        m.md.vtable_methods = vec![0x6000_0001; 2];
        assert_eq!(declaration(&m, 1, 0), Some(0));
        m.md.vtable_methods[0] = 1;
        assert_eq!(declaration(&m, 1, 0), None);
        m.md.vtable_methods[0] = 0x6000_0001;
        m.md.types[1].method_count = 1;
        assert_eq!(declaration(&m, 1, 0), None);
    }

    #[test]
    fn an_intrinsic_reference_requires_the_matching_byval_registration() {
        let input = input();
        let mut m = hierarchy(&input);
        m.md.types[0].flags = 0;
        m.md.methods[0].flags = 0x46;
        m.md.vtable_methods[0] = 0x60000001;
        assert_eq!(declaration(&m, 2, 0), None);
        m.md.types[0].byval_type = 2;
        assert_eq!(declaration(&m, 2, 0), Some(0));
        m.md.vtable_methods[0] = 0x60000003;
        assert_eq!(declaration(&m, 2, 0), None);
    }

    #[test]
    fn tail_receiver_can_be_the_result_of_a_prior_abstract_call() {
        let input = input();
        let mut m = hierarchy(&input);
        m.md.methods[0].return_type = 1;
        let check = |first, second, expected| {
            // Save LR, call slot 0, use the returned object to dispatch
            // slot 0 again as a tail call after restoring the entry LR.
            let bytes = [
                0xa9bf7bfdu32,
                0xf9400009,
                first,
                0xd63f0100,
                0xf9400009,
                second,
                0xa8c17bfd,
                0xd61f0100,
            ]
            .into_iter()
            .flat_map(u32::to_le_bytes)
            .collect::<Vec<_>>();
            let g = Graph::build(0x1000, &bytes, |_| 0, 1).unwrap();
            let a = Analysis::new(&g, &m, 0, &Facts::default());
            assert_eq!(
                a.calls.get(&0x101c).copied(),
                expected,
                "{:?}\n{}",
                a.calls,
                g.dump()
            );
        };
        let good = 0xa9538528; // ldp x8,x1,[x9,#312]
        let bad = 0xa9538928; // MethodInfo in x2 instead of x1
        check(good, good, Some(0));
        check(bad, good, None);
        check(good, bad, None);
    }

    #[test]
    fn tail_binding_requires_a_private_pair_and_the_entry_link() {
        let input = input();
        let m = hierarchy(&input);
        let check = |words: &[u32], expected: bool| {
            let bytes = words
                .iter()
                .copied()
                .flat_map(u32::to_le_bytes)
                .collect::<Vec<_>>();
            let mut g = Graph::build(0x1000, &bytes, |_| 0, 1).unwrap();
            let mut a = Analysis {
                tags: vec![Tag::Unknown; g.uses.len()],
                ..Default::default()
            };
            a.tags[0] = Tag::Value(1);
            a.track(&g);
            let facts = Facts::default();
            a.bind_calls(&g, &m, &facts, 0);
            let pc = g.steps.last().unwrap().ins.pc;
            assert_eq!(
                a.calls.get(&pc).copied(),
                expected.then_some(0),
                "{}",
                g.dump()
            );
            g.refine_arguments(1, |s| a.calls.get(&s.ins.pc).map(|_| (1, 1)));
            let br = g.steps.last().unwrap();
            assert!(br.read(8).is_some());
            assert_eq!(br.read(0).is_some(), expected);
            assert_eq!(br.inputs.len(), 1 + usize::from(expected));
            if expected {
                let reads = a.consumed_dispatch(&g, &facts);
                assert!(reads.contains(&br.read(8).unwrap()));
            }
        };
        let base = 0xf9400009; // ldr x9,[x0]
        let pair = 0xa9538528; // ldp x8,x1,[x9,#312]
        let br = 0xd61f0100;
        let save = 0xa9bf7bfd;
        let restore = 0xa8c17bfd;
        check(&[base, pair, br], true);
        let scratch = 0xa953a928; // ldp x8, x10, [x9,#312]
        let copy = 0xaa0a03e1; // mov x1,x10
        check(&[base, scratch, copy, br], true);
        check(&[base, scratch, 0x2a0a03e1, br], false); // mov w1,w10
        check(&[base, scratch, copy, 0xf900013f, br], false); // stale pair
        check(&[base, scratch, copy, 0xaa0a03e5, br], false); // shared scratch

        check(&[save, base, pair, restore, br], true);
        check(&[base, 0xa9538928, br], false); // wrong MethodInfo register
        check(&[base, pair, 0xf900013f, br], false); // intervening store
        check(&[base, pair, 0xaa0403fe, br], false); // foreign return link
        check(&[base, pair, 0xaa0803e5, br], false); // target escapes
        check(&[save, base, pair, br], false); // frame still live
        check(&[save, base, pair, 0xa8c173fd, br], false); // restores X28, not LR
        check(&[0xf9400049, pair, br], false);
    }

    #[test]
    fn virtual_type_from_a_checked_cast_only_applies_on_its_success_edge() {
        let input = input();
        let check = |code: &[u32], pass: bool| {
            let bytes = code
                .iter()
                .flat_map(|w| w.to_le_bytes())
                .collect::<Vec<_>>();
            let mut m = hierarchy(&input);
            m.md.types[0].declaring_type = -1;
            m.md.types[0].flags = 1;
            m.md.methods[0].flags = 0x46;
            m.md.vtable_methods[0] = 0x6000_0001;
            let fail = 0x1000 + bytes.len() as u64 - 4;
            m.helpers.insert(
                fail + 0x400,
                crate::helpers::Helper::new(
                    "il2cpp_codegen_raise_invalid_cast_exception",
                    2,
                    false,
                ),
            );
            let g = Graph::build_with_islands(
                0x1000,
                &bytes,
                |_| 3u128,
                1,
                |pc| pc == fail + 0x400,
                |_| None,
            )
            .unwrap();
            let mut a = Analysis {
                tags: vec![Tag::Unknown; g.uses.len()],
                ..Default::default()
            };
            a.tags[0] = Tag::Value(2);
            a.tags[1] = Tag::Class(0);
            a.track(&g);
            a.bind_checked_virtuals(&g, &m);
            let pc = fail - 8;
            assert_eq!(a.calls.get(&pc).copied(), pass.then_some(0), "{code:x?}");
            assert_eq!(a.ty(0), Some(2));
        };
        // klass == T. Only that edge permits using T's vtable as the target.
        let exact = [
            0xf9400008, 0xeb01011f, 0x54000081, 0xa9538428, 0xd63f0100, 0xd65f03c0, 0x94000100,
        ];
        check(&exact, true);
        for (i, w) in [
            (0, 0xf9400048),
            (1, 0x6b01011f),
            (2, 0x54000080),
            (3, 0xa9538828),
            (6, 0x94000104),
        ] {
            let mut bad = exact;
            bad[i] = w;
            check(&bad, false);
        }
        // The immediate successor is private, but the call in its
        // continuation can also be reached without checking the cast.
        let mut join = [
            0xd503201f, 0xf9400008, 0xeb01011f, 0x540000c1, 0x14000001, 0xf9400009, 0xa9538528,
            0xd63f0100, 0xd65f03c0, 0x94000100,
        ];
        check(&join, true);
        join[0] = 0xb40000a3; // cbz x3, reload
        check(&join, false);
        // The class, method pointer and hidden argument must all be
        // private reads of the same memory state.
        join[0] = 0xd503201f;
        join[4] = 0xf9000085; // store before class reload
        check(&join, true);
        join[5] = 0xf9000085;
        join[6] = 0xa9538508; // reuse pre-store class
        check(&join, false);
        // klass.depth >= T.depth && klass.hierarchy[T.depth-1] == T
        let depth = [
            0xd503201f, 0xf9400008, 0x3944c10a, 0x3944c029, 0x6b09015f, 0x54000123, 0xf940650a,
            0x8b090d49, 0xf85f8129, 0xeb01013f, 0x54000081, 0xa9538508, 0xd63f0100, 0xd65f03c0,
            0x94000100,
        ];
        check(&depth, true);
        let mut test = depth;
        test[14] = 0xd65f03c0; // ordinary return, no InvalidCastException
        check(&test, true);
        for (i, w) in [
            (0, 0xb4000163),  // alternate path into success
            (1, 0xf9400048),  // different receiver
            (5, 0x54000122),  // reversed depth branch
            (6, 0xf940610a),  // wrong hierarchy
            (9, 0xeb02013f),  // different class
            (10, 0x54000080), // equality is failure
            (11, 0xa9538428), // using expected instead of runtime class
        ] {
            let mut bad = test;
            bad[i] = w;
            check(&bad, false);
        }
        for (i, w) in [
            (0, 0xb4000163), // path bypasses the cast
            (2, 0x3944bd0a),
            (5, 0x54000122),
            (6, 0xf940610a),
            (7, 0x8b090949),
            (8, 0xf85f0129),
            (9, 0xeb02013f),
            (11, 0xa9538428),
        ] {
            let mut bad = depth;
            bad[i] = w;
            check(&bad, false);
        }
    }

    #[test]
    fn isinst_merge_requires_private_failure_and_true_null_input() {
        let input = input();
        // CBZ x0 -> join, TypeInfo -> x20, save receiver in x19, ISINST,
        // CBZ x0 -> fail, RET. The join returns null or the tested value.
        let words = [
            0xb4000100u32,
            0x90000008,
            0xaa0003f3,
            0xf9400108,
            0xf9400114,
            0xaa1403e1,
            0x94000100,
            0xb4000060,
            0xaa1503fe, // restore LR before RET
            0xd65f03c0,
            0xaa1303e0,
            0xaa1403e1,
            0x94000200,
        ];
        let check = |seq: &[u32], fixed: bool, receiver: i32| {
            let data = seq.iter().flat_map(|w| w.to_le_bytes()).collect::<Vec<_>>();
            let mut m = hierarchy(&input);
            let fail = 0x1800 + data.len() as u64 - 4;
            m.helpers.insert(
                0x1418,
                crate::helpers::Helper::new("il2cpp_codegen_isinst", 2, true),
            );
            m.helpers.insert(
                fail,
                crate::helpers::Helper::new(
                    "il2cpp_codegen_raise_invalid_cast_exception",
                    2,
                    false,
                ),
            );
            let g = Graph::build_with_islands(0x1000, &data, |_| 3, 1, |pc| pc == fail, |_| None)
                .unwrap();
            let mut a = Analysis {
                tags: vec![Tag::Unknown; g.uses.len()],
                ..Default::default()
            };
            let mut facts = Facts::default();
            let class = g.steps[4].written(20).unwrap();
            a.tags[0] = Tag::Value(receiver);
            a.tags[class as usize] = Tag::Class(0);
            facts.classes.insert(class, 0);
            facts.class_slots.insert(class, 0x2000);
            if fixed {
                facts
                    .fixed_slot_addresses
                    .insert(g.steps[3].written(8).unwrap());
            }
            a.track(&g);
            let stack = stack::Plan::new(&g, |_| Some(0));
            let mut plan = lookup::LookupPlan::default();
            let casts = a.project_casts(&g, &m, &facts, &stack, &mut plan, 0);
            assert_eq!(casts.is_empty(), plan.redirect.is_empty());
            casts.contains_key(&0)
        };
        assert!(check(&words, true, 2));
        assert!(!check(&words, false, 2));
        assert!(!check(&words, true, 3));
        for (index, op) in [
            (0, 0x34000100),  // low word only
            (2, 0xaa0103f3),  // different receiver reported to raise
            (5, 0xaa1503e1),  // different type passed to isinst
            (6, 0x94000101),  // unknown helper
            (7, 0xb5000060),  // reversed test
            (10, 0xaa1403e0), // wrong exception object
            (11, 0xaa1303e1), // wrong exception type
        ] {
            let mut bad = words;
            bad[index] = op;
            assert!(!check(&bad, true, 2), "{index}");
        }
        let mut split = words.to_vec();
        split.splice(
            7..9,
            [
                0xaa0003e1, 0xb5000060, 0x14000005, 0xaa1f03e1, 0xaa0103e0, 0xaa1503fe,
            ],
        );
        split[0] = 0xb4000140;
        assert!(check(&split, true, 2));
        split[10] = 0xaa0203e1; // null edge actually contributes another variable
        assert!(!check(&split, true, 2));
    }
    #[test]
    fn checked_return_requires_a_private_non_null_check_and_a_fixed_slot() {
        let input = input();
        let check = |ops: &[u32], sealed: bool, fixed: bool| {
            let data = ops.iter().flat_map(|w| w.to_le_bytes()).collect::<Vec<_>>();
            let mut m = hierarchy(&input);
            m.md.types[0].flags = if sealed { 0x101 } else { 1 };
            m.md.types[0].declaring_type = -1;
            let fail = 0x1000 + data.len() as u64 - 4;
            m.helpers.insert(
                fail + 0x400,
                crate::helpers::Helper::new(
                    "il2cpp_codegen_raise_invalid_cast_exception",
                    2,
                    false,
                ),
            );
            let g = Graph::build_with_islands(
                0x1000,
                &data,
                |_| 3u128,
                1,
                |pc| pc == fail + 0x400,
                |_| None,
            )
            .unwrap();
            let mut a = Analysis {
                tags: vec![Tag::Unknown; g.uses.len()],
                ..Default::default()
            };
            let mut facts = Facts::default();
            let expected = g.steps[3].written(1).unwrap();
            a.tags[expected as usize] = Tag::Class(0);
            facts.classes.insert(expected, 0);
            facts.class_slots.insert(expected, 0x1000);
            if fixed {
                facts
                    .fixed_slot_addresses
                    .insert(g.steps[2].written(8).unwrap());
            }
            a.track(&g);
            let stack = stack::Plan::new(&g, |_| Some(0));
            let mut plan = lookup::LookupPlan::default();
            let casts = a.project_casts(&g, &m, &facts, &stack, &mut plan, 0);
            if casts.is_empty() {
                assert!(plan.redirect.is_empty());
                return false;
            }
            let cast = &casts[&(ops.len() - 2)];
            assert!(matches!(cast.destination, CastDestination::Return));
            assert_eq!(cast.value, 0);
            assert_eq!(cast.ty, 0);
            assert_eq!(plan.redirect.get(&0), g.index.get(&(fail - 4)));
            true
        };
        // cbz x0, return; load target TypeInfo and klass; b.ne failure
        let exact = [
            0xb40000e0, 0x90000008, 0xf9400108, 0xf9400101, 0xf9400008, 0xeb01011f, 0x54000041,
            0xd65f03c0, 0x94000100,
        ];
        assert!(check(&exact, true, true));
        assert!(!check(&exact, false, true)); // equality excludes subtypes
        assert!(!check(&exact, true, false)); // writable slot address
        for (i, w) in [
            (0, 0x340000e0),
            (0, 0xb40000e2),
            (4, 0xf9400048),
            (5, 0xeb02011f),
            (8, 0x94000120),
        ] {
            let mut bad = exact;
            bad[i] = w;
            assert!(!check(&bad, true, true));
        }
        let mut effect = exact.to_vec();
        effect.insert(8, 0xf9000064); // additional store on failure
        assert!(!check(&effect, true, true));
        let mut depth = [
            0xb40001c0, 0x90000008, 0xf9400108, 0xf9400101, 0xf9400008, 0x3944c10a, 0x3944c029,
            0x6b09015f, 0x540000e3, 0xf940650a, 0x8b090d49, 0xf85f8129, 0xeb01013f, 0x54000041,
            0xd65f03c0, 0x94000100,
        ];
        assert!(check(&depth, false, true));
        depth[9] = 0xf940610a;
        assert!(!check(&depth, false, true));
    }

    fn projection(
        words: &[u32],
        sealed: bool,
        boolean: bool,
        valid: bool,
    ) -> Option<CastDestination> {
        let mut input = input();
        if boolean {
            input.elf[0x6ba] = 2;
        }
        let mut m = hierarchy(&input);
        if !boolean {
            m.md.methods[0].return_type = 0;
        }
        m.md.types[0].declaring_type = -1;
        m.md.types[0].flags = if sealed { 0x101 } else { 1 };
        let data = words
            .iter()
            .flat_map(|w| w.to_le_bytes())
            .collect::<Vec<_>>();
        let g = Graph::build(0x1000, &data, |_| 0, 1).unwrap();
        let mut a = Analysis {
            tags: vec![Tag::Unknown; g.uses.len()],
            ..Default::default()
        };
        a.tags[0] = Tag::Value(2);
        let mut facts = Facts::default();
        let id = g.steps.iter().find_map(|s| s.written(8))?;
        a.tags[id as usize] = Tag::Class(0);
        facts.classes.insert(id, 0);
        if valid {
            facts.class_slots.insert(id, 0x1000);
        }
        a.track(&g);
        if words.contains(&0xd63f0200) {
            if !a.bind_nullable_casts(&g, &m, &facts, 0) {
                return None;
            }
            assert_eq!(a.ty(0), Some(2));
            assert_eq!(a.nullable_casts.len(), 1);
            let result = g.blocks.last()?.phis.first()?.id;
            assert_eq!(a.nullable_casts.get(&result), Some(&0));
        }
        let stack = stack::Plan::new(&g, |_| Some(0));
        let mut plan = lookup::LookupPlan::default();
        let mut casts = a.project_casts(&g, &m, &facts, &stack, &mut plan, 0);
        a.project_shared_tests(&g, &m, &facts, &mut plan, 0, &mut casts);
        if !plan.fallthrough.is_empty() {
            assert!(plan.redirect.is_empty());
            assert!(plan.skip.iter().all(|x| !*x));
            assert!(plan.fallthrough[1]); // remove only the redundant null edge
            return casts
                .into_values()
                .find(|v| matches!(v.destination, CastDestination::Hierarchy { .. }))
                .map(|v| v.destination);
        }
        let result = casts.remove(&0)?;
        assert_eq!(plan.redirect.get(&0), Some(&(g.blocks.len() - 1)));
        if let CastDestination::As(phi) = result.destination {
            assert_eq!(a.ty(phi), Some(0));
        }
        Some(result.destination)
    }

    #[test]
    fn shared_hierarchy_retains_the_unrelated_null_path_and_both_comparison_results() {
        // cbz x2,fail; cbz x0,fail; ... b.hs,table; fail: mov x0,xzr; ret;
        // table: ... cmp; csel x0,x0,xzr,eq; b ret
        let seq = [
            0xb4000102, 0xb40000e0, 0xf9400009, 0xf9400028, 0x3944c12b, 0x3944c10a, 0x6b0a017f,
            0x54000062, 0xaa1f03e0, 0xd65f03c0, 0xf9406529, 0x8b0a0d29, 0xf85f8129, 0xeb08013f,
            0x9a9f0000, 0x17fffffa,
        ];
        let check = |words: &[u32]| {
            matches!(
                projection(words, false, false, true),
                Some(CastDestination::Hierarchy {
                    positive: true,
                    selected: Some(_)
                })
            )
        };
        assert!(check(&seq));
        for (i, op) in [
            (1, 0x340000e0),
            (1, 0xb4000100),
            (2, 0xf9400029),
            (4, 0x3944bd2b),
            (7, 0x54000063),
            (8, 0xaa0103e0),
            (10, 0xf9406129),
            (11, 0x8b0b0d29),
            (12, 0xf85f0129),
            (13, 0xeb01013f),
            (14, 0x9a9f0020),
            (14, 0x9a9f1000),
        ] {
            let mut bad = seq;
            bad[i] = op;
            assert!(!check(&bad), "{i}: {op:x}");
        }
        let mut branch = seq[..14].to_vec();
        // b.ne fail; mov w0,#1; b ret
        branch.extend([0x54ffff41, 0x52800020, 0x17fffff9]);
        let test = |words: &[u32]| {
            matches!(
                projection(words, false, true, true),
                Some(CastDestination::Hierarchy {
                    positive: true,
                    selected: None
                })
            )
        };
        assert!(test(&branch));
        for (i, op) in [(14, 0x54ffff40), (14, 0x54ffff61), (15, 0xaa0903e0)] {
            let mut bad = branch.clone();
            bad[i] = op;
            assert!(!test(&bad), "{i}: {op:x}");
        }
        assert!(projection(&branch, false, true, false).is_none());
        assert!(projection(&seq, false, true, true).is_none()); // incompatible method result

        // A B.LO instead of B.HS reverses the test. Success now falls through.
        let mut lower = vec![0xb40001e2, 0xb40001c0];
        lower.extend_from_slice(&seq[2..7]);
        lower.push(0x54000103);
        lower.extend_from_slice(&seq[10..14]);
        lower.extend([0x54000061, 0x52800020, 0x14000002, 0xaa1f03e0, 0xd65f03c0]);
        assert!(matches!(
            projection(&lower, false, true, true),
            Some(CastDestination::Hierarchy {
                positive: false,
                selected: None
            })
        ));
    }

    #[test]
    fn sealed_as_requires_pointer_width_fixed_type_and_true_null() {
        // cbz x0,join; ldr x9,[x0]; ldr x8,[x1]; cmp x9,x8; csel x0,x0,xzr,eq; ret
        let words = [
            0xb40000a0, 0xf9400009, 0xf9400028, 0xeb08013f, 0x9a9f0000, 0xd65f03c0,
        ];
        let check = |seq: &[u32]| {
            matches!(
                projection(seq, true, false, true),
                Some(CastDestination::As(_))
            )
        };
        assert!(check(&words));
        assert!(projection(&words, false, false, true).is_none());
        assert!(projection(&words, true, false, false).is_none());
        for (i, op) in [
            (0, 0x340000a0),
            (0, 0xb50000a0),
            (1, 0xf9400409),
            (1, 0xf9400049),
            (3, 0x6b08013f),
            (4, 0x9a9f1000),
            (4, 0x9a9f0040),
            (4, 0x9a830000),
        ] {
            let mut bad = words;
            bad[i] = op;
            assert!(!check(&bad), "{i} {op:x}");
        }
    }

    #[test]
    fn hierarchy_merge_checks_both_failure_edges_and_field_identity() {
        // Null, too shallow and mismatched table entries must all supply null.
        let words = [
            0xb40001c0, 0xf9400009, 0xf9400028, 0x3944c12b, 0x3944c10a, 0x6b0a017f, 0x54000062,
            0xaa1f03e0, 0x14000006, 0xf9406529, 0x8b0a0d29, 0xf85f8129, 0xeb08013f, 0x9a9f0000,
            0xd65f03c0,
        ];
        let check = |seq: &[u32]| {
            matches!(
                projection(seq, false, false, true),
                Some(CastDestination::As(_))
            )
        };
        assert!(check(&words));
        for (i, op) in [
            (3, 0x3944bd2b),
            (4, 0x3944c12a),
            (6, 0x54000063),
            (7, 0xaa0103e0),
            (7, 0xf9000020),
            (9, 0xf9406129),
            (10, 0x8b0b0d29),
            (11, 0xf85f0129),
            (12, 0xeb01013f),
            (13, 0x9a9f0020),
        ] {
            let mut bad = words;
            bad[i] = op;
            assert!(!check(&bad), "{i} {op:x}");
        }
        // Dispatch consumes the result of this cast, after an interleaved
        // object depth read and an independent metadata slot load.
        let mut scheduled = words;
        scheduled.swap(2, 3);
        let mut dispatch = scheduled.to_vec();
        dispatch.insert(14, 0xd63f0200); // blr x16
        assert!(check(&scheduled));
        assert!(check(&dispatch));
        assert!(projection(&dispatch, false, false, false).is_none());
        for (i, op) in [(2, 0x3944c10b), (3, 0xf9000028), (5, 0x6b0b017f)] {
            let mut bad = scheduled;
            bad[i] = op;
            assert!(!check(&bad), "{i} {op:x}");
        }
        let mut test = words;
        test[0] = 0xb40000e0;
        test[7] = 0x2a1f03e0;
        test[13] = 0x1a9f17e0;
        assert!(matches!(
            projection(&test, false, true, true),
            Some(CastDestination::Is(_))
        ));
        assert!(projection(&test, false, false, true).is_none());
        test[13] = 0x1a9f07e0;
        assert!(projection(&test, false, true, true).is_none());
    }

    #[test]
    fn exact_class_tests_require_private_equal_pointers_and_managed_identity() {
        let data = input();
        let mut m = hierarchy(&data);
        m.md.types[0].declaring_type = -1;
        m.md.types[0].flags = 1;
        // ldr x9,[x0]; ldr x8,[x1]; cmp x9,x8; cset w0,ne; ret
        let seq = [0xf9400009, 0xf9400028, 0xeb08013f, 0x1a9f07e0, 0xd65f03c0];
        let check = |words: [u32; 5], receiver, slot, extra| {
            let code = words
                .iter()
                .flat_map(|w| w.to_le_bytes())
                .collect::<Vec<_>>();
            let mut g = Graph::build(0x1000, &code, |_| 0, 1).unwrap();
            let mut a = Analysis {
                tags: vec![Tag::Unknown; g.uses.len()],
                ..Default::default()
            };
            a.tags[0] = Tag::Value(receiver);
            let mut f = Facts::default();
            let id = g.steps[1].written(8).unwrap();
            a.tags[id as usize] = Tag::Class(0);
            f.classes.insert(id, 0);
            if slot {
                f.class_slots.insert(id, 0x1000);
            }
            if let Some(i) = extra {
                g.uses[i as usize] += 1;
            }
            a.exact_test(&g, &m, &f, &g.steps[..4])
        };
        assert_eq!(check(seq, 2, true, None), Some((0, 0)));
        assert!(check(seq, 3, true, None).is_none());
        assert!(check(seq, 2, false, None).is_none());
        for extra in [66, 67, 68] {
            assert!(check(seq, 2, true, Some(extra)).is_none());
        }
        for (i, w) in [
            (0, 0xf9400409),
            (0, 0xb9400009),
            (1, 0xb9400028),
            (2, 0x6b08013f),
            (2, 0xeb08053f),
            (2, 0xeb07013f),
            (3, 0x1a9f27e0),
            (3, 0x9a9f0040),
        ] {
            let mut bad = seq;
            bad[i] = w;
            assert!(check(bad, 2, true, None).is_none(), "{i} {w:x}");
        }
        for (i, w) in [
            (2, 0xeb09011f),
            (3, 0x1a9f17e0),
            (3, 0x54000040),
            (3, 0x54000041),
            (3, 0x9a9f0000),
        ] {
            let mut good = seq;
            good[i] = w;
            assert_eq!(check(good, 2, true, None), Some((0, 0)), "{i} {w:x}");
        }
    }

    #[test]
    fn exact_merge_requires_consensus_before_retyping_zero_edges() {
        let mut a = Analysis {
            tags: vec![Tag::Unknown; 8],
            ..Default::default()
        };
        a.tags[3] = Tag::Value(0);
        let mut phi = crate::graph::Phi {
            reg: 0,
            id: 5,
            args: vec![(Some(1), 1), (Some(2), 2), (Some(3), 3)],
        };
        assert!(!a.exact_merge(&phi, 1, 0, |_, _| false));
        assert!(!a.exact_merge(&phi, 1, 4, |_, id| id == 2));
        assert_eq!(a.ty(5), None);
        phi.args[1].0 = None;
        assert!(!a.exact_merge(&phi, 1, 0, |_, id| id == 2));
        phi.args[1].0 = Some(2);
        assert!(a.exact_merge(&phi, 1, 0, |_, id| id == 2));
        assert_eq!(a.ty(5), Some(0));
    }
}
