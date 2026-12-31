//! Recover an address-taken List<T>.Enumerator as one mutable local.
//! The explicit method definitions, closed MethodSpecs and private frame
//! accesses must agree. No synthetic type index is needed for Enumerator<T>.
use super::*;
use crate::graph::{MEM, Reg};
use std::collections::HashSet;

pub(crate) struct Enumeration {
    pub list: i32,
    pub element: i32,
    pub create: usize,
    pub create_block: usize,
    pub dispose_block: usize,
    pub dispose: usize,
    pub next: usize,
    pub link: i64,
    pub spec: u32,
    pub current: Id,
    pub read: usize,
    pub receiver: [usize; 2],
    pub hidden: HashSet<usize>,
}

#[derive(Clone, Copy)]
struct Call {
    block: usize,
    index: usize,
    owner: u32,
    argument: u64,
    result: i32,
    spec: u32,
}

fn address(s: &Step, sp: Id) -> Option<i64> {
    (s.ins.word & 0xffc0_03e0 == 0x9100_03e0 && s.read(SP) == Some(sp))
        .then_some(i64::from(s.ins.word >> 10 & 4095))
}
fn local(g: &Graph, call: Call, r: Reg, sp: Id) -> Option<(usize, i64)> {
    let start = g.blocks[call.block].ops.start;
    let i = (start..call.index)
        .rev()
        .take(8)
        .find(|&i| g.steps[i].written(r).is_some())?;
    let s = &g.steps[i];
    let v = s.written(r)?;
    if r == 8 {
        // The managed call mask omits the ABI's indirect return address.
        if g.uses[v as usize] != 0
            || g.steps[i + 1..call.index]
                .iter()
                .any(|s| s.ins.flow != Flow::Next || s.ins.op == Op::Opaque)
        {
            return None;
        }
    } else if g.steps[call.index].read(r) != Some(v) || g.uses[v as usize] != 1 {
        return None;
    }
    Some((i, address(s, sp)?))
}

// Check the CLR declaration and the unboxed storage independently of
// the codegen registration, which can omit closed nested TypeInfo rows.
fn element(m: &Model<'_>, list: i32, create: Call, next: Call, dispose: Call) -> Option<i32> {
    let owner = m.md.types.get(create.owner as usize)?;
    let ty = m.info(list as u32)?;
    let ret = m.info(create.result as u32)?;
    let d = m.md.types.get(next.owner as usize)?;
    let image = *m.image_of_type.get(create.owner as usize)?;
    if owner.name != "List`1"
        || owner.namespace != "System.Collections.Generic"
        || !matches!(
            m.md.images.get(image)?.name.as_str(),
            "mscorlib.dll" | "System.Private.CoreLib.dll"
        )
        || ty.definition != Some(create.owner)
        || ty.kind != 0x15
        || ty.by_ref
        || m.native.class_arguments(ty, 1)?.as_slice() != [create.argument]
        || ret.by_ref
        || ret.kind != 0x15
        || ret.definition != Some(next.owner)
        || next.owner != dispose.owner
        || next.argument != create.argument
        || dispose.argument != create.argument
        || d.name != "Enumerator"
        || m.info(d.declaring_type as u32)?.definition != Some(create.owner)
        || d.flags & 0x18 != 8
        || d.bitfield & 3 != 1
        || d.field_count != 4
        || m.info(next.result as u32)?.kind != 2
        || m.info(dispose.result as u32)?.kind != 1
        || crate::layout::pack(d)? != 8
    {
        return None;
    }
    let [arg] = *crate::layout::arguments(m, ty, owner)?.as_slice() else {
        return None;
    };
    let info = m.info(arg as u32)?;
    if !reference(m, info) || !crate::layout::closed_element(m, info) {
        return None;
    }
    for (i, (name, kind)) in [
        ("_list", 0x15),
        ("_index", 8),
        ("_version", 8),
        ("_current", 0x13),
    ]
    .into_iter()
    .enumerate()
    {
        let f = m.md.fields.get(d.field_start as usize + i)?;
        let t = m.info(f.type_index as u32)?;
        if f.name != name
            || t.kind != kind
            || t.by_ref
            || t.attributes & 0x50 != 0
            || i == 0 && t.definition != Some(create.owner)
            || m.native
                .field_offset(next.owner, i as u32)
                .is_some_and(|x| x != 0 && x != [16, 24, 28, 32][i])
        {
            return None;
        }
        if i == 3 {
            let v = m.md.generic_parameters.get(t.data as usize)?;
            if v.owner as i32 != d.generic_container || v.number != 0 {
                return None;
            }
        }
    }
    Some(arg)
}

fn fixed_call(
    g: &Graph,
    m: &Model<'_>,
    facts: &Facts,
    b: usize,
    i: usize,
    mid: usize,
) -> Option<Call> {
    let f = &m.md.methods[mid];
    if f.flags & 0x10 != 0
        || f.generic_container != -1
        || !f.parameters.is_empty()
        || m.info(f.return_type as u32)?.by_ref
    {
        return None;
    }
    let prior = &g.steps[g.blocks[b].ops.start..i];
    let hidden = Analysis::local_definition(prior, 1)?;
    if !facts.fixed_specs.contains(&hidden) {
        return None;
    }
    let spec = *facts.specs.get(&hidden)?;
    if m.native.method_spec(spec)? as usize != mid {
        return None;
    }
    let [argument] = *m.native.owner_arguments(spec, 1)?.as_slice() else {
        return None;
    };
    Some(Call {
        block: b,
        index: i,
        owner: f.declaring_type,
        argument,
        result: f.return_type,
        spec,
    })
}

fn occupies(start: i64, bytes: i64, from: i64, to: i64) -> bool {
    start < to && start + bytes > from
}
fn cover(mask: u32, offset: i64, len: i64) -> Option<u32> {
    if !(0..24).contains(&offset) || !matches!(len, 8 | 16) || offset + len > 24 || offset % 8 != 0
    {
        return None;
    }
    let bits = ((1 << len) - 1) << offset;
    (bits & mask == 0).then_some(mask | bits)
}

fn read_current(g: &Graph, create: Call, next: Call, dispose: Call) -> Option<usize> {
    let c = &g.blocks[create.block];
    let h = &g.blocks[next.block];
    let [exit, body] = h.edges.as_slice() else {
        return None;
    };
    if c.edges != [h.start]
        || create.block + 1 != next.block
        || dispose.block <= next.block
        || g.blocks[dispose.block].start != *exit
        || h.preds.iter().any(|&p| p < create.block)
        || !h.preds.contains(&create.block)
    {
        return None;
    }
    let b = g.blocks.get(next.block + 1)?;
    if b.preds != [next.block] || b.start != *body {
        return None;
    }
    let call = &g.steps[next.index];
    let s = &g.steps[h.ops.end - 1];
    let value = call.written(0)?;
    if next.index + 1 >= h.ops.end
        || g.steps[next.index + 1..h.ops.end - 1]
            .iter()
            .any(|op| op.ins.word & 0x7fff_ffe0 != 0x2a00_03e0 || op.read(0) != Some(value))
        || s.ins.word & 0xfff8_001f != 0x3600_0000
        || s.read(0) != Some(value)
    {
        return None;
    }
    // Loads unrelated to the enumerator may be scheduled before Current.
    // Leave them at their original PCs. Only the first SP read qualifies,
    // and the memory version must still be the one produced by MoveNext.
    let memory = call.written(MEM)?;
    for i in b.ops.clone() {
        let load = &g.steps[i];
        // A scheduled ADRP materializes a page without touching memory.
        // It remains in the output before the load of Current.
        if load.ins.word & 0x9f00_0000 == 0x9000_0000 {
            continue;
        }
        if load.ins.op != Op::Load
            || load.ins.flow != Flow::Next
            || load.read(MEM) != Some(memory)
            || load.written(MEM).is_some()
        {
            return None;
        }
        if load.read(SP).is_some() {
            return (load.ins.word & 0xffc0_03e0 == 0xf940_03e0).then_some(i);
        }
    }
    None
}

// Test dominance on the real graph, not on the order of instructions.
// The clearing block may precede a class-initialization diamond.
fn bypasses(g: &Graph, start: usize, required: usize, targets: &[usize]) -> bool {
    let mut seen = vec![false; g.blocks.len()];
    let mut queue = vec![start];
    while let Some(i) = queue.pop() {
        if i == required || seen[i] {
            continue;
        }
        if targets.contains(&i) {
            return true;
        }
        seen[i] = true;
        queue.extend(
            g.blocks[i]
                .edges
                .iter()
                .filter_map(|pc| g.index.get(pc).copied()),
        );
    }
    false
}
impl Analysis {
    pub(super) fn enumeration(
        &self,
        g: &Graph,
        m: &Model<'_>,
        facts: &Facts,
    ) -> Option<Box<Enumeration>> {
        if facts.fixed_specs.len() < 3 || g.steps.len() > 4096 {
            return None;
        }
        let mut sites = [None; 3];
        for (b, block) in g.blocks.iter().enumerate() {
            for i in block.ops.clone() {
                let Flow::Call(target) = g.steps[i].ins.flow else {
                    continue;
                };
                let Some(mid) = m.unique(target) else {
                    continue;
                };
                let k = match m.md.methods[mid].name.as_ref() {
                    "GetEnumerator" => 0,
                    "MoveNext" => 1,
                    "Dispose" => 2,
                    _ => continue,
                };
                let site = fixed_call(g, m, facts, b, i, mid)?;
                if sites[k].replace(site).is_some() {
                    return None;
                }
            }
        }
        let [Some(create), Some(next), Some(dispose)] = sites else {
            return None;
        };
        let list = self.ty(g.steps[create.index].read(0)?)?;
        let ty = element(m, list, create, next, dispose)?;
        promote(g, list, ty, create, next, dispose)
    }
}

fn promote(
    g: &Graph,
    list: i32,
    ty: i32,
    create: Call,
    next: Call,
    dispose: Call,
) -> Option<Box<Enumeration>> {
    let read = read_current(g, create, next, dispose)?;
    let live = [next.block, dispose.block];
    if bypasses(g, 0, create.block, &live) {
        return None;
    }
    let current = g.steps[read].written((g.steps[read].ins.word & 31) as Reg)?;
    let first = g.steps.first()?;
    if first.ins.word & 0xffc0_03ff != 0xd100_03ff {
        return None;
    }
    let frame = i64::from(first.ins.word >> 10 & 4095);
    let sp = first.written(SP)?;
    let (out, src) = local(g, create, 8, sp)?;
    let (advance, dst) = local(g, next, 0, sp)?;
    let (release, other) = local(g, dispose, 0, sp)?;
    if dst != other
        || dst % 8 != 0
        || src % 8 != 0
        || src + 24 > frame
        || dst + 24 > frame
        || src != dst && occupies(src, 24, dst, dst + 24)
    {
        return None;
    }
    let end = g.blocks[create.block].ops.end;
    let link = end.checked_sub(1)?;
    let store = &g.steps[link];
    if link <= create.index || store.ins.word & 0xffc0_03ff != 0xa900_03ff {
        return None;
    }
    let link_start = store.ins.memory.as_ref()?.offset;
    if link_start < 0
        || (src != dst && src != link_start)
        || link_start + 16 > dst
        || link_start % 8 != 0
    {
        return None;
    }
    let link_reg = ((store.ins.word >> 10) & 31) as Reg;
    let pointer = store.read(link_reg)?;
    let def = (g.blocks[create.block].ops.start..link)
        .rev()
        .find(|&i| g.steps[i].written(link_reg) == Some(pointer))?;
    if g.uses[pointer as usize] != 1 || address(&g.steps[def], sp)? != dst {
        return None;
    }
    let mut hidden = HashSet::from([out, def, link]);
    let mut zeros = 0;
    let mut init = None;
    let mut copied = 0;
    let mut loaded = HashMap::new();
    // Restrict promotion to a single frame with no escaping computed
    // addresses. The link is private cleanup bookkeeping, never read by
    // normal code. A distinct X8 buffer may be reused only after copying.
    for (i, s) in g.steps.iter().enumerate().skip(1) {
        if (create.index + 1..link).contains(&i)
            && (s.ins.flow != Flow::Next
                || s.ins.op == Op::Opaque
                || s.written(MEM).is_some() && s.read(SP).is_none())
        {
            return None;
        }
        if s.read(SP).is_none() {
            continue;
        }
        if s.read(SP) != Some(sp) {
            return None;
        }
        if hidden.contains(&i) || i == advance || i == release {
            continue;
        }
        if s.ins.word & 0xffc0_03ff == 0x9100_03ff && i64::from(s.ins.word >> 10 & 4095) == frame {
            continue;
        }
        let mem = s.ins.memory.as_ref()?;
        if mem.base != "sp" || mem.index.is_some() || mem.writeback || mem.post_index {
            return None;
        }
        let (width, n) = stack::layout(&s.ins)?;
        let bytes = width * n as i64;
        let start = mem.offset;
        if start < 0 || start + bytes > frame {
            return None;
        }
        if i == read {
            if start != dst + 16 {
                return None;
            }
        } else if i < create.index
            && start >= dst
            && start + bytes <= dst + 24
            && matches!(s.ins.mnemonic.as_str(), "str" | "stp")
            && s.ins.operands[..n].iter().all(|op| op == "xzr")
        {
            let b = *init.get_or_insert_with(|| g.blocks.partition_point(|b| b.ops.end <= i));
            if !g.blocks.get(b)?.ops.contains(&i) {
                return None;
            }
            zeros = cover(zeros, start - dst, bytes)?;
            hidden.insert(i);
        } else if src != dst
            && (create.index + 1..link).contains(&i)
            && n == 1
            && matches!(
                (width, s.ins.operands[0].as_bytes().first()),
                (8, Some(b'x')) | (16, Some(b'q'))
            )
        {
            let r = reg(&s.ins.operands[0])?;
            if s.ins.op == Op::Load && s.read(MEM) == g.steps[create.index].written(MEM) {
                let id = s.written(r)?;
                if g.uses[id as usize] != 1 {
                    return None;
                }
                loaded.insert(id, (start - src, width));
            } else if s.ins.op == Op::Store
                && loaded.remove(&s.read(r)?) == Some((start - dst, width))
            {
                copied = cover(copied, start - dst, width)?;
            } else {
                return None;
            }
            hidden.insert(i);
        } else if occupies(start, bytes, link_start, dst + 24)
            || occupies(start, bytes, src, src + 24)
        {
            // Ordinary spills below the cleanup record stay visible.
            // Reject even a partial overlap with any private slot.
            return None;
        }
    }
    // A reset must be on every path to construction. It must never
    // reach MoveNext or Dispose on a back edge without reinitializing.
    let init = init?;
    if bypasses(g, 0, init, &[create.block]) || bypasses(g, init, create.block, &live) {
        return None;
    }
    if zeros != 0xffffff || src != dst && (copied != 0xffffff || !loaded.is_empty()) {
        return None;
    }
    Some(Box::new(Enumeration {
        list,
        element: ty,
        create: create.index,
        create_block: create.block,
        dispose_block: dispose.block,
        dispose: dispose.index,
        next: next.index,
        link: link_start,
        spec: dispose.spec,
        current,
        read,
        receiver: [advance, release],
        hidden,
    }))
}

#[cfg(test)]
mod tests {
    use super::*;
    // The loop header and the disposal path must both use the same
    // address-taken local. The X8 destination is a different 24-byte slot.
    fn candidate(changes: &[(usize, u32)]) -> Option<Box<Enumeration>> {
        scheduled(changes, None)
    }

    fn scheduled(changes: &[(usize, u32)], first: Option<u32>) -> Option<Box<Enumeration>> {
        let mut words = vec![
            0xd10183ffu32,
            0xa9027fff,
            0xf9001bff,
            0xb4000200, // reserve, clear, cbz
            0x910023e8,
            0x94000100,
            0xf9400fe8,
            0x3cc083e0, // X8, call, read X/Q
            0xf9001be8,
            0x910083e8,
            0x3d800be0,
            0xa900a3ff, // write, link
            0x910083e0,
            0x94000200,
            0x36000060, // advance, tbz
            0xf9401be2,
            0x17fffffc, // read Current and loop
            0x910083e0,
            0x94000300,
            0x910183ff,
            0xd65f03c0, // dispose, return
        ];
        for &(index, word) in changes {
            words[index] = word;
        }
        if let Some(op) = first {
            words[3] = 0xb4000220;
            words[14] = 0x36000080;
            words[16] = 0x17fffffb;
            words.insert(15, op);
        }
        let bytes = words
            .into_iter()
            .flat_map(u32::to_le_bytes)
            .collect::<Vec<_>>();
        let g = Graph::build(0x4000, &bytes, |_| 1, 0).unwrap();
        let site = |block, index| Call {
            block,
            index,
            owner: 0,
            argument: 0,
            result: 0,
            spec: 0,
        };
        promote(
            &g,
            0,
            0,
            site(1, 5),
            site(2, 13),
            site(4, 18 + usize::from(first.is_some())),
        )
    }

    #[test]
    fn scheduled_read_does_not_hide_earlier_memory_or_cross_a_store() {
        let e = scheduled(&[], Some(0xf94002e0)).unwrap(); // ldr x0,[x23]
        assert_eq!(e.read, 16);
        assert!(!e.hidden.contains(&15));
        for op in [0xf90002e0, 0xf9400fe2, 0xf9401be2, 0x94000400] {
            assert!(scheduled(&[], Some(op)).is_none(), "{op:x}");
        }
    }

    #[test]
    fn enumerator_copy_must_be_complete_private_and_ordered() {
        let e = candidate(&[]).unwrap();
        assert_eq!(e.read, 15);
        assert_eq!(e.receiver, [12, 17]);
        assert_eq!(e.hidden, HashSet::from([1, 2, 4, 6, 7, 8, 9, 10, 11]));
        for change in [
            (2, 0xd503201f),  // incomplete initialization
            (4, 0x910043e8),  // overlapping buffers
            (6, 0xf9400be8),  // offset mismatch
            (7, 0x3cc083e1),  // another Q register
            (8, 0xd503201f),  // dropped store
            (8, 0xf90013e8),  // overlap
            (9, 0x910043e8),  // link to the wrong local
            (10, 0x3d800fe0), // shifted copy
            (11, 0xa900a3fe), // live value stored with link
        ] {
            assert!(candidate(&[change]).is_none(), "{change:x?}");
        }
    }

    #[test]
    fn enumerator_read_requires_the_success_edge_and_the_correct_address() {
        for change in [
            (3, 0xb4000120),  // enter header without constructing
            (14, 0x37000060), // tbnz
            (14, 0x36080060), // wrong bit
            (15, 0xf94017e2), // not Current
            (15, 0xb94033e2), // narrow load
            (17, 0x910063e0), // dispose a different slot
        ] {
            assert!(candidate(&[change]).is_none(), "{change:x?}");
        }
    }

    #[test]
    fn unrelated_frame_spill_and_page_load_stay_visible() {
        let setup = [
            (4, 0x910083e8),
            (6, 0xd503201f),
            (7, 0xf90003f8),
            (8, 0xf94003f8),
            (10, 0xd503201f),
        ];
        let e = scheduled(&setup, Some(0x90000008)).unwrap();
        assert_eq!(e.read, 16);
        assert!([7, 8, 15].iter().all(|i| !e.hidden.contains(i)));
        for word in [0xf90007f8, 0xf9400bf8, 0xa90063f7, 0xf90013f8] {
            let mut bad = setup;
            bad[2].1 = word;
            assert!(scheduled(&bad, Some(0x90000008)).is_none(), "{word:x}");
        }
    }

    #[test]
    fn enumerator_accepts_a_direct_write_but_no_additional_alias() {
        let mut direct = vec![(4, 0x910083e8)];
        direct.extend([6, 7, 8, 10].map(|i| (i, 0xd503201f)));
        assert!(candidate(&direct).is_some());
        direct.push((7, 0x910083f4)); // add x20,sp,#32
        assert!(candidate(&direct).is_none());
        direct.push((7, 0xf94007f4)); // read cleanup link
        assert!(candidate(&direct).is_none());
    }
}
