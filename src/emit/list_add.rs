//! Recover a terminal List<T>.Add of a reference. The fast arm writes the
//! same item the slow arm passes to AddWithResize. The public Add method
//! is identified independently by its exact MethodSpec and RGCTX lookup.
use super::*;
use crate::guard::class::pointer;

struct Region {
    receiver: Id,
    item: Id,
    slow: usize,
    fault: usize,
    context: [Id; 4],
}

fn src(s: &Step, n: usize) -> Option<Id> {
    s.read(reg(s.ins.operands.get(n)?)?)
}
fn dst(s: &Step) -> Option<Id> {
    s.written(reg(s.ins.operands.first()?)?)
}
fn base(s: &Step) -> Option<Id> {
    s.read(reg(&s.ins.memory.as_ref()?.base)?)
}
fn increment(s: &Step, v: Id) -> Option<Id> {
    (s.ins.word & 0xffff_fc00 == 0x1100_0400 && src(s, 1)? == v).then(|| dst(s))?
}

// Restrict epilogues to callee-save reloads from the stack. Their full
// encodings (including writeback) must agree across the terminal paths.
fn restores(s: &Step) -> bool {
    s.ins.op == Op::Load
        && s.ins
            .memory
            .as_ref()
            .is_some_and(|m| m.base == "sp" && m.index.is_none())
        && s.outputs.iter().all(|&(r, _)| matches!(r,19..=31|40..=47))
}

fn terminal(g: &Graph, block: usize) -> Option<(&[Step], &Step)> {
    let b = g.blocks.get(block)?;
    let (tail, setup) = g.steps[b.ops.clone()].split_last()?;
    let Flow::Jump(t) = tail.ins.flow else {
        return None;
    };
    (b.edges == [t] && !g.index.contains_key(&t) && setup.len() <= 20).then_some((setup, tail))
}

fn shape(g: &Graph, h: usize) -> Option<Region> {
    let b = g.blocks.get(h)?;
    let bounds = g.blocks.get(h + 1)?;
    let fast = g.blocks.get(h + 2)?;
    let [fault, next] = b.edges[..] else {
        return None;
    };
    let fault = *g.index.get(&fault)?;
    let [resize, room] = bounds.edges[..] else {
        return None;
    };
    let slow = *g.index.get(&resize)?;
    if next != bounds.start
        || room != fast.start
        || slow <= h + 2
        || fault <= h + 2
        || bounds.preds != [h]
        || fast.preds != [h + 1]
        || g.blocks[slow].preds != [h + 1]
        || [b, bounds, fast, &g.blocks[slow], &g.blocks[fault]]
            .iter()
            .any(|blk| blk.switch.is_some() || blk.phis.iter().any(|p| p.reg != MEM))
    {
        return None;
    }
    let [page, got, version, items, spec, inc, store, check] = &g.steps[b.ops.clone()] else {
        return None;
    };
    let (slot, addr, _) = pointer(got)?;
    let (token, via, offset) = pointer(spec)?;
    let (array, receiver, 16) = pointer(items)? else {
        return None;
    };
    let memory = version.read(MEM)?;
    if page.ins.mnemonic != "adrp"
        || addr != dst(page)?
        || via != slot
        || offset != 0
        || version.ins.word & 0xffff_fc00 != 0xb940_1c00
        || base(version)? != receiver
        || store.ins.word & 0xffff_fc00 != 0xb900_1c00
        || base(store)? != receiver
        || src(store, 0)? != increment(inc, dst(version)?)?
        || check.ins.word & 0xff00_0000 != 0xb400_0000
        || src(check, 0)? != array
        || [got, spec, items, store]
            .iter()
            .any(|s| s.read(MEM) != Some(memory))
    {
        return None;
    }
    let [size, length, cmp, branch] = &g.steps[bounds.ops.clone()] else {
        return None;
    };
    let mem = store.written(MEM)?;
    let index = dst(size)?;
    if size.ins.word & 0xffff_fc00 != 0xb980_1800
        || base(size)? != receiver
        || length.ins.word & 0xffff_fc00 != 0xb940_1800
        || base(length)? != array
        || size.read(MEM) != Some(mem)
        || length.read(MEM) != Some(mem)
        || cmp.ins.word & 0xffe0_fc1f != 0x6b00_001f
        || src(cmp, 0)? != index
        || src(cmp, 1)? != dst(length)?
        || branch.ins.word & 0xff00_001f != 0x5400_0002
        || branch.read(FLAGS)? != cmp.written(FLAGS)?
    {
        return None;
    }
    let (prefix, dirty) = terminal(g, h + 2)?;
    let [plus, slot_addr, update, put, rest @ ..] = prefix else {
        return None;
    };
    let item = src(put, 0)?;
    if slot_addr.ins.word & 0xffe0_fc00 != 0x8b00_0c00
        || src(slot_addr, 1)? != array
        || src(slot_addr, 2)? != index
        || update.ins.word & 0xffff_fc00 != 0xb900_1800
        || base(update)? != receiver
        || src(update, 0)? != increment(plus, index)?
        || update.read(MEM)? != mem
        || put.ins.word & 0xffff_fc00 != 0xf802_0c00
        || base(put)? != dst(slot_addr)?
        || put.read(MEM)? != update.written(MEM)?
    {
        return None;
    }
    let cursor = put.written(reg(&put.ins.memory.as_ref()?.base)?)?;
    let mut frame = Vec::new();
    let mut address = None;
    let mut fast_item = false;
    for s in rest {
        match s.ins.word & 0xffe0_ffff {
            0xaa00_03e0 if address.is_none() && src(s, 1)? == cursor => address = Some(dst(s)?),
            0xaa00_03e1 if !fast_item && src(s, 1)? == item => fast_item = true,
            _ if restores(s) => frame.push(s.ins.word),
            _ => return None,
        }
    }
    if dirty.read(0)? != address? || !fast_item {
        return None;
    }
    let (prefix, call) = terminal(g, slow)?;
    let mut expected = frame.into_iter();
    let mut chain = vec![token];
    let mut slow_item = None;
    for s in prefix {
        if restores(s) {
            if expected.next()? != s.ins.word {
                return None;
            }
        } else if s.ins.word & 0xffe0_ffff == 0xaa00_03e1
            && slow_item.is_none()
            && src(s, 1)? == item
        {
            slow_item = Some(dst(s)?);
        } else {
            let (out, root, _) = pointer(s)?;
            if chain.len() > 3 || root != *chain.last()? || s.read(MEM) != Some(mem) {
                return None;
            }
            chain.push(out);
        }
    }
    if expected.next().is_some() || call.read(0)? != receiver || call.read(1)? != slow_item? {
        return None;
    }
    Some(Region {
        receiver,
        item,
        slow,
        fault,
        context: chain.try_into().ok()?,
    })
}

fn reference_element(m: &Model<'_>, element: i32, mut actual: i32) -> Option<String> {
    let t = m.info(element as u32)?;
    if t.by_ref || t.kind != 0x12 {
        return None;
    }
    let def = t.definition?;
    for _ in 0..16 {
        let ty = m.info(actual as u32)?;
        if ty.by_ref || ty.kind != 0x12 {
            return None;
        }
        let owner = ty.definition?;
        let d = m.md.types.get(owner as usize)?;
        if d.bitfield & 1 != 0 {
            return None;
        }
        if owner == def {
            return exact::public_type(d);
        }
        actual = d.parent_type;
    }
    None
}

impl Writer<'_> {
    pub(super) fn list_add(&mut self, h: usize) -> Option<(usize, String)> {
        let g = self.g;
        let m = self.model;
        let r = shape(g, h)?;
        let fast = h + 2;
        let fault = &g.blocks[r.fault];
        let [throw] = &g.steps[fault.ops.clone()] else {
            return None;
        };
        let Flow::Call(trap) = throw.ins.flow else {
            return None;
        };
        let (_, tail) = self.dirty(&g.blocks[fast], g.blocks[fast].ops.end - 1)?;
        if !tail
            || !fault.edges.is_empty()
            || fault.preds.len() < 2
            || m.helpers.get(&trap)?.exception()? != "NullReferenceException"
            || m.info(m.md.methods[self.id].return_type as u32)?.kind != 1
            || [h, h + 1, fast, r.slow, r.fault].iter().any(|i| {
                self.lookup.skip.get(*i) == Some(&true)
                    || self.lookup.redirect.contains_key(i)
                    || self.lookup.fallthrough.get(*i) == Some(&true)
            })
        {
            return None;
        }
        // direct_context already proved the MethodSpec arguments, class
        // context slot and its relationship to the direct target. Require
        // the complete four-ID tuple for this particular tail call.
        let (contexts, rest) = self.analysis.context_reads.as_chunks::<4>();
        if !rest.is_empty() || !contexts.contains(&r.context) {
            return None;
        }
        let ty = self.analysis.ty(r.receiver)?;
        let element = list_clear::list_layout(m, ty)?;
        let name = reference_element(m, element, self.analysis.ty(r.item)?)?;
        let owner = m.info(ty as u32)?.definition?;
        let add = m.md.methods.get(*self.facts.methods.get(&r.context[0])?)?;
        let resize = m.md.methods.get(m.unique(g.blocks[r.slow].edges[0])?)?;
        let [param] = add.parameters.as_slice() else {
            return None;
        };
        let [slow_param] = resize.parameters.as_slice() else {
            return None;
        };
        let formal = m.info(param.type_index as u32)?;
        let var = m.md.generic_parameters.get(formal.data as usize)?;
        if add.declaring_type != owner
            || resize.declaring_type != owner
            || add.name != "Add"
            || add.flags & 0x17 != 6
            || resize.name != "AddWithResize"
            || resize.flags & 0x17 != 1
            || formal.kind != 0x13
            || formal.by_ref
            || var.number != 0
            || var.owner as i32 != m.typedef(owner).generic_container
            || param.type_index != slow_param.type_index
            || [add, resize].iter().any(|f| {
                m.info(f.return_type as u32)
                    .is_none_or(|t| t.by_ref || t.kind != 1)
            })
        {
            return None;
        }
        // Both operands are already materialized on entry. Never
        // duplicate an expression or hoist it from one of the two arms.
        let value = |id: Id| {
            self.values.get(id as usize).filter(|s| {
                s.as_bytes().first().is_some_and(|c| !c.is_ascii_digit())
                    && s.bytes()
                        .all(|c| c.is_ascii_alphanumeric() || matches!(c, b'_' | b'@'))
            })
        };
        let list = value(r.receiver)?;
        let item = value(r.item)?;
        // Dropping the null edge from the header also detaches it from
        // the shared fault block. Keep the barrier's exit as a void return.
        let plan = &mut self.lookup;
        plan.skip.resize(g.blocks.len(), false);
        plan.fallthrough.resize(g.blocks.len(), false);
        plan.fallthrough[h] = true;
        plan.skip[h + 1] = true;
        plan.skip[r.slow] = true;
        plan.redirect.insert(h, fast);
        Some((
            fast,
            format!(
                "((global::System.Collections.Generic.List<{name}>)(object){list}).Add(({name})(object){item});"
            ),
        ))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    // cbz list, fault, then load the token and three List fields. The
    // resize and barrier paths are disjoint tail calls with matching restores.
    const APPEND: [u32; 27] = [
        0xb4000340, 0x90000009, 0xf9400129, 0xb9401c0a, 0xf9400808, 0xf9400129, 0x1100054a,
        0xb9001c0a, 0xb4000248, 0xb980180a, 0xb940190b, 0x6b0b015f, 0x54000102, 0x11000549,
        0x8b0a0d08, 0xb9001809, 0xf8020d13, 0xaa1303e1, 0xaa0803e0, 0x14000100, 0xf9401128,
        0xaa1303e1, 0xf9406108, 0xf9401902, 0x14000200, 0xd503201f, 0xd65f03c0,
    ];
    fn graph(code: &[u32]) -> Graph {
        let bytes = code
            .iter()
            .copied()
            .flat_map(u32::to_le_bytes)
            .collect::<Vec<_>>();
        Graph::build(
            0x4000,
            &bytes,
            |target| if target == 0x444c { 1 } else { 3 },
            0,
        )
        .unwrap()
    }
    #[test]
    fn append_requires_one_item_receiver_version_size_and_slot() {
        let g = graph(&APPEND);
        let r = shape(&g, 1).unwrap();
        assert_eq!(r.item, 19);
        assert_eq!(r.receiver, 0);
        let mut alt = APPEND;
        for i in [16, 17, 21] {
            alt[i] = match i {
                16 => 0xf8020d14,
                _ => 0xaa1403e1,
            };
        }
        assert_eq!(shape(&graph(&alt), 1).unwrap().item, 20);
        for (i, word) in [
            (3, 0xb940180a),  // read size instead of version
            (4, 0xf9400c08),  // unrelated array field
            (5, 0xf9400529),  // wrong token slot
            (6, 0x1100094a),  // version + 2
            (7, 0xb9001c2a),  // different list
            (8, 0xb5000248),  // test reversed
            (9, 0xb9801c0a),  // version as insertion point
            (10, 0xb9401d0b), // not Length
            (11, 0x6b0a017f), // compare reversed
            (12, 0x54000108), // > instead of >=
            (13, 0x11000949), // size + 2
            (14, 0x8b0a0908), // wrong element width
            (15, 0xb9001829), // different size destination
            (16, 0xf8028d13), // one element past end
            (17, 0xaa1503e1), // wrong barrier item
            (18, 0xaa0903e0), // wrong barrier address
            (20, 0xf9401148), // context root changed
            (21, 0xaa1403e1), // different item on slow path
            (22, 0xb9001809), // extra write
        ] {
            let mut w = APPEND;
            w[i] = word;
            assert!(shape(&graph(&w), 1).is_none(), "{i}");
        }
    }
    #[test]
    fn append_rejects_external_entries_and_unpaired_epilogues() {
        for i in [2, 3, 4] {
            let mut g = graph(&APPEND);
            g.blocks[i].preds.push(0);
            assert!(shape(&g, 1).is_none());
        }
        let mut w = APPEND.to_vec();
        w.insert(23, 0xa8c17bfd); // ldp x29,x30,[sp],#16
        w.insert(19, 0xa8c17bfd);
        w[0] += 2 * 32;
        w[8] += 2 * 32;
        w[12] += 32;
        assert!(shape(&graph(&w), 1).is_some());
        w[24] = 0xa8c27bfd;
        assert!(shape(&graph(&w), 1).is_none());
    }
}
