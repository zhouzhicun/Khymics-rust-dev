//! Separate codegen units can emit a local copy of a static getter.
//! Its slot address is PC-relative instead of coming through the GOT.
//! Compare the two complete summaries, never the initial value of a field.
use super::*;

fn saved(word: u32) -> Option<u8> {
    let r = ((word >> 10) & 31) as u8;
    (word & !0x7c00 == 0xa9bf03fe && (19..=28).contains(&r)).then_some(r)
}

// One ADRP + ADD immediate pair defines a fixed address in a single register.
fn address(page: &Step, add: &Step, r: u8) -> Option<u64> {
    if page.ins.word & 0x9f00_001f != 0x9000_0000 | u32::from(r)
        || add.ins.word & 0xffc0_03ff != 0x9100_0000 | (u32::from(r) * 33)
        || page.written(r)? != add.read(r)?
    {
        return None;
    }
    crate::helpers::page(page.ins.pc, page.ins.word)?
        .checked_add(u64::from(add.ins.word >> 10 & 4095))
}

// guard::detect checks the branch, helper identity and byte publication.
// Here also tie that publication to the precise slot used by the return.
fn projection(g: &Graph, storage: i64, bss: impl Fn(u64) -> bool) -> Option<(Id, u64)> {
    let [entry, init, join] = g.blocks.as_slice() else {
        return None;
    };
    let [push, page, test, _] = &g.steps[entry.ops.clone()] else {
        return None;
    };
    let [arg, add, call, one, _] = &g.steps[init.ops.clone()] else {
        return None;
    };
    let [base, again, class, area, _, .., pop, ret] = &g.steps[join.ops.clone()] else {
        return None;
    };
    let saved = saved(push.ins.word)?;
    let scratch = |s: &Step| (s.ins.word & 31) < 18;
    if pop.ins.word != 0xa8c103fe | (u32::from(saved) << 10)
        || ret.ins.word != 0xd65f03c0
        || page.ins.word & 0x9f00_001f != 0x9000_0000 | u32::from(saved)
        || test.read(saved)? != page.written(saved)?
        || !scratch(test)
        || !scratch(one)
        || !scratch(base)
        || !scratch(class)
        || !scratch(area)
        || !bss(crate::helpers::page(page.ins.pc, page.ins.word)?
            .checked_add_signed(test.ins.memory.as_ref()?.offset)?)
        || call.read(0)? != add.written(0)?
    {
        return None;
    }
    let slot = address(arg, add, 0)?;
    let r = (base.ins.word & 31) as u8;
    let (klass, source, delta) = pointer(class)?;
    let (_, using, off) = pointer(area)?;
    (address(base, again, r)? == slot
        && source == again.written(r)?
        && delta == 0
        && using == klass
        && off == storage)
        .then_some((klass, slot))
}

fn resolve(m: &Model<'_>, target: u64, caller: u32) -> Option<(usize, usize)> {
    let f = m.native.function_frame(target)?;
    let len = usize::try_from(f.end.checked_sub(target)?).ok()?;
    if f.start != target || f.has_lsda() || !matches!(len, 64 | 68) {
        return None;
    }
    // Only V0 and V1 are common to all HFA sizes. Marking unreturned
    // lanes live would create spurious joins with the call clobbers.
    // result() below separately proves every lane of the concrete HFA.
    let g = Graph::build(target, m.native.bytes_at(target, len)?, |_| 1, 3 << 32).ok()?;
    if g.steps.len() * 4 != len
        || g.steps
            .iter()
            .enumerate()
            .any(|(i, s)| s.ins.pc != target + 4 * i as u64)
    {
        return None;
    }
    let (klass, slot) = projection(&g, statics_offset(m.md.version)?, |addr| {
        m.native.bss_flag(addr)
    })?;
    let facts = crate::usage::analyze(&g, m);
    if facts.class_slots.get(&klass) != Some(&slot)
        || crate::guard::detect(&g, m, &facts, &crate::stack::Plan::default())?.count != 1
    {
        return None;
    }
    let ty = *facts.classes.get(&klass)?;
    let (bits, lanes) = m.hfa(ty)?;
    if !matches!(bits, 32 | 64) || !(2..=4).contains(&lanes) {
        return None;
    }
    let [_, _, _, area, values, more @ .., _, _] = &g.steps[g.blocks[2].ops.clone()] else {
        return None;
    };
    let offset = result(values, more, pointer(area)?.0, bits, lanes)?;
    let (owner, prop, _, _) =
        Analysis::static_projection(m, ty, slot, offset, i64::from(bits / 8), caller)?;
    let index = u32::try_from(m.md.properties.get(prop)?.get).ok()?;
    Some((
        m.typedef(owner).method_start.checked_add(index)? as usize,
        prop,
    ))
}

impl Analysis {
    pub(crate) fn bind_static_accessors(&mut self, g: &Graph, m: &Model<'_>, method: usize) {
        let mut proofs = HashMap::new();
        for s in &g.steps {
            let Flow::Call(t) = s.ins.flow else { continue };
            // Before argument refinement an unresolved BL reads all eight
            // SIMD candidates. Reject other calls and unrelated frame setups
            // without growing the cache or consulting the exception index.
            if s.read(crate::graph::V0 + 7).is_some()
                && let Some(word) = m.native.bytes_at(t, 4)
                && saved(u32::from_le_bytes(word.try_into().unwrap())).is_some()
                && !self.calls.contains_key(&s.ins.pc)
                && !self.specialized.contains_key(&s.ins.pc)
                && m.unregistered(t)
                && let Some((mid, prop)) = *proofs
                    .entry(t)
                    .or_insert_with(|| resolve(m, t, m.md.methods[method].declaring_type))
            {
                self.calls.insert(s.ins.pc, mid);
                self.static_accessors.insert(s.ins.pc, prop);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn graph(words: &[u32]) -> Graph {
        let bytes = words
            .iter()
            .copied()
            .flat_map(u32::to_le_bytes)
            .collect::<Vec<_>>();
        Graph::build(0x1000, &bytes, |_| 1, 3 << 32).unwrap()
    }

    // Save X21 and LR, publish 0x1100, reload it using X10, then
    // project the value at offset 16. Addresses are deliberately synthetic.
    const WORDS: [u32; 17] = [
        0xa9bf57fe, 0x90000015, 0x394002a9, 0x350000c9, 0x90000000, 0x91040000, 0x94000100,
        0x52800029, 0x390002a9, 0x9000000a, 0x9104014a, 0xf940014b, 0xf940596c, 0x2d420580,
        0xbd401982, 0xa8c157fe, 0xd65f03c0,
    ];

    #[test]
    fn local_copy_requires_a_balanced_frame_and_the_same_published_slot() {
        let g = graph(&WORDS);
        assert_eq!(
            projection(&g, 176, |v| v == 0x1000),
            Some((g.steps[11].written(11).unwrap(), 0x1100))
        );
        assert!(projection(&g, 184, |_| true).is_none());
        assert!(projection(&g, 176, |_| false).is_none());
        for (i, w) in [
            (0, 0xa9bf53fe),  // wrong saved register
            (1, 0x90000016),  // wrong flag page
            (4, 0xb0000000),  // different slot page
            (5, 0x91042000),  // adjacent slot
            (9, 0x90000013),  // clobber a callee-saved register
            (10, 0x9104012a), // read an unrelated register
            (11, 0xf940054b), // extra dereference offset
            (12, 0xf940594c), // wrong class pointer
            (15, 0xa8c257fe), // wrong frame size
        ] {
            let mut words = WORDS;
            words[i] = w;
            assert_eq!(projection(&graph(&words), 176, |_| true), None, "word {i}");
        }
    }

    #[test]
    fn local_copy_has_exact_return_width_and_lane_count() {
        for (bits, lanes, pair, tail) in [
            (32, 2, 0x2d420580, None),
            (32, 3, 0x2d420580, Some(0xbd401982)),
            (32, 4, 0x2d420580, Some(0x2d430d82)),
            (64, 2, 0x6d410580, None),
            (64, 3, 0x6d410580, Some(0xfd401182)),
            (64, 4, 0x6d410580, Some(0x6d420d82)),
        ] {
            let mut words = WORDS.to_vec();
            words[13] = pair;
            if let Some(w) = tail {
                words[14] = w;
            } else {
                words.remove(14);
            }
            let g = graph(&words);
            let base = g.steps[12].written(12).unwrap();
            let more = &g.steps[14..g.steps.len() - 2];
            let check = |id, bits, lanes| result(&g.steps[13], more, id, bits, lanes);
            assert_eq!(check(base, bits, lanes), Some(16));
            assert_eq!(check(base, 96 - bits, lanes), None);
            assert_eq!(check(base, bits, if lanes == 2 { 3 } else { 2 }), None);
            assert_eq!(check(base + 1, bits, lanes), None);
        }
    }
}
