//! An inlined List<T>.Clear changes two adjacent fields under one
//! memory version and, for positive counts, clears the old array prefix.
use super::*;

struct Region {
    receiver: Id,
    target: u64,
    tail: bool,
}

fn recognize(g: &Graph, h: usize, i: usize) -> Option<Region> {
    let b = &g.blocks[h];
    let arm = g.blocks.get(h + 1)?;
    let join = g.blocks.get(h + 2)?;
    if b.ops.end != i + 5
        || b.edges != [join.start, arm.start]
        || arm.preds != [h]
        || !arm.phis.is_empty()
        || arm.switch.is_some()
        || join.phis.iter().any(|p| p.reg != MEM)
    {
        return None;
    }
    let [load, one, two, store, branch] = &g.steps[i..b.ops.end] else {
        return None;
    };
    let w = load.ins.word;
    if w & 0xffc0001f != 0x29400002 {
        return None;
    }
    let base = ((w >> 5) & 31) as Reg;
    let version = ((w >> 10) & 31) as Reg;
    if base == 31 || version == 31 || version == 2 || w >> 15 & 127 != 6 {
        return None;
    }
    let receiver = load.read(base)?;
    let count = load.written(2)?;
    let value = load.written(version)?;
    let (inc, cmp) = if one.ins.word == 0x7100045f {
        (two, one)
    } else {
        (one, two)
    };
    let next = (inc.ins.word & 31) as Reg;
    if next == 31
        || inc.ins.word & 0xfffffc00 != 0x11000400
        || inc.read(version) != Some(value)
        || cmp.ins.word != 0x7100045f
        || cmp.read(2) != Some(count)
        || branch.ins.word & 0xff00001f != 0x5400000b
        || branch.read(FLAGS) != Some(cmp.written(FLAGS)?)
        || store.ins.word != (0x2903001f | (u32::from(next) << 10) | (u32::from(base) << 5))
        || store.read(base) != Some(receiver)
        || store.read(next) != Some(inc.written(next)?)
        || store.read(MEM) != Some(load.read(MEM)?)
        || g.uses[count as usize] != 2
        || [value, inc.written(next)?, cmp.written(FLAGS)?]
            .iter()
            .any(|&id| g.uses[id as usize] != 1)
    {
        return None;
    }
    let (call, setup) = g.steps[arm.ops.clone()].split_last()?;
    let (target, tail) = match call.ins.flow {
        Flow::Call(t)
            if arm.edges == [join.start]
                && join.preds == [h, h + 1]
                && call
                    .outputs
                    .iter()
                    .all(|&(r, id)| r == MEM || g.uses[id as usize] == 0) =>
        {
            (t, false)
        }
        Flow::Jump(t)
            if !g.index.contains_key(&t) && join.preds == [h] && join.edges.is_empty() =>
        {
            (t, true)
        }
        _ => return None,
    };
    if !(3..=13).contains(&setup.len()) || call.read(2) != Some(count) {
        return None;
    }
    // Accept a tail call only when the other edge performs exactly
    // the same frame restoration then returns void. Register setup is
    // otherwise private and may be scheduled in any order.
    let mut args = 0;
    let mut restore = join.ops.start;
    for s in setup {
        let n = match s.ins.word {
            word if word == (0xf9400800 | u32::from(base) << 5)
                && s.read(base) == Some(receiver)
                && s.read(MEM) == Some(store.written(MEM)?) =>
            {
                0
            }
            0x2a1f03e1 | 0xaa1f03e1 => 1,
            0xaa1f03e3 => 3,
            word if tail
                && restore < join.ops.end
                && g.steps[restore].ins.word == word
                && ((s.ins.op == Op::Load
                    && s.ins.memory.as_ref()?.base == "sp"
                    && s.ins.memory.as_ref()?.index.is_none()
                    && s.outputs.iter().all(|&(r, _)| matches!(r,19..=31|40..=47)))
                    || word & 0xffc003ff == 0x910003ff) =>
            {
                restore += 1;
                continue;
            }
            _ => return None,
        };
        let out = s.written(n)?;
        if args & (1 << n) != 0
            || (n != 3 && call.read(n) != Some(out))
            || g.uses[out as usize] != u32::from(n != 3)
        {
            return None;
        }
        args |= 1 << n;
    }
    if args != 11
        || tail && (restore + 1 != join.ops.end || g.steps[restore].ins.word != 0xd65f03c0)
    {
        return None;
    }
    Some(Region {
        receiver,
        target,
        tail,
    })
}

fn array_clear(m: &Model<'_>, target: u64) -> Option<()> {
    let id = m.unique(target)?;
    let f = &m.md.methods[id];
    let d = m.md.types.get(f.declaring_type as usize)?;
    if f.name != "Clear"
        || f.flags & 0x17 != 0x16
        || f.generic_container != -1
        || d.namespace != "System"
        || d.name != "Array"
        || !matches!(m.image(id), "mscorlib.dll" | "System.Private.CoreLib.dll")
        || m.info(f.return_type as u32)?.kind != 1
    {
        return None;
    }
    let [array, offset, count] = f.parameters.as_slice() else {
        return None;
    };
    let a = m.info(array.type_index as u32)?;
    if a.definition != Some(f.declaring_type) || a.by_ref {
        return None;
    }
    for arg in [offset, count] {
        let info = m.info(arg.type_index as u32)?;
        if info.kind != 8 || info.by_ref {
            return None;
        }
    }
    Some(())
}

// Array.Clear is significant even if nobody observes Count. The BCL
// may skip writing a value-only buffer. Require an actual reference in T.
fn contains_reference(m: &Model<'_>, ty: i32, budget: &mut usize) -> Option<bool> {
    *budget = budget.checked_sub(1)?;
    let t = m.info(ty as u32)?;
    if crate::infer::reference(m, t) {
        return Some(true);
    }
    if !matches!(t.kind, 0x11 | 0x15) || t.by_ref {
        return Some(false);
    }
    for f in crate::layout::fields(m, ty)? {
        if !f.is_static && contains_reference(m, f.ty, budget)? {
            return Some(true);
        }
    }
    Some(false)
}

pub(super) fn list_layout(m: &Model<'_>, ty: i32) -> Option<i32> {
    let info = m.info(ty as u32)?;
    let owner = info.definition?;
    let d = m.md.types.get(owner as usize)?;
    if d.name != "List`1"
        || d.namespace != "System.Collections.Generic"
        || info.kind != 0x15
        || info.by_ref
        || !matches!(
            m.md.images
                .get(*m.image_of_type.get(owner as usize)?)?
                .name
                .as_str(),
            "mscorlib.dll" | "System.Private.CoreLib.dll"
        )
        || !crate::layout::closed_element(m, info)
        || d.field_count < 3
        || d.field_count > 32
    {
        return None;
    }
    let [element] = *crate::layout::arguments(m, info, d)?.as_slice() else {
        return None;
    };
    if !contains_reference(m, element, &mut 32)? {
        return None;
    }
    let mut n = 0;
    for i in 0..d.field_count {
        let f = m.md.fields.get(d.field_start.checked_add(i)? as usize)?;
        let t = m.info(f.type_index as u32)?;
        if t.attributes & 0x50 != 0 {
            continue;
        }
        let (name, kind, offset) = [("_items", 0x1d, 16), ("_size", 8, 24), ("_version", 8, 28)][n];
        if f.name != name
            || t.kind != kind
            || t.by_ref
            || m.native
                .field_offset(owner, i)
                .is_some_and(|o| o != 0 && o != offset)
        {
            return None;
        }
        if n == 0 {
            let elem = m.native.type_at(t.data)?;
            let var = m.md.generic_parameters.get(elem.data as usize)?;
            if elem.kind != 0x13
                || elem.by_ref
                || var.owner as i32 != d.generic_container
                || var.number != 0
            {
                return None;
            }
        } else if !crate::layout::fields(m, ty)?.iter().any(|field| {
            field.number == (d.field_start + i) as usize
                && !field.is_static
                && field.offset == i64::from(offset)
                && field.width == 4
        }) {
            return None;
        }
        n += 1;
        if n == 3 {
            break;
        }
    }
    (n == 3).then_some(element)
}

impl Writer<'_> {
    pub(super) fn list_clear(&mut self, h: usize, i: usize) -> Option<String> {
        let region = recognize(self.g, h, i)?;
        if region.tail
            && self
                .model
                .info(self.model.md.methods[self.id].return_type as u32)?
                .kind
                != 1
        {
            return None;
        }
        array_clear(self.model, region.target)?;
        let ty = self.analysis.ty(region.receiver)?;
        list_layout(self.model, ty)?;
        let value = self
            .values
            .get(region.receiver as usize)
            .filter(|s| !s.is_empty())?;
        // Reuse the existing single-successor projection. The removed
        // arm is private, and the only join values allowed are MEM phis.
        let plan = &mut self.lookup;
        if plan.skip.is_empty() {
            plan.skip.resize(self.g.blocks.len(), false)
        }
        if plan.skip[h + 1] || plan.skip[h + 2] || plan.redirect.contains_key(&(h + 1)) {
            return None;
        }
        plan.redirect.insert(h, h + 2);
        plan.skip[h + 1] = true;
        Some(format!(
            "(({}){}).Clear();",
            self.model.ty(ty),
            guarded(value)
        ))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    const SIMPLE: [u32; 11] = [
        0x29432502, 0x11000529, 0x7100045f, 0x2903251f, 0x540000ab, 0xf9400900, 0x2a1f03e1,
        0xaa1f03e3, 0x94000100, 0xaa1303fe, 0xd65f03c0,
    ];
    fn build(words: &[u32]) -> Graph {
        let bytes = words
            .iter()
            .copied()
            .flat_map(u32::to_le_bytes)
            .collect::<Vec<_>>();
        Graph::build(0x4000, &bytes, |_| 7, 0).unwrap()
    }
    #[test]
    fn list_clear_requires_matching_pair_count_version_and_array() {
        let mut words = SIMPLE;
        assert!(!recognize(&build(&words), 0, 0).unwrap().tail);
        words.swap(1, 2);
        words.swap(5, 7);
        assert!(recognize(&build(&words), 0, 0).is_some());
        for (index, word) in [
            (0, 0x29442502), // different fields
            (1, 0x11000929), // version incremented twice
            (2, 0x7100005f), // compares with zero
            (3, 0x2903253f), // store through different base
            (3, 0x29032502), // keep size
            (4, 0x540000a3), // unsigned
            (5, 0xf9400940), // different list
            (6, 0x52800021), // nonzero start
            (7, 0xd503201f), // missing MethodInfo setup
        ] {
            let mut w = SIMPLE;
            w[index] = word;
            assert!(recognize(&build(&w), 0, 0).is_none(), "{index}");
        }
    }
    #[test]
    fn list_clear_rejects_secondary_entries_observers_and_live_flags() {
        let mut g = build(&SIMPLE);
        g.blocks[1].preds.push(2);
        assert!(recognize(&g, 0, 0).is_none());
        let mut g = build(&SIMPLE);
        g.blocks[2].preds.push(2);
        assert!(recognize(&g, 0, 0).is_none());
        for (index, r) in [(0, 2), (0, 9), (1, 9), (2, FLAGS), (5, 0), (8, 0)] {
            let mut g = build(&SIMPLE);
            let v = g.steps[index].written(r).unwrap();
            g.uses[v as usize] += 1;
            assert!(recognize(&g, 0, 0).is_none());
        }
    }
}
