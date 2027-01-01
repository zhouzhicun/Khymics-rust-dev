//! A boxed, checked value copied into private storage and consumed by a
//! local IFormattable implementation. A type test suggests the receiver.
//! Only complete native equivalence establishes the target and its ABI.
mod body;
use super::*;
use crate::graph::SP;
use std::collections::HashMap;

enum Action {
    Cast(String),
    Skip,
    Format(Id, String),
}
pub(super) struct Plan(HashMap<u64, Action>);

fn overload(m: &Model<'_>, ty: i32) -> Option<(u64, u32)> {
    let t = m.info(ty as u32)?;
    let owner = t.definition?;
    let d = m.typedef(owner);
    let (32, n @ 2..=4) = m.hfa(ty)? else {
        return None;
    };
    let size = u32::from(n) * 4;
    if t.kind != 0x11
        || t.by_ref
        || d.flags & 7 != 1
        || d.bitfield & 3 != 1
        || d.generic_container >= 0
        || d.method_count > 512
        || m.boxed_size(owner)? != size + 16
    {
        return None;
    }
    let mut found = None;
    for i in d.method_start..d.method_start.checked_add(d.method_count)? {
        let i = i as usize;
        let f = m.md.methods.get(i)?;
        if f.name == ".cctor" && d.flags & 0x00100000 == 0 {
            return None;
        }
        let [a, b] = f.parameters.as_slice() else {
            continue;
        };
        if f.name != "ToString"
            || f.flags & 0x417 != 6
            || f.generic_container != -1
            || f.declaring_type != owner
            || m.ty(a.type_index) != "string"
            || m.ty(f.return_type) != "string"
        {
            continue;
        }
        let provider = m.info(b.type_index as u32)?;
        let def = m.typedef(provider.definition?);
        if provider.by_ref
            || provider.kind != 0x12
            || def.namespace != "System"
            || def.name != "IFormatProvider"
            || def.flags & 32 == 0
        {
            continue;
        }
        let addr = m.addresses[i]?;
        if m.unique(addr) != Some(i) || found.replace(addr).is_some() {
            return None;
        }
    }
    Some((found?, size))
}

// Require both non-null and equal element_class checks on the very box
// passed to object_unbox, before any potentially mutating operation.
fn checked(g: &Graph, b: usize) -> Option<(Id, &Step, &Step)> {
    if b < 2 || g.blocks[b].preds != [b - 1] || g.blocks[b - 1].preds != [b - 2] {
        return None;
    }
    let cbz = &g.steps[g.blocks[b - 2].ops.end - 1];
    let [page, klass, slot, actual, expected, element, cmp, bad] =
        &g.steps[g.blocks[b - 1].ops.clone()]
    else {
        return None;
    };
    let first = &g.steps[g.blocks[b].ops.start];
    let r = (first.ins.word >> 16 & 31) as u8;
    if !(19..=28).contains(&r)
        || first.ins.word != 0xaa0003e0 | (u32::from(r) << 16)
        || cbz.ins.word & 0xff00001f != 0xb4000000 | u32::from(r)
        || cbz.ins.flow == Flow::Conditional(g.blocks[b - 1].start)
        || cbz.read(r)? != first.read(r)?
        || klass.read(r)? != first.read(r)?
        || page.ins.word & 0x9f00001f != 0x90000009
        || slot.ins.word & 0xffc003ff != 0xf9400129
        || klass.ins.word != 0xf9400008 | (u32::from(r) << 5)
        || actual.ins.word != 0xf9402108
        || expected.ins.word != 0xf9400121
        || element.ins.word != 0xf9402029
        || cmp.ins.word != 0xeb09011f
        || bad.ins.word & 0xff00001f != 0x54000001
        || bad.ins.flow == Flow::Conditional(g.blocks[b].start)
    {
        return None;
    }
    Some((expected.written(1)?, page, slot))
}

fn usage(m: &Model<'_>, page: &Step, pointer: &Step) -> Option<(u32, u32)> {
    let slot = crate::helpers::page(page.ins.pc, page.ins.word)?
        .checked_add(u64::from(pointer.ins.word >> 10 & 4095) * 8)?;
    if !m.native.fixed_pointer(slot) {
        return None;
    }
    let target = m.native.pointer(slot)?;
    if !m.native.writable_slot(target) {
        return None;
    }
    crate::usage::unpack(m.native.pointer(target)?, m.md.version)
}

struct Site {
    start: usize,
    end: usize,
    address: usize,
    offset: u32,
    size: u32,
    ty: String,
    literal: String,
}

fn site(
    g: &Graph,
    b: usize,
    m: &Model<'_>,
    analysis: &crate::infer::Analysis,
    facts: &crate::usage::Facts,
) -> Option<Site> {
    let block = &g.blocks[b];
    let ops = &g.steps[block.ops.clone()];
    let [_, unbox, page, ..] = ops else {
        return None;
    };
    let Flow::Call(t) = unbox.ins.flow else {
        return None;
    };
    if m.helpers.get(&t) != Some(&crate::helpers::Helper::new("il2cpp_object_unbox", 1, true)) {
        return None;
    }
    let (id, class_page, class_pointer) = checked(g, b)?;
    let ty = analysis.class(id)?;
    if usage(m, class_page, class_pointer)? != (1, ty as u32) {
        return None;
    }
    let (registered, size) = overload(m, ty)?;
    let parts = if size == 12 { 2 } else { 1 };
    let [pointer, addr, null, info, fmt, rest @ ..] = ops.get(3 + parts..)? else {
        return None;
    };
    let scratch = match size {
        8 => 9,
        12 => 10,
        16 => 8,
        _ => return None,
    };
    let call = rest.get(parts)?;
    let Flow::Call(target) = call.ins.flow else {
        return None;
    };
    if !m.unregistered(target)
        || analysis.calls.contains_key(&call.ins.pc)
        || analysis.specialized.contains_key(&call.ins.pc)
        || page.ins.word & 0x9f00001f != 0x90000000 | scratch
        || pointer.ins.word & 0xffc003ff != 0xf9400000 | (scratch * 33)
        || addr.ins.word & 0xffc003ff != 0x910003e0
        || null.ins.word != 0xaa1f03e2
        || info.ins.word != 0xaa1f03e3
        || fmt.ins.word != 0xf9400001 | (scratch << 5)
        || call.read(1)? != fmt.written(1)?
        || call.read(0)? != addr.written(0)?
        || g.uses[addr.written(0)? as usize] != 1
        || g.uses[unbox.written(0)? as usize] != parts as u32
    {
        return None;
    }
    let offset = addr.ins.word >> 10 & 4095;
    let bytes = &ops[3..3 + parts];
    let stores = &rest[..parts];
    for (i, (load, store)) in bytes.iter().zip(stores).enumerate() {
        let (read, write, align) = match (size, i) {
            (8 | 12, 0) => (0xf9400008, 0xf90003e8, 8),
            (12, 1) => (0xb9400809, 0xb90003e9, 4),
            (16, 0) => (0x3dc00000, 0x3d8003e0, 16),
            _ => return None,
        };
        let pos = offset + i as u32 * 8;
        if !pos.is_multiple_of(align)
            || load.ins.word != read
            || store.ins.word != write | ((pos / align) << 10)
            || load.read(0)? != unbox.written(0)?
            || load.read(MEM)? != unbox.written(MEM)?
        {
            return None;
        }
        let r = if size == 16 { V0 } else { 8 + i as u8 };
        let id = load.written(r)?;
        if store.read(r)? != id || g.uses[id as usize] != 1 + u32::from(call.read(r) == Some(id)) {
            return None;
        }
    }
    let literal = facts.derefs.get(&fmt.written(1)?)?;
    let (5, index) = usage(m, page, pointer)? else {
        return None;
    };
    if &serde_json::to_string(m.md.literal(index)?).ok()? != literal {
        return None;
    }
    body::equivalent(m, target, registered)?;
    let start = block.ops.start + 1;
    Some(Site {
        start,
        end: start + 7 + 2 * parts,
        address: start + 3 + parts,
        offset,
        size,
        ty: m.closed_type(ty)?,
        literal: literal.clone(),
    })
}

// All derived SP addresses are accounted for together. A second escaped
// address, offset load, overlapping read or changed frame invalidates the
// entire elimination, even on a path outside the unbox block.
fn private(g: &Graph, sites: &[Site]) -> Option<()> {
    let first = g.steps.first()?;
    let enter = first.ins.word;
    if enter & 0xffc003ff != 0xd10003ff {
        return None;
    }
    let sp = first.written(SP)?;
    let bytes = enter >> 10 & 4095;
    for (i, s) in g.steps.iter().enumerate().skip(1) {
        if s.written(SP).is_some() {
            if s.ins.word != enter ^ 0x40000000 || s.read(SP)? != sp {
                return None;
            }
        } else if let Some(id) = s.read(SP) {
            if id != sp {
                return None;
            }
            if let Some(mem) = &s.ins.memory {
                if mem.base != "sp" || mem.writeback || mem.index.is_some() {
                    return None;
                }
                let (width, count) = crate::stack::layout(&s.ins)?;
                let end = mem.offset + width * count as i64;
                if mem.offset < 0 || end > i64::from(bytes) {
                    return None;
                }
                if !s.ins.mnemonic.starts_with("st")
                    && sites.iter().any(|a| {
                        mem.offset < i64::from(a.offset + a.size) && i64::from(a.offset) < end
                    })
                {
                    return None;
                }
            } else if !sites
                .iter()
                .any(|a| a.address == i && a.offset + a.size <= bytes)
            {
                return None;
            }
        }
    }
    Some(())
}

impl Plan {
    pub(super) fn prove(
        g: &Graph,
        m: &Model<'_>,
        a: &crate::infer::Analysis,
        f: &crate::usage::Facts,
    ) -> Option<Self> {
        if !matches!(m.md.version, 29 | 31)
            || g.steps.first()?.ins.word & 0xffc003ff != 0xd10003ff
            || g.steps.len() > 8192
        {
            return None;
        }
        let sites = (0..g.blocks.len())
            .filter_map(|b| site(g, b, m, a, f))
            .collect::<Vec<_>>();
        if sites.is_empty() || sites.len() > 32 {
            return None;
        }
        private(g, &sites)?;
        let mut actions = HashMap::new();
        for s in sites {
            let first = &g.steps[s.start];
            actions.insert(first.ins.pc, Action::Cast(s.ty));
            for step in &g.steps[s.start + 1..s.end] {
                actions.insert(step.ins.pc, Action::Skip);
            }
            actions.insert(
                g.steps[s.end].ins.pc,
                Action::Format(first.written(0)?, s.literal),
            );
        }
        Some(Self(actions))
    }
}

impl Writer<'_> {
    pub(super) fn format_copy_step(&mut self, s: &Step, c: &mut Code) -> Option<()> {
        match self.format_copy.as_ref()?.0.get(&s.ins.pc)? {
            Action::Cast(ty) => {
                let ty = ty.clone();
                self.assign_value(
                    s,
                    0,
                    format!("({ty})(object)({})", self.get(s, 0)),
                    Some(&ty),
                    c,
                );
            }
            Action::Format(id, literal) => {
                let text = format!(
                    "{}.ToString({literal}, (global::System.IFormatProvider)null)",
                    self.values[*id as usize]
                );
                self.assign_value(s, 0, text, Some("string"), c);
            }
            Action::Skip => {}
        }
        Some(())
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
        Graph::build(0x1000, &bytes, |_| 1, 1).unwrap()
    }
    #[test]
    fn unbox_guard_requires_the_same_receiver_and_branch_direction() {
        let mut words = [
            0xb4000196, 0x90000009, 0xf94002c8, 0xf9400d29, 0xf9402108, 0xf9400121, 0xf9402029,
            0xeb09011f, 0x54000081, 0xaa1603e0, 0x94000200, 0xd65f03c0, 0xd65f03c0,
        ];
        assert!(checked(&graph(&words), 2).is_some());
        for (i, mask) in [(0, 1), (2, 32), (6, 1024), (8, 1), (9, 65536)] {
            words[i] ^= mask;
            assert!(checked(&graph(&words), 2).is_none());
            words[i] ^= mask;
        }
    }

    #[test]
    fn stack_copy_rejects_partial_reload_or_second_borrow() {
        let site = Site {
            start: 1,
            end: 3,
            address: 1,
            offset: 8,
            size: 12,
            ty: String::new(),
            literal: String::new(),
        };
        let test = |word| {
            let body = graph(&[
                0xd10083ff, 0x910023e0, word, 0x94000100, 0x910083ff, 0xd65f03c0,
            ]);
            private(&body, std::slice::from_ref(&site)).is_some()
        };
        assert!(test(0xf90007e1)); // store at +8
        assert!(test(0xf9400fe1)); // nonoverlapping read at +24
        assert!(!test(0x39404be1)); // byte +18
        assert!(!test(0x910023e1)); // pointer to +8
        assert!(!test(0xf9400be1)); // eight bytes at +16
    }
}
