//! Fold an exact leaf transfer of one instance field. Prove the complete
//! register map before rendering anything, including tail padding.
mod float;
use super::*;
use crate::layout::{complete_value, fields, indirect_size, pair_size, width};

#[derive(Clone, Copy)]
enum Shape {
    PairGet,
    PairSet,
    IndirectGet,
    ArgumentGet(u8),
    IndirectSet,
}

// Plain single/pair loads and stores only. A piece can travel through
// scratch registers, but must arrive whole and in the same byte position.
fn transfer(ops: &[Step], shape: Shape, size: i64) -> Option<(i64, Option<(Id, i64)>)> {
    let mut aliases = [None; 32];
    aliases[0] = Some(0);
    aliases[1] = Some(1);
    aliases[8] = Some(8);
    let mut barrier = None;
    let mut parts = [None; 64];
    if matches!(shape, Shape::PairSet) {
        parts[1] = Some((0, 8));
        parts[2] = Some((8, 8));
    }
    let mut stores = Vec::new();
    let mut loaded = 0;
    for s in ops {
        let ins = &s.ins;
        if ins.word & 0xffe0_ffe0 == 0xaa00_03e0 {
            let src = ((ins.word >> 16) & 31) as usize;
            let dst = (ins.word & 31) as usize;
            if matches!(shape, Shape::IndirectSet)
                && dst < 18
                && (src == 31 || aliases[src].is_some())
            {
                aliases[dst] = aliases[src];
                parts[dst] = None;
                continue;
            }
            if src >= 30 || dst >= 18 || matches!(shape, Shape::PairGet) && dst > 1 {
                return None;
            }
            parts[dst] = Some(parts[src]?);
            aliases[dst] = None;
            continue;
        }
        // Optional tail card mark, never part of the copy itself.
        if matches!(shape, Shape::IndirectSet) && ins.word & 0xffc0_03ff == 0x9100_0000 {
            if aliases[0] != Some(0) || barrier.is_some() {
                return None;
            }
            barrier = Some((s.written(0)?, i64::from(ins.word >> 10 & 4095)));
            aliases[0] = None;
            parts[0] = None;
            continue;
        }
        let load = match ins.mnemonic.as_str() {
            "ldr" | "ldur" | "ldp" => true,
            "str" | "stur" | "stp" => false,
            _ => return None,
        };
        let mem = ins.memory.as_ref()?;
        let base = reg(&mem.base)?;
        let expected = match (load, shape) {
            (true, Shape::PairGet | Shape::IndirectGet) | (false, Shape::PairSet) => 0,
            (true, Shape::ArgumentGet(r)) => r,
            (false, Shape::IndirectGet | Shape::ArgumentGet(_)) => 8,
            (true, Shape::IndirectSet) => 1,
            (false, Shape::IndirectSet) => 0,
            _ => return None,
        };
        if mem.writeback
            || mem.post_index
            || mem.index.is_some()
            || base >= 18
            || aliases[base as usize] != Some(expected)
            || mem.offset < 0
        {
            return None;
        }
        let (bytes, count) = crate::stack::layout(ins)?;
        for n in 0..count {
            let name = ins.operands.get(n)?;
            let r = reg(name)?;
            if !(r < 18 && name.starts_with('x') && bytes == 8
                || (V0..V0 + 8).contains(&r) && name.starts_with('q') && bytes == 16)
            {
                return None;
            }
            let offset = mem.offset.checked_add(n as i64 * bytes)?;
            if load {
                if !stores.is_empty() {
                    return None;
                }
                loaded += bytes;
                if r < 18 {
                    aliases[r as usize] = None;
                }
                parts[r as usize] = Some((offset, bytes));
            } else {
                let (src, w) = parts[r as usize]?;
                if w != bytes {
                    return None;
                }
                stores.push((offset, src, w));
            }
        }
    }
    if loaded
        != if matches!(shape, Shape::PairSet) {
            0
        } else {
            size
        }
    {
        return None;
    }
    if matches!(shape, Shape::PairGet) {
        for i in [0, 1] {
            let (src, w) = parts[i]?;
            if w != 8 {
                return None;
            }
            stores.push((i as i64 * 8, src, 8));
        }
    }
    stores.sort_unstable();
    let (dst, src, _) = *stores.first()?;
    if (if matches!(shape, Shape::PairSet | Shape::IndirectSet) {
        src
    } else {
        dst
    }) != 0
    {
        return None;
    }
    let mut cursor = 0;
    for (to, from, n) in stores {
        if to != dst + cursor || from != src + cursor {
            return None;
        }
        cursor += n;
    }
    (cursor == size).then_some((src.max(dst), barrier))
}

// A normal store needs no card mark. A reference-containing store
// is accepted only with exactly one matching, independently proved mark.
fn reference_slot(m: &Model<'_>, ty: i32, depth: u8) -> Option<Option<i64>> {
    if depth > 3 {
        return None;
    }
    let mut slot = None;
    for f in fields(m, ty)?.iter().filter(|f| !f.is_static) {
        let t = m.info(f.ty as u32)?;
        let base = f.offset.checked_sub(16)?;
        if t.by_ref || base < 0 {
            return None;
        }
        if matches!(t.kind, 2..=13) || crate::infer::enum_storage(m, f.ty).is_some() {
            continue;
        }
        let address = if crate::infer::reference(m, t) && f.width == 8 {
            base
        } else if complete_value(m, t, f.width) {
            let Some(offset) = reference_slot(m, f.ty, depth + 1)? else {
                continue;
            };
            base.checked_add(offset)?
        } else {
            return None;
        };
        if slot.replace(address).is_some() {
            return None;
        }
    }
    Some(slot)
}

enum Leaf {
    Exact(i32),
    Float,
}

fn path(
    m: &Model<'_>,
    mut ty: i32,
    mut offset: i64,
    value: Leaf,
    size: i64,
    store: bool,
) -> Option<String> {
    let expected = match value {
        Leaf::Exact(ty) => Some(m.info(ty as u32)?),
        Leaf::Float => None,
    };
    let mut text = "this".to_owned();
    for depth in 0..4 {
        let owner = m.info(ty as u32)?;
        let d = m.md.types.get(owner.definition? as usize)?;
        if d.flags & 0x30 != 0
            || owner.by_ref
            || d.generic_container != -1
            || d.byval_type != ty
            || d.field_count > 1024
        {
            return None;
        }
        let fs = fields(m, ty)?;
        let f = crate::infer::container(fs, offset, size)?;
        let field = m.md.fields.get(f.number)?;
        let t = m.info(f.ty as u32)?;
        let exact = offset == f.offset
            && f.width == size
            && !t.by_ref
            && match expected {
                Some(x) => {
                    !x.by_ref
                        && t.kind == x.kind
                        && t.data == x.data
                        && t.definition == x.definition
                }
                None => depth >= 2 && matches!((t.kind, size), (12, 4) | (13, 8)),
            };
        // Only a matching leaf can bypass the complete-record check.
        // Every record containing it must have an exact sequential layout.
        let scalar_leaf = depth > 0
            && size <= 8
            && exact
            && (expected.is_none() || crate::infer::enum_storage(m, f.ty).is_some());
        if t.attributes & 0x50 != 0
            || store && t.attributes & 0x20 != 0
            || depth > 0 && t.attributes & 7 != 6
            || f.ty != field.type_index
            || !scalar_leaf && !complete_value(m, t, f.width)
        {
            return None;
        }
        let name = ident(&field.name);
        let declared =
            m.md.fields
                .get(d.field_start as usize..d.field_start.checked_add(d.field_count)? as usize)?;
        if declared.iter().filter(|f| ident(&f.name) == name).count() != 1 {
            return None;
        }
        text.push('.');
        text.push_str(&name);
        if exact {
            return Some(text);
        }
        offset = offset.checked_sub(f.offset)?.checked_add(16)?;
        ty = m.md.types.get(t.definition? as usize)?.byval_type;
    }
    None
}

// Exact register and extension requirements for a nested enum getter
// or setter. No later conversion or escaping address can be involved.
fn enum_access(word: u32, kind: u8, store: bool) -> Option<(i64, i64)> {
    let (opcode, width) = match (kind, store) {
        (4, false) => (0x39c0_0000, 1), // LDRSB W0,[X0,#imm]
        (5, false) => (0x3940_0000, 1),
        (6, false) => (0x79c0_0000, 2),
        (7, false) => (0x7940_0000, 2),
        (8 | 9, false) => (0xb940_0000, 4),
        (10 | 11, false) => (0xf940_0000, 8),
        (4 | 5, true) => (0x3900_0001, 1),
        (6 | 7, true) => (0x7900_0001, 2),
        (8 | 9, true) => (0xb900_0001, 4),
        (10 | 11, true) => (0xf900_0001, 8),
        _ => return None,
    };
    (word & 0xffc0_03ff == opcode).then_some((i64::from((word >> 10) & 4095) * width, width))
}

impl Writer<'_> {
    pub(in crate::emit) fn field_transfer(&self) -> Option<Code> {
        let m = self.model;
        let f = &m.md.methods[self.id];
        let (ret, ops) = self.g.steps.split_last()?;
        if self.g.blocks.len() != 1
            || !matches!(ret.ins.flow, Flow::Jump(_)) && ret.ins.word != 0xd65f03c0
            || f.flags & 0x2400 != 0
            || f.generic_container != -1
            || f.name.starts_with('.')
        {
            return None;
        }
        // A leaf can project an entire record from a by-value argument
        // directly to X8, without reading the receiver. Check both the
        // caller's byte map and the constructor's independent layout.
        if ret.ins.flow == Flow::Return
            && let [p] = f.parameters.as_slice()
            && let Some(result) = m.info(f.return_type as u32)
            && let Some(t) = m.info(p.type_index as u32)
            && t.kind == 0x15
            && !t.by_ref
            && let Some(n) = indirect_size(m, result).map(i64::from)
            && let Some((r, label, _)) = m.params(f).pop()
            && r < 2
            && transfer(ops, Shape::ArgumentGet(r), n) == Some((0, None))
            && let Some(field) = crate::layout::indirect_prefix(m, p.type_index, result, n)
        {
            let name = ident(&m.md.fields.get(field)?.name);
            let d = m.typedef(t.definition?);
            let members = m
                .md
                .fields
                .get(d.field_start as usize..d.field_start.checked_add(d.field_count)? as usize)?;
            if members.iter().filter(|x| ident(&x.name) == name).count() != 1 {
                return None;
            }
            return Some(Code {
                exit: Some(format!("return {label}.{name};")),
                ..Default::default()
            });
        }
        if f.flags & 16 != 0 {
            return None;
        }
        let owner = m.md.types.get(f.declaring_type as usize)?;
        let recv = m.info(owner.byval_type as u32)?;
        if recv.kind != 0x12 || recv.definition != Some(f.declaring_type) || owner.bitfield & 1 != 0
        {
            return None;
        }
        let result = m.info(f.return_type as u32)?;
        if ret.ins.word == 0xd65f03c0
            && let Some(c) = self.float_transfer(ops, owner.byval_type)
        {
            return Some(c);
        }
        if let [s] = ops {
            if ret.ins.word != 0xd65f03c0 || result.by_ref {
                return None;
            }
            let (ty, arg) = match f.parameters.as_slice() {
                [] => (f.return_type, None),
                [p] if result.kind == 1 => {
                    let (1, label, _) = m.params(f).pop()? else {
                        return None;
                    };
                    (p.type_index, Some(label))
                }
                _ => return None,
            };
            let backing = crate::infer::enum_storage(m, ty)?;
            let (off, sz) = enum_access(s.ins.word, m.info(backing as u32)?.kind, arg.is_some())?;
            if off < 16 || off + sz > i64::from(m.boxed_size(f.declaring_type)?) {
                return None;
            }
            let member = path(m, owner.byval_type, off, Leaf::Exact(ty), sz, arg.is_some())?;
            let mut code = Code::default();
            code.exit = Some(if let Some(label) = arg {
                code.body.push(format!("{member} = {label};"));
                "return;".into()
            } else {
                format!("return {member};")
            });
            return Some(code);
        }
        let (shape, ty, sz, arg) = match f.parameters.as_slice() {
            [] if !result.by_ref && matches!(result.kind, 0x11 | 0x15) => {
                let n = width(m, result)?;
                let shape = if n == 16 && pair_size(m, result) == Some(16) {
                    Shape::PairGet
                } else if (24..=64).contains(&n) && indirect_size(m, result) == Some(n as u8) {
                    Shape::IndirectGet
                } else {
                    return None;
                };
                (shape, f.return_type, n, None)
            }
            [p] if result.kind == 1 && !result.by_ref => {
                let t = m.info(p.type_index as u32)?;
                let n = width(m, t)?;
                let shape = if n == 16 && pair_size(m, t) == Some(16) {
                    Shape::PairSet
                } else if (24..=64).contains(&n) && indirect_size(m, t) == Some(n as u8) {
                    Shape::IndirectSet
                } else {
                    return None;
                };
                let (1, label, _) = m.params(f).pop()? else {
                    return None;
                };
                (shape, p.type_index, n, Some(label))
            }
            _ => return None,
        };
        let (offset, mark) = transfer(ops, shape, sz)?;
        if offset < 16 || offset + sz > i64::from(m.boxed_size(f.declaring_type)?) {
            return None;
        }
        let member = path(
            m,
            owner.byval_type,
            offset,
            Leaf::Exact(ty),
            sz,
            arg.is_some(),
        )?;
        let mut c = Code::default();
        let slot = if arg.is_some() {
            reference_slot(m, ty, 0)?
        } else {
            None
        };
        let tail = match (mark, slot, ret.ins.flow) {
            (Some((reg, address)), Some(ref_off), Flow::Jump(target))
                if offset.checked_add(ref_off)? == address
                    && address % 8 == 0
                    && self.dirty(&self.g.blocks[0], ops.len())? == (reg, true) =>
            {
                Some(target)
            }
            (None, None, Flow::Return) => None,
            _ => return None,
        };
        if let Some(value) = arg {
            c.body.push(format!("{member} = {value};"));
            if let Some(target) = tail {
                c.external.push((target, "return;".into()));
            } else {
                c.exit = Some("return;".into());
            }
        } else {
            c.exit = Some(format!("return {member};"));
        }
        Some(c)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn enum_transfer_preserves_width_extension_and_direction() {
        assert_eq!(enum_access(0xb940cc00, 8, false), Some((204, 4)));
        assert_eq!(enum_access(0xb900cc01, 9, true), Some((204, 4)));
        assert_eq!(enum_access(0x39c06800, 4, false), Some((26, 1)));
        for (op, k, store) in [
            (0xb940cc00, 8, true),
            (0xb900cc01, 8, false),
            (0xb940cc00, 10, false),
            (0x39406800, 4, false),
            (0x39c06800, 5, false),
            (0xb900cc02, 8, true),
            (0xb940cc20, 8, false),
        ] {
            assert_eq!(enum_access(op, k, store), None);
        }
    }

    fn trace(words: &[u32], shape: Shape, size: i64) -> Option<i64> {
        let code = words
            .iter()
            .copied()
            .chain([0xd65f03c0])
            .flat_map(u32::to_le_bytes)
            .collect::<Vec<_>>();
        let graph = Graph::build(0x4000, &code, |_| 0, 3).unwrap();
        transfer(&graph.steps[..words.len()], shape, size).map(|p| p.0)
    }

    #[test]
    fn two_words_keep_the_original_order_and_cannot_reload_the_receiver() {
        let words = [0xf8410008, 0xf8418001, 0xaa0803e0];
        assert_eq!(trace(&words, Shape::PairGet, 16), Some(16));
        // Duplicate source address, swapped destinations, call and base clobber.
        for bad in [
            [words[0], 0xf8410001, words[2]],
            [words[0], words[1], 0xaa0103e0],
            [words[0], 0x94000120, words[2]],
            [0xf8410000, words[1], 0xaa0003e0],
        ] {
            assert_eq!(trace(&bad, Shape::PairGet, 16), None);
        }
        assert_eq!(
            trace(&[0xf8010001, 0xf8018002], Shape::PairSet, 16),
            Some(16)
        );
        assert_eq!(trace(&[0xf8010002, 0xf8018001], Shape::PairSet, 16), None);
    }
    #[test]
    fn indirect_result_demands_every_byte_and_the_original_x8() {
        let words = [0x3dc00400, 0xf9401009, 0x3d800100, 0xf9000909];
        assert_eq!(trace(&words, Shape::IndirectGet, 24), Some(16));
        for (idx, bad) in [
            (0, 0x3dc00800),
            (1, 0xf9401008),
            (2, 0x3d800120),
            (3, 0xf9000509),
            (3, 0xf9000900),
        ] {
            let mut seq = words;
            seq[idx] = bad;
            assert_eq!(trace(&seq, Shape::IndirectGet, 24), None);
        }
        assert_eq!(trace(&words[..3], Shape::IndirectGet, 24), None);
    }
    #[test]
    fn indirect_source_requires_distinct_unmodified_addresses() {
        let words = [
            0xaa0103e8, 0xaa0003e9, 0xaa1f03e1, 0xad400101, 0x91008000, 0x3c820120, 0x3c810121,
        ];
        assert_eq!(trace(&words, Shape::IndirectSet, 32), Some(16));
        for (idx, bad) in [
            (0, 0xaa0003e8),
            (1, 0xaa0103e9),
            (5, 0x3c820121),
            (6, 0x3c810120),
        ] {
            let mut seq = words;
            seq[idx] = bad;
            assert_eq!(trace(&seq, Shape::IndirectSet, 32), None);
        }
    }
}
