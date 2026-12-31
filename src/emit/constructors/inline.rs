//! Compare an inlined parent call and ordered field assignments with the complete
//! body of a concrete scalar constructor. Never infer an initializer from the
//! object name, the field name, or the mere presence of a zero store.
use super::*;

pub(in crate::emit) enum Forward {
    Empty,
    Arguments(Vec<String>),
    // The exact caller steps accounted for by the inlined constructor.
    // Unused indices are outside every instruction range.
    Inline { argument: String, steps: [usize; 4] },
}

struct Initializer {
    field: u32,
    // Optional second assignment from a static, parameterless int call.
    computed: Option<(u64, u32)>,
}

// The field, the callee store and the inlined store must all agree
// on width. In particular STRB truncation does not normalize a bool.
#[derive(Clone, Copy)]
struct Scalar {
    kind: u8,
    opcode: u32,
    width: u32,
}

impl Scalar {
    fn from_kind(kind: u8) -> Option<Self> {
        let (opcode, width) = match kind {
            2 => (0x3900_0000, 1), // Boolean, STRB
            8 => (0xb900_0000, 4), // Int32, STR
            _ => return None,
        };
        Some(Self {
            kind,
            opcode,
            width,
        })
    }

    fn argument(self, n: i32) -> Option<String> {
        match (self.kind, n) {
            (2, 0) => Some("false".into()),
            (2, 1) => Some("true".into()),
            (8, _) => Some(n.to_string()),
            _ => None,
        }
    }
}

fn constructor_body(m: &Model<'_>, id: usize, parent: u64, scalar: Scalar) -> Option<Initializer> {
    let (pc, bytes) = m.body(id, 13).ok()?;
    if m.unique(pc) != Some(id) || !(bytes.len() == 40 || scalar.kind == 8 && bytes.len() == 52) {
        return None;
    }
    let word = |i: usize| u32::from_le_bytes(bytes[i * 4..i * 4 + 4].try_into().unwrap());
    let [lr, save, a, b, c, call] = std::array::from_fn(word);
    let last = bytes.len() / 4 - 1;
    let (restore, pop, ret) = (word(last - 2), word(last - 1), word(last));
    let store = word(if last == 9 { 6 } else { 7 });
    // Balanced private frame: save LR and two distinct callee-saved
    // registers, restore them in the same slots after the field assignments.
    if lr != 0xf81e0ffe
        || pop != 0xf84207fe
        || ret != 0xd65f03c0
        || save & !0x7c1f != 0xa90103e0
        || restore != save | 0x00400000
        || crate::arm64::decode(call, pc + 20).flow != Flow::Call(parent)
        || store & 0xffc00000 != scalar.opcode
    {
        return None;
    }
    let object = (store >> 5) & 31;
    let value = store & 31;
    if !(19..=28).contains(&object)
        || !(19..=28).contains(&value)
        || object == value
        || ![(object, value), (value, object)].contains(&(save & 31, (save >> 10) & 31))
    {
        return None;
    }
    // Before BL, preserve the low argument word before clearing the
    // hidden MethodInfo*. The object copy can be scheduled independently.
    let moves = [a, b, c];
    let arg = moves.iter().position(|&w| w == (0x2a0103e0 | value))?;
    let clear = moves.iter().position(|&w| null_context(w))?;
    if arg >= clear || !moves.contains(&(0xaa0003e0 | object)) {
        return None;
    }
    let computed = if last == 12 {
        let Flow::Call(addr) = crate::arm64::decode(word(8), pc + 32).flow else {
            return None;
        };
        let target = m.unique(addr)?;
        let method = &m.md.methods[target];
        let ty = m.info(method.return_type as u32)?;
        let result = word(9);
        if !null_context((word(6) & !31) | 1)
            || word(6) & 31 != 0
            || result & 0xffc003ff != (0xb9000000 | object << 5)
            || method.flags & 16 == 0
            || !method.parameters.is_empty()
            || method.generic_container != -1
            || m.typedef(method.declaring_type).generic_container != -1
            || ty.kind != 8
            || ty.by_ref
            || m.addresses.get(target) != Some(&Some(addr))
        {
            return None;
        }
        Some((addr, ((result >> 10) & 0xfff) * 4))
    } else {
        None
    };
    Some(Initializer {
        field: ((store >> 10) & 0xfff) * scalar.width,
        computed,
    })
}

// A public constructor alone does not make a nested type visible.
// Accept the caller's own nested types, public containers and same-image
// internal containers. Unknown or protected-only paths stay explicit.
pub(super) fn visible(m: &Model<'_>, mut owner: u32, caller: u32) -> Option<()> {
    let same_image =
        m.image_of_type.get(owner as usize)? == m.image_of_type.get(caller as usize)?;
    for _ in 0..16 {
        if owner == caller {
            return Some(());
        }
        let ty = m.md.types.get(owner as usize)?;
        let visibility = ty.flags & 7;
        if ty.declaring_type < 0 {
            return (visibility == 1 || visibility == 0 && same_image).then_some(());
        }
        let enclosing = m.info(ty.declaring_type as u32)?.definition?;
        if enclosing == caller {
            return Some(());
        }
        if visibility != 2 && !(matches!(visibility, 5 | 7) && same_image) {
            return None;
        }
        owner = enclosing;
    }
    None
}

impl Writer<'_> {
    fn separate_receiver_read(&self, op: &Step) -> bool {
        // An ordinary LDR from this, never a writeback, volatile
        // acquire, or the newly allocated constructor receiver.
        let m = self.model;
        if m.md.methods[self.id].flags & 16 != 0
            || m.typedef(m.md.methods[self.id].declaring_type).bitfield & 1 != 0
            || op.ins.word & 0xffc0_0000 != 0xf940_0000
            || !matches!(
                self.analysis.access(m, op, 0, 8),
                Some(crate::infer::Access::Member(0, _))
            )
            || self.managed_access(op, 0, 8).is_none()
        {
            return false;
        }
        // Require a prior successful instance field read on every
        // incoming path. Bound the predecessor walk and reject back edges.
        let current = self.g.blocks.partition_point(|b| b.ops.end <= self.at);
        let mut pending = vec![current];
        let mut seen = std::collections::HashSet::new();
        let mut budget = 128;
        while let Some(i) = pending.pop() {
            if !seen.insert(i) {
                continue;
            }
            let b = &self.g.blocks[i];
            let mut proven = false;
            for s in &self.g.steps[b.ops.start..b.ops.end.min(self.at)] {
                if budget == 0 {
                    return false;
                }
                budget -= 1;
                if matches!(s.ins.word & 0xffc0_0000, 0xb940_0000 | 0xf940_0000)
                    && matches!(
                        self.analysis
                            .access(m, s, 0, if s.ins.word >> 30 == 3 { 8 } else { 4 }),
                        Some(crate::infer::Access::Member(0, _))
                    )
                {
                    proven = true;
                    break;
                }
            }
            if !proven {
                if i == 0
                    || b.preds.is_empty()
                    || b.preds.len() > budget
                    || b.preds.iter().any(|&p| p >= i)
                {
                    return false;
                }
                budget -= b.preds.len();
                pending.extend(b.preds.iter().copied());
            }
        }
        true
    }

    pub(super) fn integer_initializer(
        &self,
        allocated: Id,
        ty: i32,
        id: usize,
        parent: u64,
    ) -> Option<Forward> {
        let m = self.model;
        let ctor = m.md.methods.get(id)?;
        visible(m, ctor.declaring_type, m.md.methods[self.id].declaring_type)?;
        let [param] = ctor.parameters.as_slice() else {
            return None;
        };
        let info = m.info(param.type_index as u32)?;
        let scalar = Scalar::from_kind(info.kind)?;
        if info.by_ref {
            return None;
        }
        let init = constructor_body(m, id, parent, scalar)?;
        let width = i64::from(scalar.width);
        let members = crate::layout::fields(m, ty)?;
        if m.typedef(ctor.declaring_type).flags & 0x10 != 0
            || members.iter().any(|f| !f.is_static && f.width <= 0)
        {
            return None;
        }
        let check = |offset: u32| {
            let mut overlaps = members.iter().filter(|f| {
                !f.is_static
                    && f.offset < i64::from(offset) + width
                    && f.offset + f.width > i64::from(offset)
            });
            let field = overlaps.next()?;
            let t = m.info(field.ty as u32)?;
            (offset >= 16
                && overlaps.next().is_none()
                && field.offset == i64::from(offset)
                && field.width == width
                && t.kind == scalar.kind
                && !t.by_ref)
                .then_some(())
        };
        check(init.field)?;
        if let Some((_, offset)) = init.computed {
            if init.field == offset {
                return None;
            }
            check(offset)?;
        }
        let store = |s: &Step, offset: u32| {
            let w = s.ins.word;
            let base = ((w >> 5) & 31) as Reg;
            if base == 31
                || w & !0x3ff != (scalar.opcode | (offset / scalar.width) << 10)
                || self.analysis.root(s.read(base)?) != allocated
            {
                return None;
            }
            Some((w & 31) as Reg)
        };
        let uses = |id: Id| self.g.uses[id as usize];
        let mut steps = [usize::MAX; 4];
        let mut literal = None;
        let mut clear = false;
        // Before the first store allow only moves, a single immediate
        // definition of the argument, the private context setup and
        // at most one proven, independent metadata read.
        for (index, s) in self.g.steps.iter().enumerate().skip(self.at + 1).take(6) {
            if self.g.index.contains_key(&s.ins.pc) {
                return None;
            }
            let word = s.ins.word;
            if s.written(0).is_some() {
                clear = null_context((word & !31) | 1);
            }
            if copy(word) {
                continue;
            }
            // MOVN/MOVZ Wd, #imm16. ARM64 permits an optional 16-bit shift.
            if matches!(word & 0xff800000, 0x12800000 | 0x52800000) && literal.is_none() {
                let id = s.written((word & 31) as Reg)?;
                let n = (((word >> 5) & 0xffff) << ((word >> 21 & 1) * 16)) as i32;
                literal = Some((id, if word >> 30 == 0 { !n } else { n }));
                continue;
            }
            // The scheduler may fetch the type for a subsequent static
            // publication here. Preserve this LDR. It is a plain fixed-slot
            // read, never a resolution call or a read through the fresh
            // receiver. Only cross it for a private store after a proven
            // empty base. Never move the optional computed call across it.
            if index == self.at + 1
                && init.computed.is_none()
                && word & 0xffc0_0000 == 0xf940_0000
                && s.read(MEM) == self.g.steps[self.at].written(MEM)
                && s.written((word & 31) as Reg)
                    .is_some_and(|v| self.facts.class_slots.contains_key(&v))
                && empty_chain(m, m.unique(parent)?, parent).is_some()
            {
                continue;
            }
            let source = store(s, init.field)?;
            let argument = match (source, literal) {
                (31, None) => 0,
                (0..=30, Some((id, n))) if s.read(source) == Some(id) && uses(id) == 1 => n,
                _ => return None,
            };
            steps[0] = index;
            if let Some((addr, offset)) = init.computed {
                let call = self.g.steps.get(index + 1)?;
                if !clear
                    || call.ins.flow != Flow::Call(addr)
                    || self.g.index.contains_key(&call.ins.pc)
                    || call
                        .outputs
                        .iter()
                        .any(|&(reg, id)| reg != MEM && reg != 0 && uses(id) > 0)
                {
                    return None;
                }
                steps[1] = index + 1;
                let mut result = call.written(0)?;
                if uses(result) != 1 {
                    return None;
                }
                // Require sole use by the corresponding STR, possibly via
                // one private W move. Keep independent register moves.
                for (j, op) in self.g.steps.iter().enumerate().skip(index + 2).take(4) {
                    if self.g.index.contains_key(&op.ins.pc) {
                        return None;
                    }
                    if let Some(r) = store(op, offset) {
                        if r == 31 || op.read(r) != Some(result) {
                            return None;
                        }
                        steps[3] = j;
                        break;
                    }
                    // The scheduler can insert a load from the original
                    // (already dereferenced) receiver before the final
                    // store to the fresh, unescaped object. Keep the load
                    // after the static call, in its original memory epoch.
                    if op.ins.op == Op::Load
                        && j == index + 2
                        && op.read(MEM) == call.written(MEM)
                        && empty_chain(m, m.unique(parent)?, parent).is_some()
                        && self.separate_receiver_read(op)
                    {
                        continue;
                    }
                    let word = op.ins.word;
                    if !copy(word) {
                        return None;
                    }
                    if op.inputs.iter().any(|&(_, id)| id == result) {
                        if steps[2] != usize::MAX || word & !31 != 0x2a0003e0 {
                            return None;
                        }
                        result = op.written((word & 31) as Reg)?;
                        if uses(result) != 1 {
                            return None;
                        }
                        steps[2] = j;
                    }
                }
                if steps[3] == usize::MAX {
                    return None;
                }
            }
            return Some(Forward::Inline {
                argument: scalar.argument(argument)?,
                steps,
            });
        }
        None
    }
}
