//! A derived constructor eliminated by the native compiler can be
//! reintroduced only when the complete body forwards these same registers
//! to the exact immediate base constructor, with a null hidden context.
use super::*;

fn thunk(m: &Model<'_>, id: usize, parent: u64, hidden: Reg) -> Option<()> {
    let (pc, code) = m.body(id, 2).ok()?;
    if code.len() != 8 || m.unique(pc) != Some(id) {
        return None;
    }
    let a = u32::from_le_bytes(code[..4].try_into().ok()?);
    let b = u32::from_le_bytes(code[4..].try_into().ok()?);
    (a & 31 == u32::from(hidden)
        && null_context((a & !31) | 1)
        && crate::arm64::decode(b, pc + 4).flow == Flow::Jump(parent))
    .then_some(())
}

// Preserve the static argument of the derived overload even if the
// constructor of its parent accepts a less specific reference type.
fn assignable(
    m: &Model<'_>,
    mut src: crate::native::TypeInfo,
    dst: crate::native::TypeInfo,
) -> bool {
    if !crate::infer::reference(m, dst) || !crate::layout::closed_element(m, dst) {
        return false;
    }
    for _ in 0..8 {
        if crate::layout::reference_store(m, src, dst) {
            return true;
        }
        if src.by_ref || src.kind != 0x12 || dst.kind != 0x12 {
            return false;
        }
        let Some(d) = src.definition.and_then(|i| m.md.types.get(i as usize)) else {
            return false;
        };
        if d.generic_container != -1 || d.flags & 0x20 != 0 || d.bitfield & 1 != 0 {
            return false;
        }
        let Some(parent) = m.info(d.parent_type as u32) else {
            return false;
        };
        src = parent;
    }
    false
}

impl Writer<'_> {
    pub(super) fn forwarded_allocation(
        &self,
        call: &Step,
        allocated: Id,
        owner: u32,
        addr: u64,
        target: &MethodDef,
    ) -> Option<Forward> {
        let m = self.model;
        let n = target.parameters.len();
        if !(1..=6).contains(&n)
            || call
                .outputs
                .iter()
                .any(|&(r, id)| r != MEM && self.g.uses[id as usize] != 0)
        {
            return None;
        }
        let hidden = (n + 1) as Reg;
        let caller = m.md.methods.get(self.id)?.declaring_type;
        inline::visible(m, owner, caller)?;
        let d = m.typedef(owner);
        let mut found =
            m.md.methods
                .get(d.method_start as usize..d.method_start.checked_add(d.method_count)? as usize)?
                .iter()
                .enumerate()
                .filter(|(_, f)| f.name == ".ctor" && f.parameters.len() == n);
        let (index, ctor) = found.next()?;
        if found.next().is_some()
            || ctor.declaring_type != owner
            || !instance(m, ctor)
            || !(owner == caller
                || ctor.flags & 7 == 6
                || matches!(ctor.flags & 7, 3 | 5)
                    && m.image_of_type.get(owner as usize)?
                        == m.image_of_type.get(caller as usize)?)
        {
            return None;
        }
        thunk(m, index + d.method_start as usize, addr, hidden)?;
        let mut found_allocation = false;
        let mut clear = false;
        let mut nulls = 0u32;
        // Allow only full-width moves after the allocation. Verify
        // each non-null argument against its pre-allocation SSA value.
        for s in self.g.steps[..self.at].iter().rev().take(12) {
            if s.written(0) == Some(allocated) {
                found_allocation = true;
                break;
            }
            let w = s.ins.word;
            if self.g.index.contains_key(&s.ins.pc) || w & 0xffe0_ffe0 != 0xaa00_03e0 {
                return None;
            }
            let dst = w & 31;
            let src = w >> 16 & 31;
            if dst == u32::from(hidden) {
                if src != 31 || clear {
                    return None;
                }
                clear = true;
            } else if (1..u32::from(hidden)).contains(&dst) && src == 31 {
                if call.read(dst as Reg)? != s.written(dst as Reg)? {
                    return None;
                }
                nulls |= 1 << dst;
            }
        }
        if !found_allocation || !clear {
            return None;
        }
        let mut args = Vec::with_capacity(n);
        for (i, (p, q)) in ctor.parameters.iter().zip(&target.parameters).enumerate() {
            let input = m.info(p.type_index as u32)?;
            let base = m.info(q.type_index as u32)?;
            if !crate::infer::reference(m, input)
                || !crate::layout::closed_element(m, input)
                || !assignable(m, input, base)
            {
                return None;
            }
            let reg = (i + 1) as Reg;
            let ty = m.ty(p.type_index);
            if nulls & (1 << reg) != 0 {
                args.push(format!("({ty})null"));
                continue;
            }
            let source = self.analysis.root(call.read(reg)?);
            let name = self.values.get(source as usize)?;
            if source >= allocated
                || name.is_empty()
                || !name
                    .trim_start_matches('@')
                    .chars()
                    .all(|c| c == '_' || c.is_alphanumeric())
                || !assignable(m, m.info(self.analysis.ty(source)? as u32)?, input)
            {
                return None;
            }
            args.push(format!("({ty})(object){name}"));
        }
        Some(Forward::Arguments(args))
    }
}
