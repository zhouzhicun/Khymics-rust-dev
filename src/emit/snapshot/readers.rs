//! Extra evidence for a managed local. Account for each physical reader
//! of a paired load, including members in an inline sequential record.
use super::*;
use crate::infer::Access;

impl Writer<'_> {
    pub(super) fn record_reader(&self, s: &Step, r: Reg, t: TypeInfo) -> Option<()> {
        let m = self.model;
        let mem = s.ins.memory.as_ref()?;
        if s.ins.op != Op::Load
            || t.by_ref
            || t.kind != 0x12
            || mem.index.is_some()
            || mem.writeback
            || mem.post_index
            || reg(&mem.base)? != r
            || !matches!(s.ins.mnemonic.as_str(), "ldr" | "ldur" | "ldp")
        {
            return None;
        }
        let outer = m.md.types.get(t.definition? as usize)?;
        let (bytes, count @ 1..=2) = crate::stack::layout(&s.ins)? else {
            return None;
        };
        let base = self.analysis.root(s.read(r)?);
        for n in 0..count {
            match self.analysis.access(m, s, n, bytes)? {
                Access::Nested(root, field, member) if root == base => {
                    field_store::mutable_field(m, outer, field)?;
                    let record = m.info(m.md.fields.get(field)?.type_index as u32)?;
                    let d = m.md.types.get(record.definition? as usize)?;
                    if record.by_ref
                        || record.kind != 0x11
                        || d.flags & 0x18 != 8
                        || d.bitfield & 3 != 1
                    {
                        return None;
                    }
                    field_store::mutable_field(m, d, member.number)?;
                }
                Access::Member(root, field)
                    if root == base
                        && count == 2
                        && field.offset == mem.offset + bytes * n as i64 =>
                {
                    field_store::mutable_field(m, outer, field.number)?;
                }
                _ => return None,
            }
        }
        Some(())
    }

    // Projected interface searches are not managed consumers of their
    // receiver. Only suppress reads that the verified lookup plan removes.
    pub(super) fn lookup_internal(&self, i: usize) -> bool {
        if self.lookup.skip.is_empty() {
            return false;
        }
        if self.lookup.silent.contains(&i) {
            return true;
        }
        let b = self.g.blocks.partition_point(|b| b.ops.end <= i);
        self.lookup.skip.get(b) == Some(&true)
    }

    // The call binding and the reduced ABI must agree with the exact
    // receiver. A generic instantiation must carry its concrete signature,
    // including the owner's type arguments and the method's own arguments.
    pub(super) fn specialized_receiver(&self, s: &Step, mid: usize, t: TypeInfo) -> Option<()> {
        let m = self.model;
        let f = m.md.methods.get(mid)?;
        let (closed, suffix) = self.analysis.specialized.get(&s.ins.pc)?;
        if f.flags & 0x817 != 6
            || f.name.starts_with('.')
            || t.by_ref
            || !matches!(t.kind, 0x12 | 0x15)
            || t.definition != Some(f.declaring_type)
            || f.parameters.len() != closed.parameters.len()
            || (f.generic_container >= 0 && suffix.is_empty())
            || !super::joins::unique_signature(m, mid)
            || !crate::specialize::register_call(m, closed)
        {
            return None;
        }
        let ty = self.analysis.ty(s.read(0)?)?;
        let src = m.info(ty as u32)?;
        if src.kind != t.kind || src.data != t.data || src.by_ref {
            return None;
        }
        if t.kind == 0x15 {
            let expected = crate::specialize::class_signature(m, ty, mid)?;
            if expected.return_type != closed.return_type
                || expected.parameters.len() != closed.parameters.len()
                || !expected
                    .parameters
                    .iter()
                    .zip(&closed.parameters)
                    .all(|(a, b)| a.type_index == b.type_index)
            {
                return None;
            }
        }
        Some(())
    }
}

// A method shared by multiple closed classes may have no unique MethodSpec.
// An exact SSA receiver still fixes its class variables. This only refines a
// unique direct binding and never changes the argument or result register bank.
impl Writer<'_> {
    pub(in crate::emit) fn closed_member(
        &self,
        site: &Step,
        mid: usize,
    ) -> Option<(TypeInfo, crate::metadata::MethodDef<'static>)> {
        let m = self.model;
        let f = m.md.methods.get(mid)?;
        let d = m.md.types.get(f.declaring_type as usize)?;
        if d.generic_container == -1
            || d.flags & 0x20 != 0
            || f.flags & 0x417 != 6
            || f.flags & 0x60 == 0x40
            || f.generic_container != -1
            || f.name.starts_with('.')
            || self.analysis.specialized.contains_key(&site.ins.pc)
            || !super::joins::unique_signature(m, mid)
        {
            return None;
        }
        let (Flow::Call(pc) | Flow::Jump(pc)) = site.ins.flow else {
            return None;
        };
        if m.unique(pc) != Some(mid)
            || m.helpers.contains_key(&pc)
            || self
                .analysis
                .calls
                .get(&site.ins.pc)
                .is_some_and(|&id| id != mid)
            || matches!(site.ins.flow, Flow::Jump(_)) && self.g.index.contains_key(&pc)
        {
            return None;
        }
        let receiver = site.read(0)?;
        let ty = self.analysis.ty(receiver)?;
        let t = m.info(ty as u32)?;
        if t.kind != 0x15
            || t.by_ref
            || t.definition != Some(f.declaring_type)
            || !crate::infer::reference(m, t)
            || !crate::layout::closed_element(m, t)
        {
            return None;
        }
        let closed = crate::specialize::class_signature(m, ty, mid)?;
        // One X register can also hold a byref or a packed struct. Masks
        // alone do not prove that a variable is passed as a reference value.
        let direct = |open: i32, concrete: i32| {
            m.info(open as u32)
                .zip(m.info(concrete as u32))
                .is_some_and(|(a, b)| {
                    !a.by_ref
                        && !b.by_ref
                        && (open == concrete || a.kind == 0x13 && crate::infer::reference(m, b))
                })
        };
        if !direct(f.return_type, closed.return_type)
            || !f
                .parameters
                .iter()
                .zip(&closed.parameters)
                .all(|(a, b)| direct(a.type_index, b.type_index))
            || m.param_mask(f) != m.param_mask(&closed)
            || m.result_mask(f) != m.result_mask(&closed)
            || !m
                .abi_inputs(f)
                .zip(m.abi_inputs(&closed))
                .all(|((a, _, _), (b, _, _))| a == b && site.read(a).is_some())
        {
            return None;
        }
        Some((t, closed))
    }
}
