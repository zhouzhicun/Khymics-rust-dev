//! Indirect, by-value records are not ref parameters. Recover the typed
//! value at the call, and keep X8 writes visible to subsequent stack loads.
mod compose;
use super::*;
use crate::layout;
use std::collections::HashMap;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Record {
    ty: i32,
    bytes: u8,
    offset: i64,
}

impl Record {
    fn name(&self, m: &Model<'_>) -> Option<String> {
        exact::public_type(m.typedef(m.info(self.ty as u32)?.definition?))
    }
    fn fits(self, sp: i64) -> bool {
        sp <= self.offset && self.offset <= -i64::from(self.bytes) && self.offset % 4 == 0
    }
}

#[derive(Default)]
pub(super) struct Plan {
    composition: Option<compose::Composition>,
    operands: HashMap<(u64, Reg), Record>,
}

impl Writer<'_> {
    fn record_type(&self, ty: i32) -> Option<Record> {
        let m = self.model;
        let t = m.info(ty as u32)?;
        let owner = t.definition?;
        if t.kind != 0x11 || t.by_ref || m.typedef(owner).generic_container != -1 {
            return None;
        }
        if m.boxed_size(owner)? <= 32 {
            return None;
        }
        let n = layout::indirect_size(m, t).or_else(|| large_record(m, t))?;
        let byval = m.typedef(owner).byval_type;
        let r = Record {
            ty: byval,
            bytes: n,
            offset: 0,
        };
        r.name(m)?;
        Some(r)
    }

    // Generic List<T> methods receive a pointer to a private copy if
    // the *closed* T is large. The open signature alone cannot prove this.
    fn list_record(&self, s: &Step, id: usize) -> Option<(Reg, Record)> {
        let m = self.model;
        let f = &m.md.methods[id];
        let owner = m.typedef(f.declaring_type);
        if owner.name != "List`1"
            || !property::collection(m, id, owner)
            || f.flags & 16 != 0
            || f.generic_container != -1
        {
            return None;
        }
        let root = self.analysis.root(s.read(0)?) as usize;
        let input = m.info((*self.argument_types.get(root)?)? as u32)?;
        if input.kind != 0x15
            || input.by_ref
            || input.definition != Some(f.declaring_type)
            || !layout::closed_element(m, input)
        {
            return None;
        }
        let args = layout::arguments(m, input, owner)?;
        let [ty] = args.as_slice() else { return None };
        let var =
            m.md.generic_containers
                .get(owner.generic_container as usize)?
                .parameter_start;
        let (r, param) = match (f.name.as_ref(), f.parameters.as_slice()) {
            ("get_Item", [_]) => (8, f.return_type),
            ("set_Item", [_, v]) => (2, v.type_index),
            ("Add" | "AddWithResize", [v]) => (1, v.type_index),
            _ => return None,
        };
        let item = m.info(param as u32)?;
        if item.kind != 0x13 || item.by_ref || item.data != u64::from(var) {
            return None;
        }
        Some((r, self.record_type(*ty)?))
    }

    pub(super) fn plan_records(&mut self) {
        let m = self.model;
        let mut pending = HashMap::<u64, Vec<(Reg, Record)>>::new();
        for s in &self.g.steps {
            let Flow::Call(target) = s.ins.flow else {
                continue;
            };
            let pc = s.ins.pc;
            let Some(id) = m.unique(target) else { continue };
            if m.helpers.contains_key(&target)
                || self.analysis.specialized.contains_key(&pc)
                || self.analysis.indirect_values.contains_key(&pc)
                || self.stack.returned_copies.contains_key(&pc)
                || self.analysis.buffered_delegates.contains_key(&pc)
            {
                continue;
            }
            let f = &m.md.methods[id];
            let d = m.typedef(f.declaring_type);
            if d.generic_container >= 0 {
                if let Some(item) = self.list_record(s, id) {
                    pending.entry(pc).or_default().push(item)
                }
                continue;
            }
            if f.generic_container >= 0 || f.parameters.len() > 7 || f.name == ".ctor" {
                continue;
            }
            for (reg, receiver, ty) in
                m.abi_inputs(f)
                    .chain(std::iter::once((8, false, f.return_type)))
            {
                if !receiver
                    && reg <= 8
                    && (reg == 8 || s.read(reg).is_some())
                    && !self.stack.copied_args.contains_key(&(pc, reg))
                    && let Some(record) = self.record_type(ty)
                {
                    pending.entry(pc).or_default().push((reg, record));
                }
            }
        }
        if pending.is_empty() {
            return;
        }
        crate::stack::call_frames(self.g, |pc, sp, regs| {
            let Some(items) = pending.get(&pc) else {
                return;
            };
            let mut found = Vec::new();
            for &(r, mut rec) in items {
                let Some(offset) = regs[r as usize] else {
                    return;
                };
                rec.offset = offset;
                if !rec.fits(sp)
                    || found.iter().any(|&(_, a): &(Reg, Record)| {
                        a.offset < offset + i64::from(rec.bytes)
                            && offset < a.offset + i64::from(a.bytes)
                    })
                {
                    return;
                }
                found.push((r, rec));
            }
            for (r, rec) in found {
                self.records.operands.insert((pc, r), rec);
            }
        });
        if let Some(plan) = compose::build(self) {
            for line in &plan.declarations {
                self.decls.push_str(line)
            }
            self.records.composition = Some(plan)
        }
    }

    pub(super) fn record_step(&self, pc: u64, c: &mut Code) -> bool {
        let Some(plan) = self.records.composition.as_ref() else {
            return false;
        };
        if let Some(text) = plan.publish.get(&pc) {
            c.body.push(text.clone())
        }
        plan.erased.contains(&pc)
    }

    pub(super) fn record_operand(&self, pc: u64, r: Reg) -> Option<String> {
        if let Some(plan) = &self.records.composition {
            return Some(format!("__stack{}", plan.locals.get(&(pc, r))?));
        }
        let a = self.records.operands.get(&(pc, r))?;
        Some(format!(
            "Native.StackRead{}<{}>({})",
            a.bytes,
            a.name(self.model)?,
            a.offset
        ))
    }

    pub(super) fn record_result(&self, pc: u64, text: &str) -> Option<String> {
        if let Some(plan) = &self.records.composition {
            return Some(format!("__stack{} = {text};", plan.locals.get(&(pc, 8))?));
        }
        let a = self.records.operands.get(&(pc, 8))?;
        Some(format!(
            "Native.StackWrite{}<{}>({}, {text});",
            a.bytes,
            a.name(self.model)?,
            a.offset
        ))
    }

    pub(super) fn record_operator(&self, s: &Step, id: usize, args: &[String]) -> Option<String> {
        let f = &self.model.md.methods[id];
        let op = crate::infer::arithmetic_symbol(&f.name)?;
        let [a, b] = args else { return None };
        let pc = s.ins.pc;
        let ty = self.model.typedef(f.declaring_type).byval_type;
        if f.parameters.len() != 2
            || ![0, 1, 8].into_iter().all(|r| {
                self.records
                    .operands
                    .get(&(pc, r))
                    .is_some_and(|v| v.ty == ty)
            })
        {
            return None;
        }
        Some(format!("unchecked({a} {op} {b})"))
    }
}

// An explicitly laid out subrecord can stop recursive layout without
// making its containing record ambiguous. Never reinterpret the nested
// storage. Require registered widths and an unbroken tiling of the outer
// sequential value. Five non-empty members rule out a 4-lane HFA.
fn large_record(m: &Model<'_>, t: crate::native::TypeInfo) -> Option<u8> {
    let id = t.definition?;
    let d = m.typedef(id);
    let bytes = u8::try_from(layout::width(m, t)?).ok()?;
    if t.by_ref
        || t.kind != 0x11
        || d.generic_container >= 0
        || d.bitfield & 3 != 1
        || d.flags & 0x18 != 8
        || bytes <= 32
        || !(5..=128).contains(&d.field_count)
    {
        return None;
    }
    let mut cursor = 16;
    let mut n = 0;
    for i in 0..d.field_count {
        let field = m.md.fields.get(d.field_start.checked_add(i)? as usize)?;
        let f = m.info(field.type_index as u32)?;
        if f.attributes & 0x50 != 0 {
            continue;
        }
        let len = layout::width(m, f)?;
        if f.by_ref
            || len <= 0
            || !matches!(f.kind, 2..=13 | 0x11)
            || i64::from(m.native.field_offset(id, i)?) != cursor
        {
            return None;
        }
        cursor += len;
        n += 1;
    }
    (n > 4 && cursor == 16 + i64::from(bytes)).then_some(bytes)
}

#[cfg(test)]
mod tests {
    use super::Record;

    #[test]
    fn record_must_fit_entirely_inside_the_live_frame() {
        let fits = |offset| {
            Record {
                ty: 4,
                bytes: 48,
                offset,
            }
            .fits(-128)
        };
        assert!(fits(-128));
        assert!(fits(-48));
        assert!(fits(-84)); // Scalar copy only needs four-byte alignment.
        assert!(!fits(-132));
        assert!(!fits(-44));
        assert!(!fits(-83));
        assert!(!fits(0));
        assert!(!fits(i64::MIN));
        assert!(!fits(i64::MAX));
    }

    #[test]
    fn registered_width_is_not_rounded_down_to_a_simd_boundary() {
        let rec = Record {
            ty: 4,
            bytes: 52,
            offset: -52,
        };
        assert!(rec.fits(-52));
        assert!(!rec.fits(-48));
        assert!(!Record { offset: -48, ..rec }.fits(-64));
    }
}
