//! A full-width zero in a returned reference is null. Keep this demand
//! off every integer use and off all other uses of the borrowed value.
use super::*;
use crate::structure::EdgeValues;
use std::collections::{HashMap, HashSet};

// Walk backwards from RET through private x0 joins. Stop on the
// first shared result so its other readers retain the raw value.
fn returned(g: &Graph) -> HashSet<Id> {
    let joins = g
        .blocks
        .iter()
        .flat_map(|b| &b.phis)
        .filter(|p| p.reg == 0)
        .map(|p| (p.id, p))
        .collect::<HashMap<_, _>>();
    let mut work = g
        .blocks
        .iter()
        .filter_map(|b| {
            let s = &g.steps[b.ops.end - 1];
            (s.ins.flow == Flow::Return).then(|| s.read(0)).flatten()
        })
        .collect::<Vec<_>>();
    let mut live = HashSet::new();
    while let Some(id) = work.pop() {
        if g.uses[id as usize] == 1
            && live.insert(id)
            && let Some(p) = joins.get(&id)
        {
            work.extend(p.args.iter().map(|&(_, id)| id));
        }
    }
    live
}
fn null_arm(s: &Step, only_returns: &HashSet<Id>, is_ref: impl Fn(Id) -> bool) -> Option<usize> {
    let [dst, a, b, _] = s.ins.operands.as_slice() else {
        return None;
    };
    if dst != "x0" || s.ins.mnemonic != "csel" || !only_returns.contains(&s.written(0)?) {
        return None;
    }
    let (which, other) = if a == "xzr" {
        (1, b)
    } else if b == "xzr" {
        (2, a)
    } else {
        return None;
    };
    (other.starts_with('x') && is_ref(s.read(reg(other)?)?)).then_some(which)
}

impl Writer<'_> {
    fn borrowed_outputs(&self) -> &HashSet<Id> {
        self.borrowed_returns.get_or_init(|| {
            if self
                .model
                .info(self.model.md.methods[self.id].return_type as u32)
                .is_some_and(|t| {
                    crate::infer::reference(self.model, t)
                        && crate::layout::closed_element(self.model, t)
                })
            {
                returned(self.g)
            } else {
                HashSet::new()
            }
        })
    }
    // A private CSEL feeding a field through a two-input join can
    // select the same reference as the bypass or the zero register.
    // Demand the exact type at both the input and the only consumer.
    fn stored_reference_arm(&self, s: &Step) -> Option<usize> {
        let [dst, a, b, _] = s.ins.operands.as_slice() else {
            return None;
        };
        if !dst.starts_with('x') || s.ins.mnemonic != "csel" {
            return None;
        }
        let (which, other) = match (a.as_str(), b.as_str()) {
            ("xzr", other) => (1, other),
            (other, "xzr") => (2, other),
            _ => return None,
        };
        let r = reg(dst)?;
        let selected = s.written(r)?;
        let value = s.read(reg(other)?)?;
        if self.g.uses[selected as usize] != 1 || !other.starts_with('x') {
            return None;
        }
        let ty = self.analysis.ty(value)?;
        if !crate::infer::reference(self.model, self.model.info(ty as u32)?) {
            return None;
        }
        let join = &self.g.blocks[*self.g.index.get(&(s.ins.pc + 4))?];
        let phi = join.phis.iter().find(|p| p.reg == r)?;
        let [(_, x), (_, y)] = *phi.args.as_slice() else {
            return None;
        };
        if !((x == value && y == selected) || (y == value && x == selected))
            || self.g.uses[phi.id as usize] != 1
        {
            return None;
        }
        let store = self.g.steps.get(join.ops.start)?;
        if store.ins.op != Op::Store
            || store.ins.operands.first()? != dst
            || store.read(r) != Some(phi.id)
            || crate::stack::layout(&store.ins)? != (8, 1)
        {
            return None;
        }
        let target = self
            .model
            .info(self.managed_access(store, 0, 8)?.1 as u32)?;
        let source = self.model.info(ty as u32)?;
        (!target.by_ref
            && !source.by_ref
            && target.kind == source.kind
            && target.data == source.data)
            .then_some(which)
    }

    pub(super) fn borrowed_select(&self, s: &Step, left: &str, right: &str) -> Option<String> {
        let arm = self.stored_reference_arm(s).or_else(|| {
            if self.stack.reference_loads.is_empty() {
                return None;
            }
            null_arm(s, self.borrowed_outputs(), |id| {
                self.stack.reference_loads.contains(&self.analysis.root(id))
            })
        })?;
        let (a, b) = if arm == 1 {
            ("null", right)
        } else {
            (left, "null")
        };
        Some(format!("({} ? {a} : {b})", self.branch(s)))
    }
    // A loop may keep the selected reference in a callee-saved register.
    // Change the initial edge only when the loop result is returned
    // through a single full-width move and has no other consumers.
    pub(super) fn enumeration_nulls(&self, edges: &mut EdgeValues) {
        let Some(e) = &self.analysis.enumeration else {
            return;
        };
        if self.model.md.methods[self.id].return_type != e.element {
            return;
        }
        for b in &self.g.blocks {
            let ret = &self.g.steps[b.ops.end - 1];
            let Some(id) = ret
                .read(0)
                .filter(|&v| ret.ins.flow == Flow::Return && self.g.uses[v as usize] == 1)
            else {
                continue;
            };
            let Some(mv) = self.g.steps[b.ops.clone()]
                .iter()
                .rev()
                .take(12)
                .find(|s| s.written(0) == Some(id) && s.ins.word & 0xffe0_ffff == 0xaa00_03e0)
            else {
                continue;
            };
            let src = mv.read(((mv.ins.word >> 16) & 31) as Reg);
            for p in self
                .g
                .blocks
                .iter()
                .flat_map(|b| &b.phis)
                .filter(|p| Some(p.id) == src)
            {
                let other = p.args.iter().filter(|&&(_, v)| v == p.id).count();
                if self.g.uses[p.id as usize] as usize != other + 1
                    || !p
                        .args
                        .iter()
                        .any(|&(_, v)| self.analysis.root(v) == e.current)
                    || !p.args.iter().all(|&(_, v)| {
                        v == p.id
                            || self.analysis.root(v) == e.current
                            || self.values[v as usize] == "0"
                    })
                {
                    continue;
                }
                for &(pred, v) in &p.args {
                    if let Some(pred) = pred
                        && self.values[v as usize] == "0"
                        && self.g.steps[self.g.blocks[pred].ops.clone()]
                            .iter()
                            .any(|s| {
                                s.ins.word & 0xffff_ffe0 == 0xaa1f_03e0
                                    && s.written(p.reg) == Some(v)
                            })
                    {
                        edges.insert(
                            (self.g.blocks[pred].start, p.id),
                            format!("({})null", self.model.ty(e.element)),
                        );
                    }
                }
            }
        }
    }
    // A proven virtual receiver may be loop-carried. A numeric zero
    // boxed by a dynamic tuple does not satisfy an "is null" guard.
    // Change only this phi edge, never other uses of the zero value.
    pub(super) fn receiver_nulls(&self, edges: &mut EdgeValues) {
        if !self.g.blocks.iter().any(|b| !b.phis.is_empty()) {
            return;
        }
        // A full-width field store gives a private phi an unambiguous
        // reference demand even when the other input is a generic call.
        let receivers = self
            .g
            .steps
            .iter()
            .filter_map(|s| {
                if s.ins.flow == Flow::CallIndirect {
                    let mid = *self.analysis.calls.get(&s.ins.pc)?;
                    let f = self.model.md.methods.get(mid)?;
                    let id = self.analysis.root(s.read(0)?);
                    return (f.flags & 0x50 == 0x40).then_some((id, self.analysis.ty(id)?));
                }
                if s.ins.op != Op::Store
                    || s.ins.mnemonic != "str"
                    || crate::stack::layout(&s.ins)? != (8, 1)
                {
                    return None;
                }
                let id = s.read(reg(s.ins.operands.first()?)?)?;
                if self.g.uses[id as usize] != 1 {
                    return None;
                }
                Some((id, self.managed_access(s, 0, 8)?.1))
            })
            .collect::<HashMap<_, _>>();
        if receivers.is_empty() {
            return;
        }
        for p in self.g.blocks.iter().flat_map(|b| &b.phis) {
            let Some(name) = receivers
                .get(&p.id)
                .and_then(|&t| scalar::null_argument(self.model, t))
            else {
                continue;
            };
            for &(pred, v) in &p.args {
                if let Some(pred) = pred
                    && self.values[v as usize] == "0"
                    && self.g.steps[self.g.blocks[pred].ops.clone()]
                        .iter()
                        .rev()
                        .take(32)
                        .any(|s| {
                            s.ins.word & 0xffff_ffe0 == 0xaa1f_03e0 && s.written(p.reg) == Some(v)
                        })
                {
                    edges
                        .entry((self.g.blocks[pred].start, p.id))
                        .or_insert_with(|| format!("({name})null"));
                }
            }
        }
    }
    pub(super) fn borrowed_nulls(&self, edges: &mut EdgeValues) {
        if self.stack.reference_loads.is_empty() || self.borrowed_outputs().is_empty() {
            return;
        }
        for p in self.g.blocks.iter().flat_map(|b| &b.phis) {
            if p.reg == 0 && self.borrowed_outputs().contains(&p.id) {
                for &(pred, id) in &p.args {
                    if let Some(pred) = pred
                        && self.values[id as usize] == "0"
                    {
                        edges.insert((self.g.blocks[pred].start, p.id), "null".into());
                    }
                }
            }
        }
    }
}

// A typed stack slot describes the static reference, not the runtime
// class of the dynamic temporary. Force ordinary C# field lookup on the
// exact declaring type. In particular, a derived property or method can
// hide a base field just as a second field can.
fn declared_read(
    m: &Model<'_>,
    ty: i32,
    offset: i64,
    bytes: i64,
    value: &str,
) -> Option<(String, i32)> {
    let t = m.info(ty as u32)?;
    let d = m.md.types.get(t.definition? as usize)?;
    if t.by_ref
        || t.kind != 0x12
        || d.flags & 0x37 != 1
        || d.bitfield & 1 != 0
        || d.declaring_type >= 0
        || d.generic_container >= 0
        || d.field_count > 1024
        || offset < 16
        || d.name.is_empty()
        || ident(&d.name) != d.name
        || (!d.namespace.is_empty() && crate::model::namespace(&d.namespace) != d.namespace)
    {
        return None;
    }
    // fields() is local to d. Never name a member inherited from a
    // different declaration, or guess at a subfield of an inline record.
    let f = crate::infer::container(crate::layout::fields(m, ty)?, offset, bytes)?;
    let field = m.md.fields.get(f.number)?;
    let info = m.info(f.ty as u32)?;
    if f.width != bytes
        || f.offset != offset
        || info.by_ref
        || info.attributes & 0x57 != 6
        || field.name.is_empty()
        || ident(&field.name) != field.name
        || !(matches!((info.kind, bytes), (2 | 5, 1) | (8 | 9, 4) | (10 | 11, 8))
            || bytes == 8
                && crate::infer::reference(m, info)
                && crate::layout::closed_element(m, info))
    {
        return None;
    }
    let range = |start: u32, count: u32| Some(start as usize..start.checked_add(count)? as usize);
    let same = |name: &str| ident(name) == field.name;
    if m.md
        .fields
        .get(range(d.field_start, d.field_count)?)?
        .iter()
        .filter(|x| same(&x.name))
        .count()
        != 1
        || d.method_count != 0
            && m.md
                .methods
                .get(range(d.method_start, d.method_count)?)?
                .iter()
                .any(|x| same(&x.name))
        || d.property_count != 0
            && m.md
                .properties
                .get(range(d.property_start, d.property_count)?)?
                .iter()
                .any(|x| same(&x.name))
        || d.event_count != 0
            && m.md
                .events
                .get(range(d.event_start, d.event_count)?)?
                .iter()
                .any(|x| same(&x.name))
        || m.md
            .types
            .iter()
            .filter(|x| x.declaring_type < 0 && x.namespace == d.namespace && x.name == d.name)
            .count()
            != 1
    {
        return None;
    }
    let namespace = if d.namespace.is_empty() {
        String::new()
    } else {
        format!("{}.", d.namespace)
    };
    Some((
        format!(
            "((global::{namespace}{})(object){}).{}",
            d.name,
            guarded(value),
            field.name
        ),
        f.ty,
    ))
}

impl Writer<'_> {
    // Keep this proof local to a direct, single-register load. Do not
    // publish the receiver type to the general address solver: doing so
    // would also authorize stores, nested lvalues and ref/out arguments.
    pub(super) fn borrowed_load(
        &mut self,
        s: &Step,
        n: usize,
        bytes: i64,
    ) -> Option<(String, i32)> {
        if self.stack.borrowed_loads.is_empty() || n != 0 || s.ins.op != Op::Load {
            return None;
        }
        let mem = s.ins.memory.as_ref()?;
        let dst = s.ins.operands.first()?;
        if mem.index.is_some()
            || mem.writeback
            || !matches!(
                (s.ins.mnemonic.as_str(), dst.as_bytes().first(), bytes),
                ("ldrb" | "ldurb", Some(b'w'), 1)
                    | ("ldr" | "ldur", Some(b'w'), 4)
                    | ("ldr" | "ldur", Some(b'x'), 8)
            )
        {
            return None;
        }
        let out = s.written(reg(dst)?)?;
        let root = self.analysis.root(s.read(reg(&mem.base)?)?);
        let ty = *self.stack.borrowed_loads.get(&root)?;
        let value = self.values.get(root as usize).filter(|s| !s.is_empty())?;
        let read = declared_read(self.model, ty, mem.offset, bytes, value)?;
        let info = self.model.info(read.1 as u32)?;
        if info.kind == 2 {
            self.managed_bools.insert(out);
        } else if crate::infer::reference(self.model, info) {
            self.stack.reference_loads.insert(out);
        }
        Some(read)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn select_only_nulls_a_private_reference_return() {
        let graph = |words: &[u32]| {
            Graph::build(
                0x1000,
                &words
                    .iter()
                    .flat_map(|w| w.to_le_bytes())
                    .collect::<Vec<_>>(),
                |_| 0,
                1,
            )
            .unwrap()
        };
        let g = graph(&[0x9a9f1100, 0xd65f03c0]);
        assert_eq!(null_arm(&g.steps[0], &returned(&g), |id| id == 8), Some(2));
        assert_eq!(null_arm(&g.steps[0], &returned(&g), |_| false), None);
        for words in [
            &[0x1a9f1100, 0xd65f03c0][..],
            &[0x9a931100, 0xd65f03c0],
            &[0x9a9f1100, 0xaa0003e1, 0xd65f03c0],
        ] {
            let g = graph(words);
            assert_eq!(null_arm(&g.steps[0], &returned(&g), |_| true), None);
        }
    }

    fn input(field: u64) -> crate::input::Inputs {
        let mut elf = crate::native::tests::example();
        elf[0x480..0x48b].copy_from_slice(b"Example.dll");
        for (at, word) in [(0x688, field), (0x698, 0x0012_0000), (0x6a8, 0x0001_0000)] {
            elf[at..at + 8].copy_from_slice(&word.to_le_bytes());
        }
        crate::input::Inputs {
            elf,
            metadata: crate::metadata::tests::fixture(31, 4),
        }
    }
    fn model<'a>(data: &'a crate::input::Inputs) -> Model<'a> {
        let mut m = Model::load(data).unwrap();
        let d = &mut m.md.types[0];
        d.name = "Base".into();
        d.namespace = "Examples".into();
        d.flags = 1;
        d.bitfield = 0;
        d.byval_type = 1;
        d.generic_container = -1;
        d.declaring_type = -1;
        d.field_start = 0;
        d.field_count = 1;
        d.property_count = 0;
        d.event_count = 0;
        d.method_start = 0;
        d.method_count = 1;
        m.md.fields[0].name = "Count".into();
        m.md.fields[0].type_index = 0;
        let f = &mut m.md.methods[0];
        f.name = "Read".into();
        f.flags = 6;
        f.return_type = 2;
        f.generic_container = -1;
        f.parameters.clear();
        m
    }
    #[test]
    fn unsealed_borrow_is_read_through_its_exact_declaration_only() {
        let data = input(0x0008_0006);
        let mut m = model(&data);
        let read = |m: &Model<'_>| declared_read(m, 1, 16, 4, "tmp");
        assert_eq!(
            read(&m),
            Some(("((global::Examples.Base)(object)tmp).Count".into(), 0))
        );
        assert_eq!(declared_read(&m, 1, 16, 1, "tmp"), None);
        assert_eq!(declared_read(&m, 1, 17, 4, "tmp"), None);
        m.md.methods[0].name = "Count".into();
        assert_eq!(read(&m), None);
        m.md.methods[0].name = "Read".into();
        m.md.properties.clear();
        m.md.properties.push(crate::metadata::PropertyDef {
            name: "Count".into(),
            get: 0,
            set: -1,
            attributes: 0,
            token: 0,
        });
        m.md.types[0].property_start = 0;
        m.md.types[0].property_count = 1;
        assert_eq!(read(&m), None);
        m.md.types[0].property_count = 0;
        m.md.types[0].declaring_type = 0;
        assert_eq!(read(&m), None);
        m.md.types[0].declaring_type = -1;
        m.md.types.push(m.md.types[0].clone());
        assert_eq!(read(&m), None);
        for flags in [0x0008_0001, 0x0008_0016, 0x2008_0006, 0x000c_0006] {
            let data = input(flags);
            assert_eq!(read(&model(&data)), None);
        }
    }
    #[test]
    fn borrowed_field_read_never_enables_stores_or_address_projection() {
        let data = input(0x0008_0006);
        let m = model(&data);
        let words = [
            0xf94007e8u32, // ldr x8,[sp,#8]
            0xb9401109,    // ldr w9,[x8,#16]
            0x91004101,    // add x1,x8,#16
            0xb900110a,    // str w10,[x8,#16]
            0xb9401509,    // ldr w9,[x8,#20]
            0xd65f03c0,
        ];
        let bytes = words
            .into_iter()
            .flat_map(u32::to_le_bytes)
            .collect::<Vec<_>>();
        let g = Graph::build(0x1000, &bytes, |_| 1, 0).unwrap();
        let facts = crate::usage::Facts::default();
        let a = crate::infer::Analysis::new(&g, &m, 0, &facts);
        let mut w = Writer::new(&m, &g, 0, facts, a);
        let reload = g.steps[0].written(8).unwrap();
        w.values[reload as usize] = "tmp".into();
        assert!(w.borrowed_load(&g.steps[1], 0, 4).is_none());
        w.stack.borrowed_loads.insert(reload, 1);
        assert!(w.borrowed_load(&g.steps[1], 0, 4).is_some());
        assert!(w.borrowed_load(&g.steps[3], 0, 4).is_none());
        assert!(w.borrowed_load(&g.steps[4], 0, 4).is_none());
        assert!(w.analysis.ty(reload).is_none());
        let address = g.steps[2].written(1).unwrap();
        assert!(
            w.analysis
                .reference_access(&m, address, m.info(0).unwrap())
                .is_none()
        );
    }
}
