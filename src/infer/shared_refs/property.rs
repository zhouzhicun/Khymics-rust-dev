//! Exact registered instance, full method body, and a local MethodInfo*
//! must all agree before treating a native boolean test as a property.
use super::*;
use crate::graph::MEM;

pub(crate) struct Predicate {
    pub owner: String,
    pub property: usize,
    pub metadata: Id,
}

fn boolean_use(g: &Graph, s: &Step, next: &Step) -> bool {
    let Some(out) = s.written(0) else {
        return false;
    };
    let word = next.ins.word;
    g.uses[out as usize] == 1
        && next.read(0) == Some(out)
        && (word & 0xfef8001f == 0x36000000 || word & 0xfe00001f == 0x34000000)
        && s.outputs
            .iter()
            .all(|&(r, id)| r == 0 || r == MEM || g.uses[id as usize] == 0)
}

fn getter(m: &Model<'_>, mid: usize) -> Option<usize> {
    declared_getter(m, mid, 2)
}
pub(super) fn declared_getter(m: &Model<'_>, mid: usize, kind: u8) -> Option<usize> {
    let f = m.md.methods.get(mid)?;
    let d = m.md.types.get(f.declaring_type as usize)?;
    let t = m.info(f.return_type as u32)?;
    if f.flags & 0xc57 != 0x806
        || f.impl_flags & 0x20 != 0
        || f.generic_container != -1
        || !f.parameters.is_empty()
        || t.by_ref
        || t.kind != kind
        || d.generic_container < 0
        || d.bitfield & 3 != 1
    {
        return None;
    }
    let index = u32::try_from(mid).ok()?.checked_sub(d.method_start)?;
    if index >= d.method_count {
        return None;
    }
    let start = d.property_start as usize;
    let props =
        m.md.properties
            .get(start..start.checked_add(d.property_count as usize)?)?;
    let mut list = props
        .iter()
        .enumerate()
        .filter(|(_, p)| u32::try_from(p.get).ok() == Some(index));
    let (i, p) = list.next()?;
    if list.next().is_some()
        || f.name.strip_prefix("get_") != Some(&p.name)
        || p.name.is_empty()
        || crate::model::ident(&p.name) != p.name
    {
        return None;
    }
    Some(start + i)
}

impl Analysis {
    pub(crate) fn bind_predicates(&mut self, g: &Graph, m: &Model<'_>, facts: &Facts) {
        if !matches!(m.md.version, 27 | 29 | 31 | 39)
            || !facts.fixed_specs.iter().any(|id| {
                facts
                    .specs
                    .get(id)
                    .is_some_and(|s| m.property_sources.contains_key(s))
            })
        {
            return;
        }
        let frames = std::cell::OnceCell::new();
        let mut proofs = HashMap::new();
        for block in &g.blocks {
            let steps = &g.steps[block.ops.clone()];
            for (i, pair) in steps.windows(2).enumerate().skip(1) {
                let s = &pair[0];
                let Flow::Call(target) = s.ins.flow else {
                    continue;
                };
                let Some(meta) = s.read(1) else {
                    continue;
                };
                let pc = s.ins.pc;
                if !facts.fixed_specs.contains(&meta)
                    || g.uses[meta as usize] != 1
                    || s.ins.word >> 26 != 0x25
                    || s.read(0).is_none()
                    || s.inputs.iter().any(|&(r, _)| !matches!(r, 0 | 1 | MEM))
                    || self.calls.contains_key(&pc)
                    || self.specialized.contains_key(&pc)
                    || facts.init.contains(&target)
                    || !m.unregistered(target)
                    || !boolean_use(g, s, &pair[1])
                    || !local_info(g, &steps[..i], s, meta, 1)
                {
                    continue;
                }
                let (Some(&mid), Some(&spec)) = (facts.methods.get(&meta), facts.specs.get(&meta))
                else {
                    continue;
                };
                let Some((property, receiver)) = proofs
                    .entry((spec, mid, target))
                    .or_insert_with(|| {
                        let src = *m.property_sources.get(&spec)?;
                        let property = getter(m, mid)?;
                        if src == 0 || !matching_copy(m, mid, src, target, true)? {
                            return None;
                        }
                        let (owner, _) = crate::layout::receiver_storage(m, mid, spec)?;
                        Some((property, owner))
                    })
                    .as_ref()
                else {
                    continue;
                };
                if frames
                    .get_or_init(|| stack::argument_capacity(g, 0))
                    .get(&pc)
                    .is_some_and(|&cap| cap >= receiver.size && cap % receiver.align == 0)
                {
                    self.predicates.insert(
                        pc,
                        Predicate {
                            owner: receiver.ty.clone(),
                            property: *property,
                            metadata: meta,
                        },
                    );
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::input::Inputs;
    use crate::metadata::PropertyDef;
    #[test]
    fn branch_needs_boolean_low_bit_and_no_live_clobbers() {
        let valid = |branch: u32, ret: u128| {
            let bytes = [0x94000100u32, branch, 0xd503201f, 0xf94003fe, 0xd65f03c0]
                .into_iter()
                .flat_map(u32::to_le_bytes)
                .collect::<Vec<_>>();
            let g = Graph::build(0x1000, &bytes, |_| 3, ret).unwrap();
            boolean_use(&g, &g.steps[0], &g.steps[1])
        };
        for op in [0x37000040, 0x36000040, 0x34000040, 0x35000040] {
            assert!(valid(op, 0));
            assert!(!valid(op | 1, 0));
            assert!(!valid(op, 1)); // another use of w0
            assert!(!valid(op, 2)); // x1 escapes
        }
        assert!(!valid(0x37080040, 0)); // bit 1
        assert!(!valid(0xb4000040, 0)); // x0
    }
    #[test]
    fn getter_requires_a_unique_matching_declared_property() {
        let mut elf = crate::native::tests::example();
        elf[0x480..0x48b].copy_from_slice(b"Example.dll");
        elf[0x688..0x690].copy_from_slice(&0x20000u64.to_le_bytes());
        let inputs = Inputs {
            elf,
            metadata: crate::metadata::tests::fixture(31, 4),
        };
        let mut m = Model::load(&inputs).unwrap();
        let d = &mut m.md.types[0];
        d.method_start = 0;
        d.method_count = 1;
        d.property_start = 0;
        d.property_count = 1;
        d.bitfield = 1;
        d.generic_container = 0;
        let f = &mut m.md.methods[0];
        f.name = "get_Ready".into();
        f.flags = 0x886;
        f.impl_flags = 0;
        f.return_type = 0;
        f.generic_container = -1;
        f.parameters.clear();
        m.md.properties = vec![PropertyDef {
            name: "Ready".into(),
            get: 0,
            set: -1,
            attributes: 0,
            token: 0,
        }];
        assert_eq!(getter(&m, 0), Some(0));
        m.md.properties[0].get = -1;
        assert_eq!(getter(&m, 0), None);
        m.md.properties[0].get = 0;
        m.md.methods[0].flags |= 16;
        assert_eq!(getter(&m, 0), None);
        m.md.methods[0].flags = 0x886;
        m.md.properties[0].name = "Other".into();
        assert_eq!(getter(&m, 0), None);
        m.md.properties[0].name = "Ready".into();
        m.md.properties.push(m.md.properties[0].clone());
        m.md.types[0].property_count = 2;
        assert_eq!(getter(&m, 0), None);
    }
}
