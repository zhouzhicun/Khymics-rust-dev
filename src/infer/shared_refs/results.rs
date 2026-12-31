//! Fully shared value-type instances with a variable result use
//! (unboxed receiver, result address, MethodInfo*) and return void.
use super::*;
use crate::layout::Buffer;

pub(crate) struct ResultCall {
    pub method: usize,
    pub owner: String,
    pub result: String,
    pub metadata: Id,
}

fn valid_frame([sp, a, b]: [i64; 3], [x, y]: &[Buffer; 2]) -> bool {
    let fits = |p: i64, t: &Buffer| {
        t.size > 0 && t.align > 0 && p % t.align == 0 && p >= sp && p <= -t.size
    };
    fits(a, x) && fits(b, y) && (a + x.size <= b || b + y.size <= a)
}

impl Analysis {
    pub(crate) fn bind_shared_results(&mut self, g: &Graph, m: &Model<'_>, facts: &Facts) {
        if !matches!(m.md.version, 29 | 31)
            || !facts.fixed_specs.iter().any(|id| {
                facts
                    .methods
                    .get(id)
                    .and_then(|&mid| m.fully_shared_methods.get(mid))
                    .is_some_and(|&(n, k)| n > 0 && k == 0)
            })
        {
            return;
        }
        let frames = std::cell::OnceCell::new();
        let mut bodies = HashMap::new();
        let mut layouts = HashMap::new();
        for block in &g.blocks {
            let steps = &g.steps[block.ops.clone()];
            for (i, s) in steps.iter().enumerate().skip(1) {
                let Flow::Call(target) = s.ins.flow else {
                    continue;
                };
                let Some(meta) = s.read(2) else {
                    continue;
                };
                let pc = s.ins.pc;
                if !facts.fixed_specs.contains(&meta)
                    || g.uses[meta as usize] != 1
                    || s.ins.word >> 26 != 0x25
                    || self.calls.contains_key(&pc)
                    || self.specialized.contains_key(&pc)
                    || facts.init.contains(&target)
                    || !m.unregistered(target)
                    || s.read(0).is_none()
                    || s.read(1).is_none()
                    || s.outputs
                        .iter()
                        .any(|&(r, id)| r != crate::graph::MEM && g.uses[id as usize] != 0)
                    || !local_info(g, &steps[..i], s, meta, 2)
                {
                    continue;
                }
                let (Some(&spec), Some(&mid)) = (facts.specs.get(&meta), facts.methods.get(&meta))
                else {
                    continue;
                };
                let Some(buffers) = layouts
                    .entry((spec, mid))
                    .or_insert_with(|| crate::layout::shared_buffers(m, mid, spec))
                    .as_ref()
                else {
                    continue;
                };
                if !*bodies.entry((target, mid)).or_insert_with(|| {
                    m.addresses[mid].and_then(|addr| matching_copy(m, mid, addr, target, true))
                        == Some(true)
                }) {
                    continue;
                }
                if frames
                    .get_or_init(|| stack::result_frames(g))
                    .get(&pc)
                    .is_some_and(|&frame| valid_frame(frame, buffers))
                {
                    self.shared_results.insert(
                        pc,
                        ResultCall {
                            method: mid,
                            owner: buffers[0].ty.clone(),
                            result: buffers[1].ty.clone(),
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
    use crate::{
        input::Inputs,
        metadata::{FieldDef, GenericContainer, GenericParameter},
    };
    #[test]
    fn typed_buffers_must_be_disjoint_aligned_and_fully_local() {
        let area = |size| Buffer {
            ty: String::new(),
            size,
            align: 8,
        };
        let proof = |sp, p, q| valid_frame([sp, p, q], &[area(24), area(8)]);
        assert!(proof(-32, -32, -8));
        assert!(proof(-32, -24, -32));
        assert!(!proof(-32, -32, -16));
        assert!(!proof(-32, -16, -32));
        assert!(!proof(-32, -32, 0));
        assert!(!proof(-32, -48, -16));
        assert!(!proof(-48, -47, -16));
        assert!(!proof(-32, -32, -32));
        assert!(!proof(-32, -32, -4));
    }

    #[test]
    fn frame_proof_keeps_the_receiver_and_destination_in_order() {
        let frame = |args: &[u32]| {
            let bytes = std::iter::once(0xd10103ffu32)
                .chain(args.iter().copied())
                .chain([0x94000200, 0xd65f03c0])
                .flat_map(u32::to_le_bytes)
                .collect::<Vec<_>>();
            let g = Graph::build(0x1000, &bytes, |_| 7, 0).unwrap();
            stack::result_frames(&g)
                .get(&(0x1004 + args.len() as u64 * 4))
                .copied()
        };
        let base = 0x910043e0; // x0 = sp + 16
        let dst = 0x9100c3e1; // x1 = sp + 48
        assert_eq!(frame(&[dst, base]), Some([-64, -48, -16]));
        assert_eq!(
            frame(&[base, 0x9100c3f5, 0xaa1503e1]),
            Some([-64, -48, -16])
        );
        assert_eq!(frame(&[base, 0x9100c3f5, 0x2a1503e1]), None);
        assert_eq!(frame(&[base, 0x910043e1]), None);
        assert_eq!(frame(&[base, dst, 0x94000100]), None);
        assert_eq!(frame(&[base, dst, 0xb4000042, 0x910023e0]), None);
    }

    #[test]
    fn exact_class_only_spec_can_supply_a_stripped_receiver() {
        let mut elf = crate::native::tests::example();
        elf[0x480..0x48b].copy_from_slice(b"Example.dll");
        let mut put = |p: usize, x: u64| elf[p..p + 8].copy_from_slice(&x.to_le_bytes());
        put(0x640, 0);
        put(0x648, 0xffffffff);
        put(0x670, 0x6b0);
        put(0x688, 0x110000);
        put(0x690, 0);
        put(0x698, 0x80000);
        put(0x6f0, 16);
        put(0x6f8, 0);
        put(0x6a0, 0);
        put(0x6a8, 0x130000);
        put(0x6b0, 0);
        put(0x6b8, 0x1c0000);
        let input = Inputs {
            elf,
            metadata: crate::metadata::tests::fixture(31, 4),
        };
        let mut m = Model::load(&input).unwrap();
        let d = &mut m.md.types[0];
        d.name = "Node`1".into();
        d.generic_container = 0;
        d.byval_type = 0;
        d.bitfield = 1;
        d.flags = 8;
        d.field_start = 0;
        d.field_count = 1;
        m.md.fields = vec![FieldDef {
            name: "item".into(),
            type_index: 2,
            token: 0,
        }];
        m.md.generic_containers = vec![GenericContainer {
            owner: 0,
            is_method: false,
            parameter_start: 0,
            parameter_count: 1,
        }];
        m.md.generic_parameters = vec![GenericParameter {
            owner: 0,
            number: 0,
            name: "T".into(),
            constraint_start: 0,
            constraint_count: 0,
            flags: 0,
        }];
        let f = &mut m.md.methods[0];
        f.generic_container = -1;
        f.flags = 6;
        f.impl_flags = 0;
        f.parameters.clear();
        f.return_type = 2;
        m.fully_shared_methods[0] = (1, 0);
        let check = |m: &Model<'_>| {
            crate::layout::shared_buffers(m, 0, 0).map(|v| v.map(|b| (b.ty, b.size, b.align)))
        };
        assert_eq!(
            check(&m),
            Some([("Node<object>".into(), 8, 8), ("object".into(), 8, 8)])
        );
        m.fully_shared_methods[0] = (0, 1);
        assert!(check(&m).is_none());
        m.fully_shared_methods[0] = (1, 0);
        m.md.methods[0].return_type = 3;
        assert!(check(&m).is_none()); // fixed return does not establish an indirect ABI
        m.md.methods[0].return_type = 2;
        m.md.methods[0].flags = 0x16;
        assert!(check(&m).is_none());
        m.md.methods[0].flags = 6;
        m.md.types[0].flags = 0;
        m.md.types[0].field_count = 3;
        m.md.fields.push(FieldDef {
            name: "other".into(),
            type_index: 3,
            token: 0,
        });
        m.md.fields.push(FieldDef {
            name: "word".into(),
            type_index: 1,
            token: 0,
        });
        assert_eq!(check(&m).unwrap()[0].1, 24); // 8,8,4 has an invariant footprint
        m.md.fields[1].type_index = 1;
        assert_eq!(check(&m).unwrap()[0].1, 24); // 8,4,4 can need 16 or 24 bytes
        m.md.types[0].flags = 8;
        assert_eq!(check(&m).unwrap()[0].1, 16); // sequential layout
        m.md.generic_parameters[0].owner = 1;
        assert!(check(&m).is_none());
    }
}
