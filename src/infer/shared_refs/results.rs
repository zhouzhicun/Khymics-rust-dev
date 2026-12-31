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

fn valid_frame([sp, a, b]: [i64; 3], [x, y]: &[Buffer; 2], delayed: impl FnOnce() -> bool) -> bool {
    let fits = |p: i64, t: &Buffer| {
        t.size > 0 && t.align > 0 && p % t.align == 0 && p >= sp && p <= -t.size
    };
    fits(a, x)
        && fits(b, y)
        && (a + x.size <= b || b + y.size <= a || (a < b && b + y.size <= a + x.size && delayed()))
}

// A fully shared callee can keep X1 private until a final memcpy from
// its own stack. In that case the assignment already emitted by the
// caller has the required sequencing even for reused receiver storage.
fn delayed_copy(g: &Graph, helper: impl Fn(u64) -> Option<&'static str>) -> bool {
    // Entry X1 -> callee-saved Xn -> X0 -> imported copy. Reject
    // truncation, escaping uses, and phis with differing incoming values.
    let user = |id: Id| {
        if g.uses[id as usize] != 1 {
            return None;
        }
        g.steps
            .iter()
            .find(|s| s.inputs.iter().any(|&(_, v)| id == v))
    };
    let Some(save) = user(1) else { return false };
    let saved = save.ins.word & 31;
    if !(19..=28).contains(&saved) || save.ins.word != 0xaa0103e0 | saved {
        return false;
    }
    let Some(dst) = save.written(saved as u8).and_then(user) else {
        return false;
    };
    if dst.ins.word != 0xaa0003e0 | saved << 16 {
        return false;
    }
    let Some(copy) = dst.written(0).and_then(user) else {
        return false;
    };
    let Flow::Call(addr) = copy.ins.flow else {
        return false;
    };
    if !matches!(helper(addr), Some("memcpy" | "memmove")) || dst.written(0) != copy.read(0) {
        return false;
    }
    let definition = |id| {
        g.steps
            .iter()
            .find(|s| s.outputs.iter().any(|&(_, v)| id == v))
    };
    let Some(source) = copy.read(1).and_then(definition) else {
        return false;
    };
    let reg = (source.ins.word >> 16) & 31;
    if source.ins.word != 0xaa0003e1 | reg << 16 {
        return false;
    }
    let Some(base) = source.read(reg as u8).and_then(definition) else {
        return false;
    };
    // The source must be the dynamic stack allocation for the very
    // same byte count. Track SSA operands rather than register numbers.
    // sub tmp,old_sp,rounded; mov sp,tmp
    let op = base.ins.word;
    if op & 0xffe0_fc1f != 0xcb00_0000 | reg
        || !g.steps.iter().any(|s| {
            s.ins.pc == base.ins.pc + 4
                && s.ins.word == 0x9100001f | reg << 5
                && s.read(reg as u8) == source.read(reg as u8)
        })
    {
        return false;
    }
    // The zero-extended 32-bit byte count plus 15 fits in 33 bits.
    // Both 33-bit and 64-bit AND masks implement round_up(count, 16).
    let input = |s: &Step, shift: u32| s.read(((s.ins.word >> shift) & 31) as u8);
    let Some(old_sp) = input(base, 5).and_then(definition) else {
        return false;
    };
    let Some(aligned) = input(base, 16).and_then(definition) else {
        return false;
    };
    if old_sp.ins.word & !31 != 0x910003e0
        || !matches!(aligned.ins.word & !1023, 0x927c7000 | 0x927cec00)
    {
        return false;
    }
    let Some(padded) = input(aligned, 5).and_then(definition) else {
        return false;
    };
    let Some(len) = copy.read(2).and_then(definition) else {
        return false;
    };
    if padded.ins.word & !1023 != 0x91003c00
        || len.ins.word & 0xffe0ffff != 0xaa0003e2
        || input(padded, 5) != input(len, 16)
        || !input(len, 16)
            .and_then(definition)
            .is_some_and(|d| d.ins.word & 0xffc00000 == 0xb9400000)
    {
        return false;
    }
    // Require one commit on every returning path. After it, allow only
    // stack/frame restoration and the stack protector, never user code.
    let mut seen = vec![None; g.blocks.len()];
    let mut pending = vec![(0, false)];
    let mut returned = false;
    while let Some((idx, mut done)) = pending.pop() {
        if let Some(prev) = seen[idx] {
            if prev != done {
                return false;
            }
            continue;
        }
        seen[idx] = Some(done);
        let b = &g.blocks[idx];
        for s in &g.steps[b.ops.clone()] {
            if (s.ins.op == Op::Opaque && s.ins.word & !31 != 0xd53bd040)
                || s.ins.flow == Flow::JumpIndirect
            {
                return false;
            }
            if done {
                match s.ins.flow {
                    Flow::Return => returned = true,
                    Flow::Call(pc)
                        if helper(pc) == Some("__stack_chk_fail")
                            && s.ins.pc == g.steps[b.ops.end - 1].ins.pc
                            && b.edges.is_empty() => {}
                    Flow::Conditional(_) if s.ins.mnemonic == "b.ne" => (),
                    Flow::Next
                        if s.ins.op == Op::Load
                            && s.ins.memory.as_ref().is_some_and(|mem| {
                                (matches!(mem.base.as_str(), "x29" | "sp")
                                    || crate::graph::reg(&mem.base)
                                        .and_then(|r| s.read(r))
                                        .and_then(definition)
                                        .is_some_and(|d| d.ins.word & !31 == 0xd53bd040))
                                    && mem.index.is_none()
                            })
                            || s.ins.mnemonic == "cmp"
                            || s.ins.word == 0x910003bf => {}
                    _ => return false,
                }
            } else if s.ins.pc == copy.ins.pc {
                done = true;
            } else if s.ins.flow == Flow::Return {
                return false;
            }
        }
        for edge in &b.edges {
            let Some(&next) = g.index.get(edge) else {
                return false;
            };
            pending.push((next, done));
        }
    }
    returned
}

// matching_copy has already bounded the whole function to 2048 bytes.
// Use known call masks only. This pass never follows further callees.
fn final_copy(m: &Model<'_>, target: u64) -> Option<bool> {
    let end = m.native.function_frame(target)?.end;
    let bytes = m.native.bytes_at(target, (end - target) as usize)?;
    let g = Graph::build_with_islands(
        target,
        bytes,
        |pc| m.call_mask(pc),
        0,
        |pc| {
            m.helpers
                .get(&pc)
                .is_some_and(|h| h.name == "__stack_chk_fail")
        },
        |_| None,
    )
    .ok()?;
    Some(delayed_copy(&g, |pc| m.helpers.get(&pc).map(|h| h.name)))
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
        let mut delayed = HashMap::new();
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
                    .is_some_and(|&frame| {
                        valid_frame(frame, buffers, || {
                            *delayed
                                .entry(target)
                                .or_insert_with(|| final_copy(m, target) == Some(true))
                        })
                    })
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
    fn only_a_final_copy_can_commit_a_reused_result() {
        // Save X1. Allocate a 16-byte aligned buffer using an unsigned size, then copy back.
        let ok = [
            0xaa0103f3u32,
            0xb940fd54,
            0x910003ea,
            0x91003e8b,
            0x927c716b,
            0xcb0b0155,
            0x910002bf,
            0xaa1503e1,
            0xaa1303e0,
            0xaa1403e2,
            0x94000100,
            0xd65f03c0,
        ];
        let check = |w: &[u32], name: &'static str| {
            let bytes = w.iter().flat_map(|w| w.to_le_bytes()).collect::<Vec<_>>();
            let g = Graph::build(0x1000, &bytes, |_| 0xff, 0).unwrap();
            delayed_copy(&g, |_| Some(name))
        };
        assert!(check(&ok, "memcpy"));
        assert!(!check(&ok, "memset"));
        for (i, word) in [
            (2, 0xaa0a03ea), // origin is not SP
            (9, 0xaa1203e2), // different copy length
            (3, 0x91003a8b), // insufficient rounding
            (0, 0x2a0103f3), // truncated destination
            (7, 0xaa1303e1), // the result escapes as the copy source
            (7, 0xaa0403e1), // source does not originate on the stack
            (8, 0xaa1203e0), // a different destination
            (9, 0xaa1303e2), // extra argument uses the destination
        ] {
            let mut bad = ok;
            bad[i] = word;
            assert!(!check(&bad, "memcpy"), "{word:x}");
        }
        for before in [0xf900027f, 0xb4000160] {
            // Publish through the saved pointer early, or jump over the copy.
            let mut bad = ok.to_vec();
            bad.insert(1, before);
            assert!(!check(&bad, "memcpy"), "{before:x}");
        }
        for after in [0xf900001f, 0x97fffff0, 0x17fffffd] {
            let mut bad = ok.to_vec();
            bad.insert(11, after);
            assert!(!check(&bad, "memcpy"), "{after:x}");
        }
    }

    #[test]
    fn reused_storage_requires_a_delayed_write_and_both_buffers_in_frame() {
        let area = |size| Buffer {
            ty: String::new(),
            size,
            align: 8,
        };
        let proof = |sp, p, q| valid_frame([sp, p, q], &[area(24), area(8)], || false);
        assert!(proof(-32, -32, -8));
        let delayed = |a, b| valid_frame([-48, a, b], &[area(24), area(8)], || true);
        assert!(delayed(-32, -16));
        assert!(!delayed(-32, -32));
        assert!(!delayed(-32, -12));
        assert!(!delayed(-16, -8));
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
