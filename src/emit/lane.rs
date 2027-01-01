//! Project one FP use of a captured raw stack word. A use of the same SSA
//! at another width, a call or a whole-vector store still sees the raw word.
use super::*;

pub(super) fn projection(
    name: &str,
    word: u8,
    kind: &str,
    index: u8,
    split: bool,
) -> Option<String> {
    let raw = match word {
        128 => "global::System.UInt128",
        64 => "ulong",
        _ => return None,
    };
    let (width, ty, conv) = match kind {
        "s" => (32, "int", "Int32BitsToSingle"),
        "d" => (64, "long", "Int64BitsToDouble"),
        _ => return None,
    };
    if index >= word / width {
        return None;
    }
    let (bits, offset) = if word == 128 && split {
        let part = 1 + index * width / 64;
        (
            format!("(((ulong, ulong)){name}).Item{part}"),
            index * width % 64,
        )
    } else {
        (format!("({raw}){name}"), index * width)
    };
    let shift = if offset == 0 {
        String::new()
    } else {
        format!(" >> {offset}")
    };
    Some(format!(
        "global::System.BitConverter.{conv}(unchecked(({ty})({bits}{shift})))"
    ))
}

impl Writer<'_> {
    pub(super) fn raw_lane(&self, s: &Step, r: Reg, kind: &str, index: u8) -> Option<String> {
        if self.raw_q_words.is_empty() && self.raw_d_words.is_empty() {
            return None;
        }
        let id = s.read(r)?;
        let bits = if self.raw_q_words.contains(&id) {
            128
        } else if self.raw_d_words.contains(&id) && kind == "s" {
            64
        } else {
            return None;
        };
        // Only read a previously materialized register. Never duplicate
        // a memory operation or reinterpret a managed FP field as bits.
        let name = ident_of(r, id);
        if self.values.get(id as usize)? != &name {
            return None;
        }
        projection(&name, bits, kind, index, self.model.split_q_words)
    }

    pub(super) fn fp_element(&self, s: &Step, r: Reg, kind: &str, index: u8) -> Option<String> {
        let op = s.ins.mnemonic.as_str();
        let dest = s.ins.operands.first()?;
        if !matches!(
            op,
            "fadd" | "fsub" | "fmul" | "fdiv" | "fmla" | "fmls" | "ins" | "dup"
        ) || !dest.starts_with(['s', 'd', 'v'])
        {
            return None;
        }
        if let Some(value) = self.raw_lane(s, r, kind, index) {
            return Some(value);
        }
        // Each HFA component is already an FP scalar in its own register.
        // Only the exact low element is identical to that managed value.
        if index != 0 {
            return None;
        }
        let id = s.read(r)?;
        let (group, part) = self.parts.get(&id)?;
        let (ty, _) = self.aggregates.get(group)?;
        let (width, count) = self.model.hfa(*ty)?;
        (*part < count && matches!((kind, width), ("s", 32) | ("d", 64))).then(|| self.get(s, r))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn vector_projection_is_bounded_and_bitwise() {
        for (word, kind, width) in [(128, "s", 32), (128, "d", 64), (64, "s", 32)] {
            for i in 0..word / width {
                let expr = projection("value", word, kind, i, false).unwrap();
                assert!(expr.contains("BitsTo") && expr.contains("unchecked"));
                if i > 0 {
                    assert!(expr.contains(&format!(" >> {}", i * width)))
                }
                assert_eq!(expr.matches("value").count(), 1);
                if word == 128 {
                    let v = projection("Read()", word, kind, i, true).unwrap();
                    assert!(v.contains(&format!(".Item{}", 1 + i * width / 64)), "{v}");
                    assert_eq!(v.contains(" >> 32"), i * width % 64 == 32);
                    assert_eq!(v.matches("Read()").count(), 1);
                    assert!(!v.contains("UInt128"));
                }
            }
            assert!(projection("word", word, kind, word / width, false).is_none());
        }
        assert!(projection("word", 32, "s", 0, false).is_none());
        assert!(projection("word", 128, "h", 0, false).is_none());
    }

    #[test]
    fn unused_vector_chains_stop_at_loads_shared_values_and_unknown_consumers() {
        fn graph(words: &[u32], ret: u128) -> Graph {
            let bytes = words
                .iter()
                .copied()
                .flat_map(u32::to_le_bytes)
                .collect::<Vec<_>>();
            Graph::build(0x4000, &bytes, |_| 0, ret).unwrap()
        }
        // ldr q1,[x0]; fmul v0.2s,v1.2s,v2.2s; fadd v4.2s,v0.2s,v3.2s
        let stack = crate::stack::Plan::default();
        let vector_uses = |g: &Graph, dead: &mut std::collections::HashSet<_>| {
            vector_uses(g, &stack, &mut Default::default(), dead)
        };
        let mut dead = std::collections::HashSet::new();
        let words = [0x3dc00001, 0x2e22dc20, 0x0e23d404, 0xd65f03c0];
        let g = graph(&words, 0);
        vector_uses(&g, &mut dead);
        assert_eq!(
            dead,
            std::collections::HashSet::from([
                g.steps[1].written(V0).unwrap(),
                g.steps[2].written(V0 + 4).unwrap()
            ])
        );
        dead.clear();
        let live = graph(&words, bit(V0 + 4));
        vector_uses(&live, &mut dead);
        assert!(dead.is_empty());
        // str q0,[x0] keeps the product live even if the addition is dead.
        let shared = graph(&[words[1], words[2], 0x3d800000, 0xd65f03c0], 0);
        vector_uses(&shared, &mut dead);
        assert_eq!(
            dead,
            std::collections::HashSet::from([shared.steps[1].written(V0 + 4).unwrap()])
        );
        dead.clear();
        // MOV .8b is not a full-register copy and uses the opaque fallback.
        let partial = graph(&[words[1], 0x0ea01c03, 0xd65f03c0], 0);
        vector_uses(&partial, &mut dead);
        assert!(dead.is_empty());
        // INS v0.d[1],v0.d[0] consumes the same SSA value twice.
        let repeated = graph(&[words[1], 0x6e180400, 0xd65f03c0], bit(V0));
        let uses = vector_uses(&repeated, &mut dead);
        let product = repeated.steps[0].written(V0).unwrap();
        assert_eq!(repeated.uses[product as usize], 1);
        assert!(uses.contains(&product) && dead.is_empty());
    }

    #[test]
    fn private_stack_argument_records_scalar_producer_before_copy() {
        let mut elf = crate::native::tests::example();
        elf[0x480..0x48b].copy_from_slice(b"Example.dll");
        let mut put = |p: usize, x: u64| elf[p..p + 8].copy_from_slice(&x.to_le_bytes());
        put(0x688, 0x000c_0000);
        put(0x698, 0x0008_0000);
        put(0x690, 0);
        let input = crate::input::Inputs {
            elf,
            metadata: crate::metadata::tests::fixture(31, 4),
        };
        let mut m = Model::load(&input).unwrap();
        let mut sink = m.md.methods[0].clone();
        sink.flags |= 0x10;
        sink.name = "Use".into();
        sink.parameters[0].type_index = 0;
        sink.parameters = vec![sink.parameters[0].clone(); 9];
        m.md.methods[0].flags |= 0x10;
        m.md.methods[0].parameters[0].type_index = 0;
        m.md.methods.push(sink);
        m.address_map.insert(
            0x2400,
            crate::model::AddressMethods::Single(m.md.methods.len() - 1),
        );
        let run = |op: u32, extra: u32| {
            let words = [
                0xd10083ffu32,
                op,
                0xbd0003e9,
                extra,
                0x940000fc,
                0x910083ff,
                0xd65f03c0,
            ];
            let bytes = words
                .into_iter()
                .flat_map(u32::to_le_bytes)
                .collect::<Vec<_>>();
            let g = crate::graph::Graph::build(0x2000, &bytes, |a| m.call_mask(a), 1).unwrap();
            let facts = crate::usage::analyze(&g, &m);
            let analysis = crate::infer::Analysis::new(&g, &m, 0, &facts);
            crate::emit::render(&m, &g, 0, facts, analysis).unwrap().0
        };
        let text = run(0x1e202809, 0xd503201f); // fadd s9,s0,s0
        assert!(
            text.contains(", __v9_")
                && text.matches(" + ").count() == 1
                && !text.contains("StackArg")
                && !text.contains("StackWrite"),
            "{text}"
        );
        for (op, extra) in [(0x1e602809, 0xd503201f), (0x1e202809, 0x790007ff)] {
            let text = run(op, extra);
            assert!(text.contains("Native.StackArg()"), "{text}");
        }
    }
}
