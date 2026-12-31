//! Project one FP use of a captured raw stack word. A use of the same SSA
//! at another width, a call or a whole-vector store still sees the raw word.
use super::*;

fn projection(name: &str, word: u8, kind: &str, index: u8) -> Option<String> {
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
    let shift = if index == 0 {
        String::new()
    } else {
        format!(" >> {}", index * width)
    };
    Some(format!(
        "global::System.BitConverter.{conv}(unchecked(({ty})(({raw}){name}{shift})))"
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
        projection(&name, bits, kind, index)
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
                let expr = projection("value", word, kind, i).unwrap();
                assert!(expr.contains("BitsTo") && expr.contains("unchecked"));
                if i > 0 {
                    assert!(expr.contains(&format!(" >> {}", i * width)))
                }
                assert_eq!(expr.matches("value").count(), 1);
            }
            assert!(projection("word", word, kind, word / width).is_none());
        }
        assert!(projection("word", 32, "s", 0).is_none());
        assert!(projection("word", 128, "h", 0).is_none());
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
}
