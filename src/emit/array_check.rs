//! A covariant array store uses the runtime element class, even when the
//! declared array type is object[]. Keep the null and mismatch branches.
use super::*;
use crate::{graph::Block, guard::class::pointer, helpers::Helper};

pub(super) const MISMATCH: Helper =
    Helper::new("il2cpp_codegen_get_array_type_mismatch_exception", 0, true);

pub(super) fn receiver(array: &str) -> String {
    if array.starts_with("__x")
        && array
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || b == b'_')
    {
        format!("((object[]){array})")
    } else {
        format!("((object[])(object)({array}))")
    }
}

pub(super) fn stored_object(value: String, fixed: bool) -> String {
    match value.as_str() {
        "0" | "null" => "null".into(),
        // With a constant index the compiler binds stelem.ref directly.
        // The ordinary implicit conversion to object preserves the box.
        _ if fixed => value,
        _ => format!("(object)({value})"),
    }
}

fn check(
    g: &Graph,
    b: &Block,
    offset: i64,
    helper: impl Fn(u64) -> Option<Helper>,
) -> Option<(Id, Reg, Id, Id)> {
    let [setup @ .., call, branch] = &g.steps[b.ops.clone()] else {
        return None;
    };
    if !matches!(branch.ins.word & 0xff00_001f, 0xb400_0000 | 0xb500_0000) {
        return None;
    }
    let Flow::Call(target) = call.ins.flow else {
        return None;
    };
    if helper(target) != Some(Helper::new("il2cpp_codegen_isinst", 2, true)) {
        return None;
    }
    let out = call.written(0)?;
    if branch.read(0) != Some(out) || g.uses[out as usize] != 1 {
        return None;
    }
    let [taken, fall] = b.edges.as_slice() else {
        return None;
    };
    if taken == fall {
        return None;
    }
    let fail = if branch.ins.word >> 24 == 0xb4 {
        taken
    } else {
        fall
    };
    let block = &g.blocks[*g.index.get(fail)?];
    let Flow::Call(factory) = g.steps.get(block.ops.clone())?.first()?.ins.flow else {
        return None;
    };
    if helper(factory) != Some(MISMATCH) {
        return None;
    }
    let mem = call.read(MEM)?;
    // Fold only two private pointer loads in the same memory version.
    // Any interleaved operation must be a full register copy.
    let mut loads = setup
        .iter()
        .rev()
        .take(8)
        .filter(|s| s.ins.word & 0xffe0_ffe0 != 0xaa00_03e0);
    let element = loads.next()?;
    let class = loads.next()?;
    let (a, base, 0) = pointer(class)? else {
        return None;
    };
    let (t, src, field) = pointer(element)?;
    if field != offset
        || src != a
        || call.read(1) != Some(t)
        || class.read(MEM) != Some(mem)
        || element.read(MEM) != Some(mem)
        || g.uses[a as usize] != 1
        || g.uses[t as usize] != 1
    {
        return None;
    }
    Some((base, reg(&class.ins.memory.as_ref()?.base)?, a, t))
}

// Inline a private exception only when the throw follows directly,
// apart from clearing the hidden context. Never duplicate a factory.
pub(super) fn immediate_raise(g: &Graph, at: usize, raise: impl Fn(u64) -> bool) -> Option<Id> {
    let call = g.steps.get(at)?;
    let id = call.written(0)?;
    if g.uses[id as usize] != 1 {
        return None;
    }
    let i = g.blocks.partition_point(|b| b.ops.end <= at);
    let rest = g.steps.get(at + 1..g.blocks.get(i)?.ops.end)?;
    let next = match rest {
        [zero, throw, ..] if zero.ins.word == 0xaa1f_03e1 => throw,
        [throw, ..] => throw,
        _ => return None,
    };
    let Flow::Call(target) = next.ins.flow else {
        return None;
    };
    (next.read(0) == Some(id) && next.read(MEM) == Some(call.written(MEM)?) && raise(target))
        .then_some(id)
}

impl Writer<'_> {
    pub(super) fn private_exception(&self) -> Option<Id> {
        if self.model.keep_fallthrough {
            return None;
        }
        immediate_raise(self.g, self.at, |t| {
            self.model.helpers.get(&t).is_some_and(|h| {
                !h.returns
                    && matches!(
                        h.name,
                        "il2cpp_raise_exception"
                            | "il2cpp_codegen_raise_exception"
                            | "il2cpp_codegen_raise_exception_reset_trace"
                    )
            })
        })
    }

    pub(super) fn array_test(&mut self, b: &Block) -> Option<(Id, Reg)> {
        let (array, register, class, element) =
            check(self.g, b, self.model.element_class_offset?, |target| {
                self.model.helpers.get(&target).copied()
            })?;
        if !self.reference_array(array)
            || self.consumed.contains(&class)
            || self.consumed.contains(&element)
        {
            return None;
        }
        self.consumed.extend([class, element]);
        Some((array, register))
    }

    pub(super) fn test_element(&mut self, s: &Step, (array, register): (Id, Reg), c: &mut Code) {
        let array = self
            .values
            .get(array as usize)
            .filter(|s| !s.is_empty())
            .cloned()
            .unwrap_or_else(|| format!("Native.Input(\"{}\")", name(register)));
        let value = self.get(s, 0);
        let value = if value == "0" { "null" } else { &value };
        let text = format!(
            "((object)({array})).GetType().GetElementType().IsInstanceOfType((object)({value}))"
        );
        let result = s.written(0).expect("verified isinst result");
        self.managed_bools.insert(result);
        self.assign_value(s, 0, text, Some("bool"), c);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn static_reference_slot_keeps_the_object_but_dynamic_indices_need_a_cast() {
        assert_eq!(receiver("__x0_41"), "((object[])__x0_41)");
        assert_eq!(receiver("__x0_41 + 8"), "((object[])(object)(__x0_41 + 8))");
        for fixed in [true, false] {
            assert_eq!(stored_object("0".into(), fixed), "null");
        }
        assert_eq!(stored_object("boxed".into(), true), "boxed");
        assert_eq!(stored_object("boxed".into(), false), "(object)(boxed)");
    }

    const CODE: [u32; 10] = [
        0xf9400268, // ldr x8,[x19]
        0xaa1403e0, // mov x0,x20
        0xf9402101, // ldr x1,[x8,#64]
        0x9400003d, // bl isinst
        0xb4000040, // cbz x0,fail
        0xd65f03c0, // ret
        0x9400007a, // fail: bl factory
        0xaa1f03e1, // mov x1,xzr
        0x940000b8, // bl raise
        0xd65f03c0,
    ];

    fn graph(code: [u32; 10]) -> Graph {
        let bytes: Vec<_> = code.into_iter().flat_map(u32::to_le_bytes).collect();
        Graph::build(0, &bytes, |pc| if pc == 0x200 { 0 } else { 3 }, 0).unwrap()
    }

    fn recognizes(g: &Graph, offset: i64) -> bool {
        check(g, &g.blocks[0], offset, |pc| match pc {
            0x100 => Some(Helper::new("il2cpp_codegen_isinst", 2, true)),
            0x200 => Some(MISMATCH),
            _ => None,
        })
        .is_some()
    }

    #[test]
    fn array_guard_needs_both_helpers_and_private_pointer_reads() {
        let g = graph(CODE);
        assert!(recognizes(&g, 64), "{}", g.dump());
        assert!(!recognizes(&g, 72));
        for (at, word) in [
            (0, 0xf9400668), // interior pointer
            (1, 0xaa0803e0), // class used as a second argument
            (1, 0xf9000274), // intervening write
            (2, 0xb9402101), // 32-bit load
            (2, 0xf9402121), // different base
            (3, 0x9400003e), // unrelated call
            (4, 0x34000040), // only low word tested
            (4, 0xb5000040), // exception on success
            (6, 0x9400007b), // different factory
        ] {
            let mut code = CODE;
            code[at] = word;
            assert!(!recognizes(&graph(code), 64), "{word:08x}");
        }
    }

    #[test]
    fn array_exception_cannot_move_over_effects_or_across_blocks() {
        let g = graph(CODE);
        let inline = |g: &Graph| immediate_raise(g, 6, |pc| pc == 0x300);
        assert_eq!(inline(&g), g.steps[6].written(0));
        assert!(inline(&g).is_some());
        assert!(immediate_raise(&g, 6, |_| false).is_none());
        for word in [0xf9000260, 0xaa0003e1, 0x14000001] {
            let mut code = CODE;
            code[7] = word;
            assert!(inline(&graph(code)).is_none());
        }
    }
}
