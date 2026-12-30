//! Elide only the card mark already implied by a managed reference-field
//! assignment. Never consume the instructions producing its address or value.
use super::*;
use crate::{graph::Block, infer::Access};

/// Walk only exact byte-address transformations. The inputs are SSA ids, so
/// an old base updated by a pre/post-index instruction need not still occupy
/// the same register. The original memory access remains in the output.
fn same_slot(
    prior: &[Step],
    mut left: (Id, i64),
    mut right: (Id, i64),
    root: impl Fn(Id) -> Id,
) -> bool {
    left.0 = root(left.0);
    right.0 = root(right.0);
    for s in prior.iter().rev().take(256) {
        if left == right {
            return true;
        }
        if left.0 == right.0 {
            return false;
        }
        let Some(&(r, id)) = s
            .outputs
            .iter()
            .find(|(_, v)| *v == left.0 || *v == right.0)
        else {
            continue;
        };
        let ins = &s.ins;
        let (base, delta) = if ins.word & 0x9f80_0000 == 0x9100_0000
            && matches!(ins.mnemonic.as_str(), "add" | "sub")
        {
            let delta = i64::from((ins.word >> 10) & 4095) << (12 * ((ins.word >> 22) & 1));
            (
                ((ins.word >> 5) & 31) as Reg,
                if ins.mnemonic == "add" { delta } else { -delta },
            )
        } else if let Some(mem) = &ins.memory
            && mem.writeback
            && mem.index.is_none()
            && reg(&mem.base) == Some(r)
            && matches!(ins.mnemonic.as_str(), "ldr" | "str" | "ldp" | "stp")
            && !ins
                .operands
                .iter()
                .take_while(|a| !a.starts_with('['))
                .any(|a| reg(a) == Some(r))
        {
            (r, mem.offset)
        } else {
            return false;
        };
        let dst = if id == left.0 { &mut left } else { &mut right };
        let (Some(input), Some(offset)) = (s.read(base), dst.1.checked_add(delta)) else {
            return false;
        };
        *dst = (root(input), offset);
    }
    left == right
}

impl Writer<'_> {
    pub(super) fn paired_barrier(&self, block: &Block, index: usize) -> bool {
        let call = &self.g.steps[index];
        let Flow::Call(target) = call.ins.flow else {
            return false;
        };
        if !self.model.helpers.get(&target).is_some_and(|h| {
            h.name == "il2cpp_codegen_write_barrier_dirty" && h.args == 1 && !h.returns
        }) || call
            .outputs
            .iter()
            .any(|&(r, id)| r != MEM && self.g.uses[id as usize] != 0)
        {
            return false;
        }
        let (Some(slot), Some(version)) = (call.read(0), call.read(MEM)) else {
            return false;
        };
        // Stay in this block and never look past another access, call, or
        // unknown operation. Argument preparation itself is still emitted.
        let Some(store) = self.g.steps[block.ops.start..index].iter().rev().find(|s| {
            !matches!(
                s.ins.mnemonic.as_str(),
                "mov" | "movz" | "movn" | "movk" | "add" | "sub" | "nop"
            )
        }) else {
            return false;
        };
        if !matches!(store.ins.mnemonic.as_str(), "str" | "stur")
            || store.written(MEM) != Some(version)
            || !store
                .ins
                .operands
                .first()
                .is_some_and(|r| r.starts_with('x'))
            || self.stack.get(&store.ins.pc).is_some()
        {
            return false;
        }
        let Some(mem) = store.ins.memory.as_ref() else {
            return false;
        };
        let Some(r) = reg(&mem.base).filter(|&r| r < crate::graph::SP) else {
            return false;
        };
        let Some(base) = store.read(r) else {
            return false;
        };
        if mem.index.is_some()
            || (mem.post_index && !mem.writeback)
            || reg(&store.ins.operands[0]) == Some(r)
            || (mem.writeback && store.written(r).is_none())
        {
            return false;
        }
        // Pre-index accesses the new address, post-index accesses the old
        // one. same_slot also walks the base writeback definition itself.
        let offset = if mem.post_index { 0 } else { mem.offset };
        // Use the same binding and materialization checks as memory(). A raw
        // store, unknown root, array element or value field is not proof.
        // Static fields use a runtime storage pointer. A matching class or
        // field name alone cannot identify that pointer: same_slot below
        // must still prove identity with the actual address passed in x0.
        let Some(Access::Member(_, field) | Access::Static(_, field)) =
            self.analysis.access(self.model, store, 0, 8)
        else {
            return false;
        };
        if !self
            .model
            .info(field.ty as u32)
            .is_some_and(|t| crate::infer::reference(self.model, t))
            || self.managed_access(store, 0, 8).is_none()
        {
            return false;
        }
        same_slot(&self.g.steps[..index], (base, offset), (slot, 0), |id| {
            self.analysis.root(id)
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{helpers::Helper, infer::Analysis, input::Inputs};

    const DIRTY: Helper = Helper {
        name: "il2cpp_codegen_write_barrier_dirty",
        args: 1,
        returns: false,
    };
    fn source(sequence: &[u32], helper: Option<Helper>, reference: bool, live: bool) -> String {
        fixture(sequence, helper, reference, live, false)
    }
    fn fixture(
        sequence: &[u32],
        helper: Option<Helper>,
        reference: bool,
        live: bool,
        static_field: bool,
    ) -> String {
        let mut elf = crate::native::tests::example();
        elf[0x480..0x48b].copy_from_slice(b"Example.dll");
        // Three type slots for System.Object, this class and Int64.
        elf[0x698..0x6a0].copy_from_slice(&0x120000u64.to_le_bytes());
        elf[0x6a8..0x6b0].copy_from_slice(&0x0a0000u64.to_le_bytes());
        if static_field {
            elf[if reference { 0x688 } else { 0x6a8 }] |= 0x10; // FIELD_ATTRIBUTE_STATIC
            elf[0x780..0x788].copy_from_slice(&0x2000_0003u64.to_le_bytes()); // TypeInfo #1
        }
        let pair = Inputs {
            elf,
            metadata: crate::metadata::tests::fixture(31, 4),
        };
        let mut model = Model::load(&pair).unwrap();
        model.md.types[0].byval_type = 1;
        model.md.fields[0].type_index = if reference { 0 } else { 2 };
        model.md.methods[0].parameters[0].type_index = 0;
        model.md.methods[0].return_type = 2;
        let mut words = vec![0xaa1e03f3u32]; // save LR
        if static_field {
            words.extend([
                0xd0ffffe8, // adrp x8, 0
                0xf943c108, // ldr x8,[x8,#0x780]
                0xf9405d00, // ldr x0,[x8,#184] (static storage)
            ]);
        }
        words.extend_from_slice(sequence);
        let target = 0x2400 + words.len() as u64 * 4;
        words.push(0x94000100); // bl .+0x400
        if !live {
            words.push(0xd2800000);
        } // overwrite clobbered x0
        words.extend([0xaa1303fe, 0xd65f03c0]); // restore LR, return
        if let Some(h) = helper {
            model.helpers.insert(target, h);
        }
        let data: Vec<_> = words.into_iter().flat_map(u32::to_le_bytes).collect();
        let graph = Graph::build(0x2000, &data, |a| model.call_mask(a), 1).unwrap();
        let facts = crate::usage::analyze(&graph, &model);
        let analysis = Analysis::new(&graph, &model, 0, &facts);
        super::super::render(&model, &graph, 0, facts, analysis)
            .unwrap()
            .0
    }

    const STORE: u32 = 0xf9000801; // str x1,[x0,#16]
    const ADD: u32 = 0x91004000; // add x0,x0,#16
    #[test]
    fn static_reference_needs_the_same_storage_and_offset() {
        let src = |seq: &[u32], reference, live| fixture(seq, Some(DIRTY), reference, live, true);
        for seq in [
            &[STORE, ADD][..],
            &[ADD, 0xf9000001], // store through a computed address
            &[0xf8010c01],      // str x1,[x0,#16]!
        ] {
            let text = src(seq, true, false);
            assert!(
                text.contains("Example.Field =") && !text.contains(DIRTY.name),
                "{seq:x?} {text}"
            );
        }
        for seq in [
            &[STORE, 0x91006000][..],         // another offset
            &[0xf9405d09, STORE, 0x91004120], // same class, separate storage load into x9
            &[STORE, 0xf940000a, ADD],        // intervening read
            &[0xf9000c01, 0x91006000],        // undeclared field
        ] {
            let text = src(seq, true, false);
            assert!(text.contains(DIRTY.name), "{seq:x?} {text}");
        }
        let integer = src(&[STORE, ADD], false, false);
        assert!(
            integer.contains("Example.Field =") && integer.contains(DIRTY.name),
            "{integer}"
        );
        assert!(src(&[STORE, ADD], true, true).contains(DIRTY.name));
    }
    #[test]
    fn exact_member_slot_only() {
        for seq in [&[STORE, ADD][..], &[ADD, 0xf9000001], &[0xf900081f, ADD]] {
            let src = source(seq, Some(DIRTY), true, false);
            assert!(
                src.contains("this.Field =") && !src.contains(DIRTY.name),
                "{src}"
            );
        }
        for seq in [
            &[STORE, 0x91006000][..],  // wrong offset
            &[STORE, 0x91004020],      // different object
            &[STORE, 0x11004000],      // truncated W address
            &[STORE, 0xf940000a, ADD], // intervening read
            &[STORE, 0xf9000c01, ADD], // intervening write
            &[STORE, 0x14000001, ADD], // another block
            &[0xf9000c01, 0x91006000], // matching address but no field
            &[0xf9000800, ADD],        // value/base overlap
            &[0xf9000be1, 0x910043e0], // stack slot
        ] {
            let src = source(seq, Some(DIRTY), true, false);
            assert!(src.contains(DIRTY.name), "{seq:x?} {src}");
        }
        let raw = source(&[0xf9000c01, 0x91006000], Some(DIRTY), true, false);
        assert!(raw.contains("Native.str8") && raw.contains(DIRTY.name));
    }
    #[test]
    fn keep_unknown_or_observed_calls() {
        let seq = [STORE, ADD];
        assert!(source(&seq, None, true, false).contains("Native.Call"));
        assert!(source(&seq, Some(DIRTY), false, false).contains(DIRTY.name));
        assert!(source(&seq, Some(DIRTY), true, true).contains(DIRTY.name));
        for h in [
            Helper {
                returns: true,
                ..DIRTY
            },
            Helper { args: 2, ..DIRTY },
            Helper {
                name: "unknown_operation",
                ..DIRTY
            },
        ] {
            assert!(source(&seq, Some(h), true, false).contains(h.name));
        }
    }
    #[test]
    fn pre_uses_updated_address_and_post_uses_original_address() {
        const PRE: u32 = 0xf8010c01; // str x1,[x0,#16]!
        const POST: u32 = 0xf8008401; // str x1,[x0],#8
        for seq in [
            &[PRE][..],
            &[0xaa0003e8, 0xf8010d01, 0xaa0803e0], // copy the updated x8 into x0
            &[ADD, POST, 0xd1002000],              // recover the original address by subtracting 8
        ] {
            let src = source(seq, Some(DIRTY), true, false);
            assert!(
                src.contains("this.Field = arg;") && !src.contains(DIRTY.name),
                "{seq:x?} {src}"
            );
        }
        for seq in [
            &[PRE, ADD][..],           // address now points past the member
            &[ADD, POST],              // x0 points to the following field
            &[0xf8010c00],             // data register overlaps writeback base
            &[0xf8010fe1, 0x910003e0], // SP
            &[0xf8216801],             // indexed store
        ] {
            let src = source(seq, Some(DIRTY), true, false);
            assert!(src.contains(DIRTY.name), "{seq:x?} {src}");
        }
    }
}
