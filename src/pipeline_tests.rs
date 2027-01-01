//! Entire in-memory path from a synthetic stripped ELF and metadata v31
//! through register SSA to source, with no external game or tool installed.
use crate::{
    emit::{Recovered, recover},
    input::Inputs,
    model::Model,
};

fn example(code: &[u32]) -> Inputs {
    let mut elf = crate::native::tests::example();
    elf[0x480..0x48b].copy_from_slice(b"Example.dll");
    let mut put = |p: usize, v: u64| elf[p..p + 8].copy_from_slice(&v.to_le_bytes());
    // An additional specialization bounds the primary method.
    put(0x400, 0x41c0);
    put(0x640, 0xffff_ffff_0000_0000);
    put(0x530, 20);
    put(0x538, 0x740);
    for id in 0..20 {
        put(0x740 + id * 8, if id == 16 { 0x800 } else { 0x810 });
    }
    put(0x808, 0x120000);
    put(0x818, 0x080000);
    for (i, w) in code.iter().enumerate() {
        elf[0x100 + i * 4..0x104 + i * 4].copy_from_slice(&w.to_le_bytes())
    }
    Inputs {
        elf,
        metadata: crate::metadata::tests::fixture(31, 4),
    }
}
fn run(code: &[u32]) -> Recovered {
    let pair = example(code);
    let model = Model::load(&pair).unwrap();
    assert_eq!(model.resolve("0x4100", None).unwrap(), 0);
    assert_eq!(
        model
            .resolve("token:0x06000001", Some("Example.dll"))
            .unwrap(),
        0
    );
    assert_eq!(model.unique(0x41c0), Some(0));
    assert!(model.body(0, 1).is_err());
    recover(&model, 0, 128, true).unwrap()
}
#[test]
fn managed_field_and_parameter() {
    let b = run(&[0xb9401008, 0x0b010100, 0xd65f03c0]);
    assert!(b.source.contains("public int Do(int arg)"), "{}", b.source);
    assert!(b.source.contains("this.Field"));
    assert!(b.source.contains(" + arg)"));
    assert_eq!(b.opaque, 0);
    assert_eq!(b.instructions, 3);
}
#[test]
fn diamond_keeps_both_phi_inputs() {
    let b = run(&[0x34000061, 0x52800020, 0x14000002, 0x52800040, 0xd65f03c0]);
    assert_eq!(b.phis, 1);
    assert_eq!(b.gotos, 0, "{}", b.source);
    assert!(b.source.contains(" = 1;") && b.source.contains(" = 2;"));
    assert!(b.source.contains("if ("));
}
#[test]
fn overlapping_shift_uses_input_and_feeds_the_reduction() {
    // dup v17.4s,w1 ; movi v20.4s,#1 ; ushl v20.4s,v17.4s,v20.4s
    // addv s17,v20.4s ; fmov w0,s17 ; ret
    let b = run(&[
        0x4e040c31, 0x4f000434, 0x6eb44634, 0x4eb1ba91, 0x1e260220, 0xd65f03c0,
    ]);
    assert!(b.source.contains("VectorShift("), "{}", b.source);
    assert!(b.source.contains("32, 4, false)"));
    assert!(b.source.contains("Neon_addv_4s"));
    assert!(!b.source.contains("Native.After"));
}
#[test]
fn tail_uses_metadata_and_does_not_recurse() {
    let b = run(&[0x14000030]);
    assert_eq!(b.instructions, 1);
    assert!(b.source.contains("return this.Do(arg);"), "{}", b.source);
}

#[test]
fn scalar_dup_reads_the_selected_source_lane() {
    // dup s1,v4.s[1] ; fmov w0,s1 ; ret
    let b = run(&[0x5e0c0481, 0x1e260020, 0xd65f03c0]);
    assert!(
        b.source.contains("Native.Lane_s(Native.Input(\"v4\"), 1)"),
        "{}",
        b.source
    );
    assert!(!b.source.contains("Native.After"));
}

#[test]
fn signed_comparison_includes_equal_boundary() {
    // cmp w1,#5 ; b.le +12
    let b = run(&[
        0x7100143f, 0x5400006d, 0x52800000, 0xd65f03c0, 0x52800020, 0xd65f03c0,
    ]);
    assert!(
        b.source.contains("arg <= 5") || b.source.contains("arg > 5"),
        "{}",
        b.source
    );
}
#[test]
fn partial_read_of_an_integer_extracts_only_the_accessed_byte() {
    let b = run(&[0x39404000, 0xd65f03c0]); // ldrb w0,[x0,#16] for a 32-bit field
    assert!(
        b.source.contains("unchecked((byte)this.Field)"),
        "{}",
        b.source
    );
}

#[test]
fn interface_dispatch_needs_receiver_slot_and_companion() {
    for (slot, restore, pair, expected) in [
        (0x2a1f03e2, 0xaa1303e0, 0xa9400408, true),
        (0x52800022, 0xaa1303e0, 0xa9400408, false),
        (0x2a1f03e2, 0xaa1403e0, 0xa9400408, false),
        (0x2a1f03e2, 0xaa1303e0, 0xf9400008, false),
    ] {
        // x19 = receiver, x1 = interface type, w2 = slot, then load
        // the pair (function, MethodInfo) from the lookup result.
        let words = [
            0xaa0003f3, 0xf9400001, slot, 0x94000020, pair, restore, 0xd63f0100, 0xd65f03c0,
        ];
        let data = example(&words);
        let mut model = Model::load(&data).unwrap();
        model.md.types[0].flags |= 0x20;
        let method = &mut model.md.methods[0];
        method.flags |= 64;
        method.slot = 0;
        method.parameters.clear();
        model.helpers.insert(
            0x418c,
            crate::helpers::Helper::new("il2cpp_codegen_get_interface_invoke_data", 3, true),
        );
        let g = crate::graph::Graph::build(0x4100, &data.elf[0x100..0x120], |_| 7, 1).unwrap();
        let mut facts = crate::usage::Facts::default();
        facts.classes.insert(g.steps[1].written(1).unwrap(), 16);
        let a = crate::infer::Analysis::new(&g, &model, 0, &facts);
        assert_eq!(
            a.calls.get(&0x4118).copied(),
            expected.then_some(0),
            "{}",
            g.dump()
        );
    }
}

#[test]
fn unsigned_comparison_uses_the_instruction_width() {
    let b = run(&[
        0x7100143f, 0x54000068, 0x52800000, 0xd65f03c0, 0x52800020, 0xd65f03c0,
    ]);
    assert!(b.source.contains("(uint)arg"), "{}", b.source);
}

#[test]
fn allocation_fusion_does_not_cross_a_store() {
    for (middle, fuse) in [(0xd503201f, true), (0xb9000261, false), (0xaa1303e0, false)] {
        // ldr x0,[x0]; bl object_new; ...; bl .ctor; ret
        let data = example(&[0xf9400000, 0x94000020, middle, 0x9400002d, 0xd65f03c0]);
        let mut model = Model::load(&data).unwrap();
        let method = &mut model.md.methods[0];
        method.name = ".ctor".into();
        method.parameters.clear();
        model.helpers.insert(
            0x4184,
            crate::helpers::Helper::new("il2cpp_object_new", 1, true),
        );
        let g = crate::graph::Graph::build(0x4100, &data.elf[0x100..0x114], |_| 1, 0).unwrap();
        let mut f = crate::usage::Facts::default();
        f.classes.insert(g.steps[0].written(0).unwrap(), 16);
        let a = crate::infer::Analysis::new(&g, &model, 0, &f);
        let (text, _, _) = crate::emit::render(&model, &g, 0, f, a).unwrap();
        assert_eq!(!text.contains("Native.Constructor"), fuse, "{text}");
        assert_eq!(text.contains(" = new "), fuse, "{text}");
    }
}

#[test]
fn same_width_in_a_different_register_bank_is_not_a_typed_read() {
    let b = run(&[0xbd401000, 0xd65f03c0]); // ldr s0,[x0,#16] aliases int, not float
    assert!(!b.source.contains("this.Field"), "{}", b.source);
}

#[test]
fn exact_bits_are_required_for_raw_float_stores() {
    for (word, expected) in [
        (0x52b7f008, "-1.0F"),
        (0x52b00008, "-0.0F"),
        (0x52aff008, "Int32BitsToSingle"),
    ] {
        let mut pair = example(&[word, 0xb9001008, 0xd65f03c0]);
        pair.elf[0x818..0x820].copy_from_slice(&0xc0000u64.to_le_bytes());
        let model = Model::load(&pair).unwrap();
        let text = recover(&model, 0, 128, false).unwrap().source;
        assert!(
            text.contains("this.Field = ") && text.contains(expected),
            "{text}"
        );
    }
}
#[test]
fn unsigned_halfword_read_of_signed_field_preserves_zero_extension() {
    let mut pair = example(&[0x79402000, 0xd65f03c0]);
    pair.elf[0x818..0x820].copy_from_slice(&0x60000u64.to_le_bytes());
    let model = Model::load(&pair).unwrap();
    let text = recover(&model, 0, 128, false).unwrap().source;
    assert!(text.contains("unchecked((ushort)this.Field)"), "{text}");
}

// The object holds two adjacent integer fields unless the fixture deliberately
// moves one of them. All tests go through the real decoder and SSA builder.
fn paired_fields(words: &[u32], second: u32, attributes: u32) -> String {
    let mut pair = example(words);
    pair.elf[0x6f4..0x6f8].copy_from_slice(&second.to_le_bytes());
    let mut m = Model::load(&pair).unwrap();
    m.md.types[0].field_count = 2;
    m.md.types[0].flags |= attributes;
    let mut second = m.md.fields[0].clone();
    second.name = "Right".into();
    m.md.fields.push(second);
    recover(&m, 0, 128, false).unwrap().source
}

#[test]
fn packed_store_requires_unique_contiguous_fields() {
    let clear = [0xf900081f, 0xd65f03c0];
    let text = paired_fields(&clear, 20, 0);
    assert!(
        text.contains("(this.Field, this.Right) = (0, 0);"),
        "{text}"
    );
    for (offset, flags) in [(16, 0), (18, 0), (21, 0), (20, 16)] {
        let text = paired_fields(&clear, offset, flags);
        assert!(text.contains("Native.str8"), "{text}");
    }
    // A short store to the low two bytes is not a complete field update.
    let text = paired_fields(&[0x7900201f, 0xd65f03c0], 20, 0);
    assert!(text.contains("Native.strh2"), "{text}");
}

#[test]
fn indexed_span_requires_the_whole_range_and_known_offsets() {
    let mov = 0x52800208; // movz w8,#16
    let ret = 0xd65f03c0;
    for (indexed, immediate) in [(0xf8686800, 0xf9400800), (0xf828681f, 0xf900081f)] {
        let direct = paired_fields(&[mov, immediate, ret], 20, 0);
        let dynamic = paired_fields(&[mov, indexed, ret], 20, 0);
        assert!(
            dynamic.contains("this.Right") && !dynamic.contains("Native."),
            "{dynamic}"
        );
        assert_eq!(direct, dynamic);
        for (start, flags) in [(21, 0), (18, 0), (20, 16)] {
            let text = paired_fields(&[mov, indexed, ret], start, flags);
            assert!(
                text.contains("Native.") && !text.contains("this.Right"),
                "{text}"
            );
        }
    }
}

#[test]
fn packed_load_uses_byte_order_and_unsigned_low_part() {
    let text = paired_fields(&[0xf9400800, 0xd65f03c0], 20, 0);
    assert!(
        text.contains("this.Field")
            && text.contains("this.Right")
            && text.contains("<< 32")
            && text.contains("return unchecked((int)")
            && !text.contains("Native.ldr8"),
        "{text}"
    );
}

#[test]
fn vector_bank_integer_load_feeds_integer_conversion() {
    let text = run(&[0xbd401000, 0x5e21d800, 0x1e260000, 0xd65f03c0]).source;
    assert!(
        text.contains("this.Field") && !text.contains("Native.ldr4"),
        "{text}"
    );
}

#[test]
fn terminal_expressions_respect_scalar_return_type() {
    let typed = |words: &[u32], kind: u64| {
        let mut pair = example(words);
        pair.elf[0x7c8..0x7d0].copy_from_slice(&0x830u64.to_le_bytes());
        pair.elf[0x838..0x840].copy_from_slice(&(kind << 16).to_le_bytes());
        let mut model = Model::load(&pair).unwrap();
        model.md.methods[0].return_type = 17;
        recover(&model, 0, 128, false).unwrap().source
    };
    // cmp w1,#0; cset w0,eq; ret
    let cmp = [0x7100003f, 0x1a9f17e0, 0xd65f03c0];
    let pred = typed(&cmp, 2);
    assert!(pred.contains("return (arg == 0);"), "{pred}");
    assert!(typed(&cmp, 8).contains("? 1 : 0"));
    // lsr w0,w1,#31; ret
    let high = typed(&[0x531f7c20, 0xd65f03c0], 2);
    assert!(
        high.contains(">> 31) != 0") && high.contains("unchecked((uint)"),
        "{high}"
    );
    assert!(typed(&[0x1e2e1000, 0xd65f03c0], 12).contains("return 1.0F;"));
}

#[test]
fn packed_signed_load_extends_after_joining_all_bytes() {
    for (word, kind, width, cast) in [
        (0xb9801000, 7, 2u32, "unchecked((long)(int)"), // ldrsw x0
        (0x79802000, 5, 1, "unchecked((long)(short)"),  // ldrsh x0
        (0x79c02000, 5, 1, "unchecked((uint)(short)"),  // ldrsh w0
    ] {
        let mut pair = example(&[word, 0xd65f03c0]);
        pair.elf[0x818..0x820].copy_from_slice(&((kind as u64) << 16).to_le_bytes());
        pair.elf[0x6f4..0x6f8].copy_from_slice(&(16 + width).to_le_bytes());
        let mut m = Model::load(&pair).unwrap();
        m.md.types[0].field_count = 2;
        let mut right = m.md.fields[0].clone();
        right.name = "Right".into();
        m.md.fields.push(right);
        let text = recover(&m, 0, 128, false).unwrap().source;
        assert!(
            text.contains(cast)
                && text.contains("this.Right")
                && text.contains(&format!("<< {}", width * 8)),
            "{text}"
        );
    }
}

#[test]
fn float_bits_in_w_and_x_registers_have_distinct_extensions() {
    for (op, cast) in [(0xb9401000, "(uint)"), (0xb9801000, "(long)(int)")] {
        let mut pair = example(&[op, 0xd65f03c0]);
        pair.elf[0x818..0x820].copy_from_slice(&0xc0000u64.to_le_bytes());
        pair.elf[0x7c8..0x7d0].copy_from_slice(&0x830u64.to_le_bytes());
        pair.elf[0x838..0x840].copy_from_slice(&0xa0000u64.to_le_bytes());
        let mut model = Model::load(&pair).unwrap();
        model.md.methods[0].return_type = 17;
        let text = recover(&model, 0, 128, false).unwrap().source;
        assert!(
            text.contains("SingleToInt32Bits(this.Field)")
                && text.contains(cast)
                && text.contains("return unchecked((long)"),
            "{text}"
        );
    }
}

#[test]
fn absent_struct_receiver_requires_all_paths_to_discard_x0() {
    // A call after a void call can have no usable x0. Its target is a
    // non-generic empty value type. The two paths must both replace x0.
    for (target, fields, expect) in [
        (0x52800040u32, 0, true), // mov w0,#2
        (0xb9400000, 0, false),   // ldr w0,[x0]
        (0x94000003, 0, false),   // bl uses an unknown signature
        (0x52800040, 1, false),
    ] {
        let mut input = example(&[0x34000061, 0x52800020, 0xd65f03c0, target, 0xd65f03c0]);
        input.elf[0x7c8..0x7d0].copy_from_slice(&0x830u64.to_le_bytes());
        input.elf[0x838..0x840].copy_from_slice(&0x10000u64.to_le_bytes());
        let mut m = Model::load(&input).unwrap();
        let d = &mut m.md.types[0];
        d.bitfield = 1;
        d.field_count = fields;
        d.generic_container = -1;
        m.md.methods[0].generic_container = -1;
        m.md.methods[0].return_type = 17;
        m.helpers
            .insert(0x5010, crate::helpers::Helper::new("side_effect", 0, false));
        // bl 0x5010; mov w1,#1; bl 0x4100; ret
        let code = [0x94000004u32, 0x52800021, 0x97fffc3e, 0xd65f03c0]
            .into_iter()
            .flat_map(u32::to_le_bytes)
            .collect::<Vec<_>>();
        let g = crate::graph::Graph::build(0x5000, &code, |a| m.call_mask(a), 0).unwrap();
        let f = crate::usage::Facts::default();
        let a = crate::infer::Analysis::new(&g, &m, 0, &f);
        let text = crate::emit::render(&m, &g, 0, f, a).unwrap().0;
        assert_eq!(text.contains("default("), expect, "{text}");
        assert_eq!(text.contains("Native.After("), !expect, "{text}");
    }
}

#[test]
fn structured_memory_keeps_the_pre_and_post_index_bases_distinct() {
    // str w1,[x0,#16]! ; ldr w0,[x0]
    let pre = run(&[0xb8010c01, 0xb9400000, 0xd65f03c0]);
    assert_eq!(
        pre.source.matches("this.Field").count(),
        2,
        "{}",
        pre.source
    );
    // add x8,x0,#16 ; str w1,[x8],#4 ; ldur w0,[x8,#-4]
    let post = run(&[0x91004008, 0xb8004501, 0xb85fc100, 0xd65f03c0]);
    assert_eq!(
        post.source.matches("this.Field").count(),
        2,
        "{}",
        post.source
    );
    // A writeback overlapping the transfer register is constrained unpredictable.
    let overlap = run(&[0xb8010c00, 0xd65f03c0]);
    assert!(!overlap.source.contains("this.Field"), "{}", overlap.source);
    // The post-increment address does not still denote the old field.
    let after = run(&[0x91004008, 0xb8004501, 0xb9400100, 0xd65f03c0]);
    assert_eq!(
        after.source.matches("this.Field").count(),
        1,
        "{}",
        after.source
    );
    assert!(after.source.contains("Native.ldr4"), "{}", after.source);
}

#[test]
fn string_operator_syntax_requires_a_concrete_metadata_contract() {
    let mut data = example(&[0x14000030]);
    data.elf[0x818..0x820].copy_from_slice(&0xe0000u64.to_le_bytes());
    data.elf[0x7c8..0x7d0].copy_from_slice(&0x830u64.to_le_bytes());
    data.elf[0x838..0x840].copy_from_slice(&0x20000u64.to_le_bytes());
    let mut m = Model::load(&data).unwrap();
    m.md.types[0].name = "String".into();
    m.md.types[0].namespace = "System".into();
    let method = &mut m.md.methods[0];
    method.return_type = 17;
    method.generic_container = -1;
    method.flags |= 0x810;
    method.name = "op_Equality".into();
    let mut right = method.parameters[0].clone();
    right.name = "other".into();
    method.parameters.push(right);
    let src = recover(&m, 0, 128, false).unwrap().source;
    assert!(
        src.contains("(global::System.String)(arg) == (global::System.String)(other)"),
        "{src}"
    );
    m.md.methods[0].flags &= !0x800;
    assert!(
        recover(&m, 0, 128, false)
            .unwrap()
            .source
            .contains("String.op_Equality(")
    );
}

#[test]
fn native_pointer_comparison_converts_before_dynamic_dispatch() {
    let mut data = example(&[0xf9400808, 0xf100011f, 0x1a9f07e0, 0xd65f03c0]);
    data.elf[0x818..0x820].copy_from_slice(&0xf0000u64.to_le_bytes());
    data.elf[0x7c8..0x7d0].copy_from_slice(&0x830u64.to_le_bytes());
    data.elf[0x838..0x840].copy_from_slice(&0x20000u64.to_le_bytes());
    let mut m = Model::load(&data).unwrap();
    m.md.methods[0].return_type = 17;
    let src = recover(&m, 0, 128, false).unwrap().source;
    assert!(
        src.contains("(long)(nint)") && src.contains("!= 0"),
        "{src}"
    );
}

#[test]
fn comparison_uses_entry_types_only_until_overwritten() {
    for (first, uses_arg) in [(0xd503201fu32, true), (0xd2800041, false)] {
        // compare a loaded native pointer against an argument, then against
        // an immediate written into the same physical argument register.
        let mut data = example(&[first, 0xf9400808, 0xeb01011f, 0x1a9f07e0, 0xd65f03c0]);
        data.elf[0x818..0x820].copy_from_slice(&0xf0000u64.to_le_bytes());
        let m = Model::load(&data).unwrap();
        let src = recover(&m, 0, 128, false).unwrap().source;
        assert_eq!(src.contains("(nint)(arg)"), uses_arg, "{src}");
        assert!(src.contains("(nint)(__x8_"), "{src}");
    }
}

#[test]
fn scalar_long_products_extend_both_operands_before_multiplication() {
    // All long multiply forms, with and without an accumulator.
    for (word, kind, acc) in [
        (0x9b017c20, "(long)(int)", ""),
        (0x9ba17c20, "(ulong)(uint)", ""),
        (0x9b01fc20, "(long)(int)", "-"),
        (0x9ba1fc20, "(ulong)(uint)", "-"),
        (0x9b010420, "(long)(int)", "+"),
        (0x9ba10420, "(ulong)(uint)", "+"),
        (0x9b018420, "(long)(int)", "-"),
        (0x9ba18420, "(ulong)(uint)", "-"),
    ] {
        let word = word | 0x00200000u32;
        let result = run(&[word, 0xd65f03c0]);
        let text = result.source;
        assert_eq!(result.opaque, 0, "{text}");
        assert!(
            text.contains(kind)
                && text.contains(" * ")
                && text.contains(acc)
                && text.contains("return unchecked((int)"),
            "{text}"
        );
    }
}

#[test]
fn large_comparisons_do_not_emit_a_redundant_flags_statement() {
    // mul-long; lsr x9,x8,#63; asr x8,x8,#34; add w8,w8,w9; cmp w8,#1
    let text = run(&[
        0x9b217c28, 0xd37ffd09, 0x9362fd08, 0x0b090108, 0x7100051f, 0x1a9f17e0, 0xd65f03c0,
    ])
    .source;
    assert!(!text.contains("Native.") && text.contains("== 1"), "{text}");
}

#[test]
fn vector_immediate_uses_prior_destination_and_a_lane_mask() {
    for (word, op, mask) in [(0x2f07b7e0, "bic", "0xff00U"), (0x0f0717e0, "orr", "0xffU")] {
        let out = run(&[word, 0x1e260000, 0xd65f03c0]);
        assert!(
            out.source.contains(&format!("Neon_{op}_imm_")),
            "{}",
            out.source
        );
        assert!(
            out.source
                .contains(&format!("Native.Input(\"v0\"), {mask}")),
            "{}",
            out.source
        );
        assert!(!out.source.contains("lsl #"));
    }
}

#[test]
fn simd_lane_updates_use_prior_values_and_preserve_load_order() {
    let out = run(&[
        0x4e0c1c20, 0x0d401920, 0x2f07b7e0, 0x2f10a400, 0x1e260000, 0xd65f03c0,
    ]);
    for item in [
        "InsertLane_s(Native.Input(\"v0\"), 1, arg)",
        "LoadLane_b(",
        "Neon_bic_imm_4h(",
        "Neon_ushll_4s(",
    ] {
        assert!(out.source.contains(item), "{}", out.source);
    }
    assert!(!out.source.contains("Native.After"), "{}", out.source);
    let unknown = run(&[0x0ddf1920, 0x1e260000, 0xd65f03c0]);
    assert!(!unknown.source.contains("LoadLane_b("));
}

#[test]
fn abstract_slots_require_the_exact_declaration_receiver_and_companion() {
    const CLASS: u32 = 0xf9400008; // ldr x8,[x0]
    const PAIR: u32 = 0xa9538509; // ldp x9,x1,[x8,#312]
    const CALL: u32 = 0xd63f0120; // blr x9
    const RET: u32 = 0xd65f03c0;
    let input = example(&[]);
    let check = |code: &[u32], mutate: fn(&mut Model<'_>)| {
        let mut m = Model::load(&input).unwrap();
        let d = &mut m.md.types[0];
        d.flags = 0x81;
        d.vtable_start = 0;
        d.vtable_count = 1;
        m.md.vtable_methods = vec![1];
        let f = &mut m.md.methods[0];
        f.flags = 0x446;
        f.slot = 0;
        f.parameters.clear();
        f.return_type = 16;
        mutate(&mut m);
        let bytes = code
            .iter()
            .copied()
            .flat_map(u32::to_le_bytes)
            .collect::<Vec<_>>();
        let g = crate::graph::Graph::build(0x1000, &bytes, |_| 0, 1).unwrap();
        let a = crate::infer::Analysis::new(&g, &m, 0, &crate::usage::Facts::default());
        a.calls.len()
    };
    let ok = [CLASS, PAIR, CALL, RET];
    assert_eq!(check(&ok, |_| {}), 1);
    assert_eq!(
        check(&[CLASS, PAIR, CALL, CLASS, PAIR, CALL, RET], |_| {}),
        2
    );
    assert_eq!(check(&ok, |m| m.md.version = 24), 0);
    assert_eq!(check(&ok, |m| m.md.vtable_methods[0] = 3), 0);
    assert_eq!(check(&ok, |m| m.md.vtable_methods[0] = 0x60000000), 0);
    assert_eq!(check(&ok, |m| m.md.vtable_methods[0] = 0x60000001), 1);
    assert_eq!(check(&ok, |m| m.md.vtable_methods[0] = 0x6000ffff), 0);
    assert_eq!(check(&ok, |m| m.md.methods[0].flags = 0x46), 0);
    assert_eq!(check(&ok, |m| m.md.methods[0].flags |= 0x10), 0);
    assert_eq!(check(&ok, |m| m.md.types[0].flags = 1), 0);
    assert_eq!(check(&ok, |m| m.md.types[0].generic_container = 0), 0);
    assert_eq!(check(&ok, |m| m.md.methods[0].generic_container = 0), 0);
    assert_eq!(
        check(&ok, |m| {
            m.md.methods.push(m.md.methods[0].clone());
            m.md.types[0].method_count = 2;
        }),
        0
    );
    assert_eq!(check(&[CLASS, PAIR, 0xaa0203e0, CALL, RET], |_| {}), 0); // wrong receiver
    assert_eq!(check(&[CLASS, PAIR, 0xaa0203e1, CALL, RET], |_| {}), 0); // wrong MethodInfo
    assert_eq!(check(&[CLASS, PAIR, 0xf9000043, CALL, RET], |_| {}), 0); // intervening store
}

#[test]
fn out_arguments_preserve_forwarded_references_and_stack_addresses() {
    for (arg, call, expected) in [
        (0xd503201f, 0xd63f0120, "this.Do(out arg)"),
        (0x910003e1, 0xd63f0120, "this.Do(out Native.ByRef<float>("),
        (0xd503201f, 0x9400002d, "this.Do(out arg)"),
        (0x910003e1, 0x9400002d, "this.Do(out Native.ByRef<float>("),
    ] {
        // ldr x8,[x0] ; ldp x9,x2,[x8,#312] ; nop or mov x1,sp ; blr x9 or bl ; ret
        let mut input = example(&[0xf9400008, 0xa9538909, arg, call, 0xd65f03c0]);
        input.elf[0x7c8..0x7d0].copy_from_slice(&0x830u64.to_le_bytes());
        input.elf[0x838..0x840].copy_from_slice(&0x200c0002u64.to_le_bytes());
        let mut m = Model::load(&input).unwrap();
        let d = &mut m.md.types[0];
        d.flags = 0x81;
        d.vtable_start = 0;
        d.vtable_count = 1;
        m.md.vtable_methods = vec![1];
        let f = &mut m.md.methods[0];
        f.flags = 0x446;
        f.slot = 0;
        f.parameters[0].type_index = 17;
        f.return_type = 18;
        let b = recover(&m, 0, 128, true).unwrap();
        assert!(b.source.contains("Do(out float arg)"), "{}", b.source);
        assert!(b.source.contains(expected), "{}", b.source);
        assert_eq!(b.unresolved_calls, 0);
    }
}

#[test]
fn reference_argument_requires_exact_field_type_and_address() {
    for (offset, kind, expected) in [
        (16, 8, "this.Do(ref this.Field)"),
        (20, 8, "this.Do(ref Native.ByRef<int>("),
        (16, 12, "this.Do(ref Native.ByRef<float>("),
    ] {
        // add x1,x0,#offset ; bl ; ret
        let mut input = example(&[0x91000001 | offset << 10, 0x9400002f, 0xd65f03c0]);
        input.elf[0x7c8..0x7d0].copy_from_slice(&0x830u64.to_le_bytes());
        input.elf[0x838..0x840].copy_from_slice(&(0x20000000u64 | kind << 16).to_le_bytes());
        let mut m = Model::load(&input).unwrap();
        m.md.methods[0].parameters[0].type_index = 17;
        m.md.methods[0].return_type = 18;
        m.md.fields[0].type_index = 18;
        let b = recover(&m, 0, 128, true).unwrap();
        assert!(b.source.contains(expected), "{}", b.source);
    }
}

#[test]
fn vector_copy_keeps_scalar_or_vector_provenance() {
    // ldr s8,[x0,#16] ; mov v0.16b,v8.16b ; fmov w0,s0 ; ret
    let scalar = run(&[0xbd401008, 0x4ea81d00, 0x1e260000, 0xd65f03c0]);
    assert!(
        !scalar.source.contains("Native.Lane_s"),
        "{}",
        scalar.source
    );
    // dup v8.4s,w1 ; mov v0.16b,v8.16b ; fmov w0,s0 ; ret
    let vector = run(&[0x4e040c28, 0x4ea81d00, 0x1e260000, 0xd65f03c0]);
    assert!(vector.source.contains("Native.Lane_s"), "{}", vector.source);
}

#[test]
fn first_bit_branches_on_managed_booleans_keep_their_polarity() {
    let recover = |kind: u8, branch: u32| {
        let mut input = example(&[0x94000030, branch, 0x52800020, 0xd65f03c0]);
        input.elf[0x81a] = kind;
        let model = Model::load(&input).unwrap();
        recover(&model, 0, 128, false).unwrap().source
    };
    let zero = recover(2, 0x36000040);
    let one = recover(2, 0x37000040);
    assert!(!zero.contains("1UL <<"), "{zero}");
    assert!(!one.contains("1UL <<"), "{one}");
    assert_ne!(zero, one);
    assert!(recover(8, 0x36000040).contains("1UL <<"));
    assert!(recover(2, 0x36080040).contains("1UL <<"));
}

#[test]
fn boolean_combine_requires_a_private_unshifted_low_bit() {
    let check = |kind, op, test, after| {
        let mut input = example(&[
            0x94000030, // bl Do
            0x7100067f, // cmp w19, #1
            0x1a9fb7e8, // cset w8, ge
            op, test, after, 0xd65f03c0,
        ]);
        input.elf[0x81a] = kind;
        let model = Model::load(&input).unwrap();
        recover(&model, 0, 128, false).unwrap().source
    };
    let run = |kind, op, test| check(kind, op, test, 0x52800020);
    for (op, sign) in [
        (0x2a000108, " | "),
        (0x0a080008, " & "),
        (0x4a000108, " ^ "),
    ] {
        let zero = run(2, op, 0x36000048);
        let one = run(2, op, 0x37000048);
        assert!(zero.contains(sign) && !zero.contains("1UL <<"), "{zero}");
        assert_ne!(zero, one);
    }
    // A use after the branch keeps the original integer definition alive.
    for (op, branch) in [(0x2a000108, 0x36000048), (0x2a000109, 0x36000049)] {
        assert!(check(2, op, branch, 0x2a0803e0).contains("1UL <<")); // mov w0, w8
    }
    assert!(run(8, 0x2a000108, 0x36000048).contains("1UL <<")); // integer
    assert!(run(2, 0x2a000508, 0x36000048).contains("1UL <<")); // shifted
    assert!(run(2, 0x2a000108, 0x36080048).contains("1UL <<")); // bit one
}

#[test]
fn scheduled_switch_uses_original_value_and_keeps_memory_order() {
    let input = example(&[]);
    let model = Model::load(&input).unwrap();
    let code = [
        0xb9401001u32, // ldr w1,[x0,#16]
        0x7100083f,    // cmp w1,#2
        0xb900101f,    // str wzr,[x0,#16]
        0x54000148,    // b.hi default
        0x100007e8,    // adr x8,table
        0xb9401014,    // ldr w20,[x0,#16]
        0x100000a9,    // adr x9,case0
        0x3861690a,    // ldrb w10,[x8,x1]
        0x8b0a0929,    // add x9,x9,x10,lsl #2
        0xb9001014,    // str w20,[x0,#16]
        0xd61f0120,    // br x9
        0x52800020,    // case0: mov w0,#1
        0x14000002,    // b done
        0x52800040,    // default: mov w0,#2
        0xd65f03c0,    // done: ret
    ]
    .into_iter()
    .flat_map(u32::to_le_bytes)
    .collect::<Vec<_>>();
    let g = crate::graph::Graph::build_with_tables(
        0x4000,
        &code,
        |_| 0,
        1,
        |_| false,
        |_| None,
        |base, len| ((base, len) == (0x410c, 3)).then_some(&[0, 2, 2]),
    )
    .unwrap();
    let f = crate::usage::Facts::default();
    let a = crate::infer::Analysis::new(&g, &model, 0, &f);
    let (text, _, unresolved) = crate::emit::render(&model, &g, 0, f, a).unwrap();
    assert_eq!(unresolved, 0, "{text}");
    let selector = format!("__x1_{}", g.steps[0].written(1).unwrap());
    let second = format!("__x20_{}", g.steps[5].written(20).unwrap());
    let mut rest = text.as_str();
    for token in [
        format!("{selector} = this.Field;"),
        "this.Field = 0;".to_string(),
        format!("(uint){selector} > (uint)2"),
        format!("{second} = this.Field;"),
        format!("this.Field = {second};"),
        format!("switch (unchecked((uint)({selector})))"),
    ] {
        rest = rest
            .split_once(&token)
            .unwrap_or_else(|| panic!("missing {token} in {text}"))
            .1;
    }
    assert_eq!(text.matches("this.Field").count(), 4, "{text}");
}

#[test]
fn ref_array_cursor_requires_lockstep_updates_and_dominating_bounds() {
    use crate::model::AddressMethods;
    let code = [
        0xaa0103f4, // mov x20,x1
        0xaa1f03f5, // mov x21,xzr
        0x91008296, // add x22,x20,#32
        0xb9401a88, // ldr w8,[x20,#24]
        0xeb0802bf, // cmp x21,x8
        0x54000122, // b.hs return
        0xaa1603e0, // mov x0,x22
        0xd503201f, 0xd503201f, 0x94000028, // bl Touch
        0x910006b5, // add x21,x21,#1
        0x910012d6, // add x22,x22,#4
        0xf10012bf, // cmp x21,#4
        0x54fffec1, // b.ne loop
        0xd65f03c0, // ret
    ];
    let run = |words: &[u32], element: u64| {
        let mut data = example(words);
        for (at, word) in [
            (0x7c8, 0x830u64),
            (0x7d0, 0x840),
            (0x7d8, 0x850),
            (0x830, 0x810),
            (0x838, 0x001d0000),
            (0x848, 0x20000000 | (element << 16)),
            (0x858, 0x00010000),
        ] {
            data.elf[at..at + 8].copy_from_slice(&word.to_le_bytes());
        }
        let mut m = Model::load(&data).unwrap();
        let method = &mut m.md.methods[0];
        method.parameters[0].type_index = 17;
        method.return_type = 19;
        let mut sink = method.clone();
        sink.name = "Touch".into();
        sink.flags |= 0x10;
        sink.parameters[0].type_index = 18;
        m.md.methods.push(sink);
        m.address_map
            .insert(0x41c4, AddressMethods::Single(m.md.methods.len() - 1));
        recover(&m, 0, 128, true).unwrap()
    };
    let ok = run(&code, 8);
    assert!(
        ok.source.contains("Touch(ref ((int[])arg)[(long)__x21_"),
        "{}",
        ok.source
    );
    assert!(ok.source.contains("arg.Length"));
    assert!(!ok.source.contains("__x22_"));
    assert!(ok.ssa.contains("x22.") && ok.ssa.contains("phi"));
    assert!(run(&code, 12).source.contains("Native.ByRef<float>"));
    for (pos, word) in [
        (1, 0xd2800035),  // nonzero index
        (2, 0x91009296),  // different starting offset
        (3, 0xb9401a68),  // unrelated array
        (5, 0x54000128),  // b.hi would permit one past the end
        (7, 0xf9000276),  // pointer escapes
        (7, 0xf9000260),  // argument escape
        (10, 0x91000ab5), // index stride two
        (11, 0x910022d6), // mismatched byte stride
    ] {
        let mut bad = code;
        bad[pos] = word;
        let source = run(&bad, 8).source;
        assert!(source.contains("Native.ByRef<int>"), "{pos}: {source}");
    }
}

/// Four contiguous managed fields. The test data segment is a separate
/// file-backed PF_R page at 0x2000, outside the executable and metadata.
fn packed_literal(code: &[u32], kind: u64, words: [u32; 4], writable: bool) -> String {
    let mut pair = example(code);
    let layout = crate::native::tests::readonly_example();
    // The fourth program header would overlap the synthetic function.
    pair.elf.resize(0x980, 0);
    pair.elf[32..40].copy_from_slice(&0x980u64.to_le_bytes());
    pair.elf[56] = layout[56];
    pair.elf.extend_from_slice(&layout[64..288]);
    if writable {
        pair.elf[0x980 + 3 * 56 + 4] = 6;
    }
    pair.elf[0x818..0x820].copy_from_slice(&(kind << 16).to_le_bytes());
    // Separate the offsets table from the type-size table.
    pair.elf[0x650..0x658].copy_from_slice(&0x880u64.to_le_bytes());
    for (n, word) in words.into_iter().enumerate() {
        let addr = 0x900 + 4 * n;
        pair.elf[addr..addr + 4].copy_from_slice(&word.to_le_bytes());
        let off = 0x880 + 4 * n;
        pair.elf[off..off + 4].copy_from_slice(&(16 + n as u32 * 4).to_le_bytes());
    }
    let mut m = Model::load(&pair).unwrap();
    m.md.types[0].field_count = 4;
    m.md.methods[0].return_type = 16;
    for name in ["Right", "Next", "Last"] {
        let mut f = m.md.fields[0].clone();
        f.name = name.into();
        m.md.fields.push(f);
    }
    recover(&m, 0, 128, false).unwrap().source
}

#[test]
fn readonly_literals_split_using_exact_bytes_and_definition() {
    let lanes = [
        (-0.0f32).to_bits(),
        1.25f32.to_bits(),
        (-2.0f32).to_bits(),
        1,
    ];
    // adrp x8,0x2000 ; ldr q0,[x8] ; str q0,[x0,#16] ; ret
    let code = [0xd0ffffe8, 0x3dc00100, 0x3d800400, 0xd65f03c0];
    let text = packed_literal(&code, 12, lanes, false);
    assert!(
        text.contains(
            "(this.Field, this.Right, this.Next, this.Last) = (-0.0F, 1.25F, -2.0F, float.Epsilon);"
        ),
        "{text}"
    );
    assert!(!text.contains("Native."), "{text}");
    let writable = packed_literal(&code, 12, lanes, true);
    assert!(writable.contains("Native.str16"), "{writable}");
    // The second LDR replaces the definition with an ordinary load.
    let overwritten = packed_literal(
        &[code[0], code[1], 0x3dc00120, code[2], code[3]],
        12,
        lanes,
        false,
    );
    assert!(overwritten.contains("Native.str16"), "{overwritten}");
    // A D register may look non-finite as a double while both fields are ints.
    let text = packed_literal(
        &[code[0], 0xfd400100, 0xfd000800, code[3]],
        8,
        [0xffffffff, 0x7ff00000, 0, 0],
        false,
    );
    assert!(
        text.contains("(this.Field, this.Right) = (-1, 2146435072);"),
        "{text}"
    );
}

#[test]
fn fmov_vector_initializes_all_managed_fields() {
    let text = packed_literal(&[0x4f03f600, 0x3d800400, 0xd65f03c0], 12, [0; 4], false);
    assert!(
        text.contains("(this.Field, this.Right, this.Next, this.Last) = (1.0F, 1.0F, 1.0F, 1.0F);"),
        "{text}"
    );
    assert!(!text.contains("Native."), "{text}");
}

#[test]
fn repeated_simd_operands_share_the_same_expression() {
    for ops in [
        // fmov v0.4s,#1 ; stp q0,q0,[x0,#64]
        vec![0x4f03f600, 0xad020000, 0xd65f03c0],
        // fmov v0.4s,#1 ; fmul v1.4s,v0.4s,v0.4s ; str q1,[x0,#64]
        vec![0x4f03f600, 0x6e20dc01, 0x3d801001, 0xd65f03c0],
    ] {
        let text = packed_literal(&ops, 12, [0; 4], false);
        assert_eq!(text.matches("Native.VectorBits(").count(), 1, "{text}");
        assert!(!text.contains("Native.After("), "{text}");
    }
}

#[test]
fn managed_frame_reference_preserves_the_place_across_calls_and_joins() {
    use crate::model::AddressMethods;
    let code = [
        0xf81c0ffe, // str x30,[sp,#-64]!
        0xd503201f, 0xf90007ff, // str xzr,[sp,#8]
        0x910023e0, // add x0,sp,#8
        0xd503201f, 0x9400002c, // bl Update
        0x35000040, // cbnz w0,done
        0xf90007ff, // str xzr,[sp,#8]
        0xf94007e0, // done: ldr x0,[sp,#8]
        0xf84407fe, // ldr x30,[sp],#64
        0xd65f03c0,
    ];
    let check = |words: &[u32], element: u64, count: usize| {
        let mut data = example(words);
        for (at, word) in [
            (0x7c8, 0x830u64),
            (0x7d0, 0x840),
            (0x7d8, 0x850),
            (0x838, 0x000e0000),
            (0x848, element),
            (0x858, 0x00020000),
        ] {
            data.elf[at..at + 8].copy_from_slice(&word.to_le_bytes());
        }
        let mut m = Model::load(&data).unwrap();
        let method = &mut m.md.methods[0];
        method.parameters[0].type_index = 17;
        method.return_type = 17;
        let mut update = method.clone();
        update.name = "Update".into();
        update.flags |= 0x10;
        update.parameters[0].type_index = 18;
        update
            .parameters
            .resize(count, update.parameters[0].clone());
        update.return_type = 19;
        m.md.methods.push(update);
        m.address_map
            .insert(0x41c4, AddressMethods::Single(m.md.methods.len() - 1));
        recover(&m, 0, 128, true).unwrap().source
    };
    const OUT: u64 = 0x200e0002;
    let source = check(&code, OUT, 1);
    assert!(source.contains("string __stack0;"), "{source}");
    assert_eq!(source.matches("__stack0 = null;").count(), 2, "{source}");
    let (_, after) = source.split_once("Update(out __stack0)").unwrap();
    assert!(after.contains(" = __stack0;"), "{source}");
    assert!(
        !source.contains("Native.Stack") && !source.contains("Native.ByRef"),
        "{source}"
    );
    let mut byref = code;
    byref[2] = 0xf90007e1; // str x1,[sp,#8]
    let source = check(&byref, 0x200e0000, 1);
    assert!(
        source.contains("__stack0 = arg;") && source.contains("Update(ref __stack0)"),
        "{source}"
    );
    for (at, word) in [
        (1, 0xb4000041), // an uninitialized path
        (1, 0xd63f0100), // unknown call may read stack arguments
        (2, 0xf90007f3), // untyped payload
        (3, 0x910033e0), // pointer into slot interior
        (4, 0xf9000be0), // address escapes to a different slot
        (4, 0xb9000fff), // str wzr,[sp,#12] overlaps
        (4, 0xd65f03c0), // incomplete frame lifetime
        (8, 0xb9400be0), // ldr w0,[sp,#8]
    ] {
        let mut bad = code;
        bad[at] = word;
        let source = check(&bad, OUT, 1);
        assert!(!source.contains("out __stack"), "{at}: {source}");
    }
    let mut popped = code;
    popped[3] = 0x910103ff; // add sp,sp,#64
    popped[4] = 0xd10103ff; // sub sp,sp,#64
    popped[5] = 0x910023e0;
    popped[6] = 0x9400002b;
    let stale = check(&popped, OUT, 1);
    assert!(stale.contains("Native.ByRef<string>"), "{stale}");
    let mut alias = code;
    alias[4] = 0xaa0003e1; // mov x1,x0
    let source = check(&alias, OUT, 2);
    assert_eq!(
        source.matches("Native.ByRef<string>").count(),
        2,
        "{source}"
    );
    let source = check(&code, 0x20080002, 1);
    assert!(source.contains("Native.ByRef<int>"), "{source}");
}

#[test]
fn flags_keep_unordered_float_and_truncated_bit_test_semantics() {
    // tst w1,#1; cset w0,eq; ret
    let t = run(&[0x7200003f, 0x1a9f17e0, 0xd65f03c0]);
    assert!(
        !t.source.contains("Native.") && t.source.contains("& 1") && t.source.contains("== 0"),
        "{}",
        t.source
    );
    for (cc, cond) in [
        (13, "!(arg >"),
        (11, "!(arg >="),
        (8, "!(arg <="),
        (5, "!(arg <"),
        (6, "IsNaN(arg)"),
    ] {
        let mut data = example(&[0x1e202008, 0x1a9f07e0 | ((cc ^ 1) << 12), 0xd65f03c0]);
        data.elf[0x7c8..0x7d0].copy_from_slice(&0x830u64.to_le_bytes());
        data.elf[0x838..0x840].copy_from_slice(&0xc0000u64.to_le_bytes());
        let mut m = Model::load(&data).unwrap();
        m.md.methods[0].return_type = 0;
        m.md.methods[0].parameters[0].type_index = 17;
        let t = recover(&m, 0, 128, true).unwrap();
        assert!(
            t.source.contains(cond) && !t.source.contains("Native."),
            "{} {}",
            t.ssa,
            t.source
        );
    }
}
#[test]
fn test_flags_are_bound_to_their_ssa_definition_and_stop_at_calls() {
    // tst w1,#1; mov w1,#0; cset w0,ne; ret
    let t = run(&[0x7200003f, 0x52800001, 0x1a9f07e0, 0xd65f03c0]);
    assert!(
        t.source.contains("arg") && t.source.contains("!= 0") && !t.source.contains("Native.Test"),
        "{}",
        t.source
    );
    let t = run(&[0x7200003f, 0x9400002f, 0x1a9f07e0, 0xd65f03c0]);
    assert!(
        t.source.contains("Native.Test") && !t.source.contains("& 1"),
        "{}",
        t.source
    );
    // Two different flag producers reach this CSET. Do not use either one unconditionally.
    let t = run(&[
        0x34000061, 0x7200003f, 0x14000002, 0x7100043f, 0x1a9f07e0, 0xd65f03c0,
    ]);
    assert!(
        t.source.contains("Native.Test(__nzcv_") && t.source.contains("Native.Flags("),
        "{} {}",
        t.ssa,
        t.source
    );
}

#[test]
fn cmp_normalizes_w_registers_and_managed_booleans() {
    for (kind, cset, needle) in [
        (9u64, 0x1a9fa7e0, "unchecked((int)(arg)) < 0"),
        (10, 0x1a9f17e0, "unchecked((int)(arg)) == 0"),
        (2, 0x1a9f07e0, "return (arg ? 1 : 0);"),
    ] {
        let mut data = example(&[0x7100003f, cset, 0xd65f03c0]);
        data.elf[0x7c8..0x7d0].copy_from_slice(&0x830u64.to_le_bytes());
        data.elf[0x838..0x840].copy_from_slice(&(kind << 16).to_le_bytes());
        let mut m = Model::load(&data).unwrap();
        m.md.methods[0].return_type = 0;
        m.md.methods[0].parameters[0].type_index = 17;
        let t = recover(&m, 0, 128, true).unwrap();
        assert!(t.source.contains(needle), "{} {}", t.ssa, t.source);
    }
}
#[test]
fn extended_compare_shifts_after_widening_and_reads_the_prior_predicate() {
    let t = run(&[0xeb224c3f, 0x1a9f17e0, 0xd65f03c0]);
    assert!(
        t.source.contains("unchecked((long)(uint)(") && t.source.contains("<< 3"),
        "{} {}",
        t.ssa,
        t.source
    );
    // cmp w1,#0; ccmp w1,#3,#4,ne; cset w0,eq; ret
    let t = run(&[0x7100003f, 0x7a431824, 0x1a9f17e0, 0xd65f03c0]);
    assert!(
        t.source.contains("!(arg != 0)")
            && t.source.contains(" || ")
            && !t.source.contains("Native."),
        "{} {}",
        t.ssa,
        t.source
    );
}

#[test]
fn one_carrier_copies_equal_lanes_at_the_original_memory_operations() {
    // ldr d0,[x0,#16]; str w1,[x0,#16]; stur d0,[x0,#20].
    // Overlap and a clobber: the two old fields must be sampled before
    // either write. Reading this.Right at the final store would be wrong.
    let words = [0xfd400800, 0xb9001001, 0xfc014000, 0xd65f03c0];
    let text = packed_literal(&words, 8, [0; 4], false);
    let load = text
        .find(" = (this.Field, this.Right);")
        .unwrap_or_else(|| panic!("{text}"));
    let clobber = text
        .find("this.Field = arg;")
        .unwrap_or_else(|| panic!("{text}"));
    let store = text
        .find("(this.Right, this.Next) = __v")
        .unwrap_or_else(|| panic!("{text}"));
    assert!(
        load < clobber && clobber < store && text.contains("(int, int) __v"),
        "{text}"
    );
    for (ldr, str, decl) in [
        (0x3dc00400, 0x3d800400, "(float, float, float, float) __v"),
        (0xf9400808, 0xf9000808, "(float, float) __x"),
    ] {
        let text = packed_literal(&[ldr, str, 0xd65f03c0], 12, [0; 4], false);
        assert!(
            text.contains(decl) && !text.contains("Native.str") && !text.contains("Native.ldr"),
            "{text}"
        );
    }
}

#[test]
fn carrier_copies_reject_other_uses_gaps_and_unstable_addresses() {
    let load = 0xfd400800;
    let store = 0xfd000800;
    let ret = 0xd65f03c0;
    for code in [
        vec![load, store, store, ret],
        vec![load, 0x54000040, store, ret],
        vec![load, 0xbd001000, ret],
        vec![load, 0xfc010c00, ret],
        vec![load, 0xfd000820, ret],
        vec![load, 0x1e604001, store, ret],
        vec![load, 0x1e604020, store, ret],
        vec![0x6d410000, store, ret],
    ] {
        let text = paired_fields(&code, 20, 0);
        assert!(!text.contains("(int, int) __v"), "{code:x?} {text}");
    }
    for (offset, flags) in [(16, 0), (17, 0), (21, 0), (20, 0x10)] {
        let text = paired_fields(&[load, store, ret], offset, flags);
        assert!(!text.contains("(int, int) __v"), "{text}");
    }
}

#[test]
fn fixed_rounding_distinguishes_source_width_and_result_width() {
    for (word, expected) in [
        (
            0x1e300000,
            "float.ConvertToInteger<int>(float.Floor((float)(arg)))",
        ),
        (
            0x1e690000,
            "double.ConvertToInteger<uint>(double.Ceiling((double)(arg)))",
        ),
        (
            0x9e640000,
            "double.ConvertToInteger<long>(double.Round((double)(arg), System.MidpointRounding.AwayFromZero))",
        ),
        (0x9e390000, "float.ConvertToInteger<ulong>((float)(arg))"),
        (0x1e244000, "float.Round((float)(arg))"),
        (0x1e65c000, "double.Truncate((double)(arg))"),
    ] {
        let mut data = example(&[word, 0xd65f03c0]);
        data.elf[0x7c8..0x7d0].copy_from_slice(&0x830u64.to_le_bytes());
        let fp = if word & (1 << 22) == 0 { 12u64 } else { 13 };
        data.elf[0x838..0x840].copy_from_slice(&(fp << 16).to_le_bytes());
        data.elf[0x7d0..0x7d8].copy_from_slice(&0x840u64.to_le_bytes());
        let integer = 8u64 + u64::from((word >> 16) & 1) + u64::from((word >> 31) * 2);
        data.elf[0x848..0x850].copy_from_slice(&(integer << 16).to_le_bytes());
        let mut m = Model::load(&data).unwrap();
        let method = &mut m.md.methods[0];
        method.flags |= 16;
        method.parameters[0].type_index = 17;
        method.return_type = if expected.contains("ConvertToInteger") {
            18
        } else {
            17
        };
        let out = recover(&m, 0, 128, true).unwrap();
        assert!(out.source.contains(expected), "{} {}", out.ssa, out.source);
        assert_eq!(out.opaque, 0);
    }
}

#[test]
fn imported_fp_calls_bind_separate_input_and_return_banks() {
    // BL 0x4200 followed by RET, or a direct tail branch to the same target.
    for (name, bits, tail, expected) in [
        ("sinf", 12u64, false, "float.Sin((float)(x))"),
        ("atan2", 13, false, "double.Atan2((double)(x), (double)(y))"),
        (
            "powf",
            12,
            true,
            "return float.Pow((float)(x), (float)(y));",
        ),
        ("fmod", 13, false, "((double)(x) % (double)(y))"),
        (
            "ldexpf",
            12,
            false,
            "float.ScaleB((float)(x), unchecked((int)(i)))",
        ),
        ("modf", 13, false, "Native.modf((double)(x), i)"),
        ("sincosf", 12, false, "Native.sincosf((float)(x), i, j);"),
    ] {
        let mut data = example(&[if tail { 0x14000040 } else { 0x94000040 }, 0xd65f03c0]);
        data.elf[0x7c8..0x7d0].copy_from_slice(&0x830u64.to_le_bytes());
        data.elf[0x838..0x840].copy_from_slice(&(bits << 16).to_le_bytes());
        data.elf[0x7d0..0x7d8].copy_from_slice(&0x840u64.to_le_bytes());
        data.elf[0x848..0x850].copy_from_slice(&0x10000u64.to_le_bytes());
        let mut m = Model::load(&data).unwrap();
        let h = crate::helpers::libm::import(name).unwrap();
        m.helpers.insert(0x4200, h);
        let f = &mut m.md.methods[0];
        f.flags |= 16;
        f.return_type = if h.returns { 17 } else { 18 };
        let param = f.parameters[0].clone();
        f.parameters = [("i", 0), ("x", 17), ("j", 0), ("y", 17)]
            .map(|(n, t)| {
                let mut p = param.clone();
                p.name = n.into();
                p.type_index = t;
                p
            })
            .to_vec();
        let out = recover(&m, 0, 128, true).unwrap();
        assert!(out.source.contains(expected), "{} {}", out.ssa, out.source);
        assert!(!out.source.contains("Native.After") && !out.source.contains("Native.Input"));
        assert_eq!(out.unresolved_calls, 0);
    }
}

#[test]
fn metadata_resolver_return_carries_class_but_preserves_the_call_effect() {
    use crate::helpers::Helper;
    let mut input = example(&[
        0x90ffffe0, // adrp x0,0
        0xf9425400, // ldr x0,[x0,#0x4a8]
        0x9400003e, // bl init
        0x52800041, // mov w1,2
        0x94000040, // bl new
        0xd65f03c0,
    ]);
    crate::native::tests::metadata_pointer(&mut input.elf);
    input.elf[0x7c8..0x7d0].copy_from_slice(&0x830u64.to_le_bytes());
    input.elf[0x830..0x838].copy_from_slice(&0x810u64.to_le_bytes());
    input.elf[0x838..0x840].copy_from_slice(&0x1d0000u64.to_le_bytes());
    let check = |input: &Inputs, helper| {
        let mut m = Model::load(input).unwrap();
        m.md.methods[0].return_type = 17;
        m.helpers.insert(0x4200, Helper::new(helper, 1, true));
        m.helpers.insert(
            0x4210,
            Helper::new("il2cpp_codegen_array_new_specific_u32", 2, true),
        );
        recover(&m, 0, 128, true).unwrap().source
    };
    let initialize = "il2cpp_codegen_initialize_runtime_metadata_inline";
    let ok = check(&input, initialize);
    assert!(
        ok.contains("new int[") && ok.matches(initialize).count() == 1,
        "{ok}"
    );
    assert!(!check(&input, "other").contains("new int["));
    let mut changed = Inputs {
        elf: input.elf.clone(),
        metadata: input.metadata.clone(),
    };
    changed.elf[0x873] = 0x40; // Type, not TypeInfo
    assert!(!check(&changed, initialize).contains("new int["));
    input.elf[56] = 3; // no RELRO
    assert!(!check(&input, initialize).contains("new int["));
}

#[test]
fn barrier_is_not_a_result_and_preserves_the_incoming_value() {
    let input = example(&[0xaa0103e0, 0x9400003f, 0xd65f03c0]);
    let mut m = Model::load(&input).unwrap();
    m.helpers.insert(0x4200, crate::helpers::memory::FENCE);
    let b = recover(&m, 0, 128, true).unwrap();
    assert!(
        b.source
            .contains("System.Threading.Thread.MemoryBarrier();")
            && b.source.contains("return arg;"),
        "{}",
        b.source
    );
    assert!(!b.source.contains("Native."));
    m.helpers.insert(
        0x4200,
        crate::helpers::Helper::new("unknown_effect", 0, false),
    );
    assert!(
        recover(&m, 0, 128, true)
            .unwrap()
            .source
            .contains("Native.After")
    );
}

#[test]
fn use_reference_identity_only_for_complete_managed_pointers() {
    let test = |op, ty| {
        let data = example(&[op, 0x1a9f17e0, 0xd65f03c0]);
        let mut m = Model::load(&data).unwrap();
        m.md.methods[0].parameters[0].type_index = ty;
        recover(&m, 0, 128, true).unwrap().source
    };
    let managed = test(0xeb01001f, 16);
    assert!(managed.contains("object.ReferenceEquals"), "{managed}");
    assert!(!test(0x6b01001f, 16).contains("ReferenceEquals"));
    assert!(!test(0xeb01001f, 0).contains("ReferenceEquals"));
    assert!(!test(0xeb01041f, 16).contains("ReferenceEquals"));
}

#[test]
fn reference_stores_need_a_reference_array_and_a_zero_extended_index() {
    let render = |element: u64, idx| {
        let mut data = example(&[idx, 0xaa1f03e2, 0x9400003e, 0xd65f03c0]);
        for (at, word) in [
            (0x7c8, 0x830u64),
            (0x830, element),
            (0x838, 0x1d0000),
            (0x7d0, 0x840),
            (0x848, 0x10000),
        ] {
            data.elf[at..at + 8].copy_from_slice(&word.to_le_bytes());
        }
        let mut m = Model::load(&data).unwrap();
        m.helpers.insert(0x4200, crate::helpers::memory::STORE);
        let f = &mut m.md.methods[0];
        f.flags |= 16;
        f.parameters[0].type_index = 17;
        f.return_type = 18;
        recover(&m, 0, 128, true).unwrap().source
    };
    let ok = render(0x800, 0x52800041);
    assert!(
        ok.contains("((object[])(arg))[2] = (object)(null);"),
        "{ok}"
    );
    for bad in [render(0x810, 0x52800041), render(0x800, 0xd2c00021)] {
        assert!(
            bad.contains("Native.il2cpp_codegen_array_store_ref("),
            "{bad}"
        );
    }
}

#[test]
fn atomic_exchange_requires_a_writable_reference_field_at_the_exact_address() {
    let emit = |ty, offset: u32| {
        let data = example(&[
            0x91000000 | (offset << 10),
            0xaa1f03e2,
            0x9400003e,
            0xd65f03c0,
        ]);
        let mut m = Model::load(&data).unwrap();
        m.md.fields[0].type_index = ty;
        m.md.methods[0].parameters[0].type_index = 16;
        m.md.methods[0].return_type = 16;
        m.helpers.insert(0x4200, crate::helpers::memory::CAS);
        recover(&m, 0, 128, true).unwrap().source
    };
    let ok = emit(16, 16);
    assert!(
        ok.contains("System.Threading.Interlocked.CompareExchange<")
            && ok.contains(">(ref this.Field,"),
        "{ok}"
    );
    for bad in [emit(0, 16), emit(16, 20)] {
        assert!(
            bad.contains("Native.il2cpp_codegen_compare_exchange_ref"),
            "{bad}"
        );
    }
}

#[test]
fn typed_boolean_consumers_preserve_the_low_bit() {
    let source = |kind, words: &[u32]| {
        let mut input = example(words);
        input.elf[0x81a] = kind;
        let model = Model::load(&input).unwrap();
        recover(&model, 0, 128, false).unwrap().source
    };
    // mov w8,#1; bic w0,w8,w1; ret
    let neg = [0x52800028, 0x0a210100, 0xd65f03c0];
    let text = source(2, &neg);
    assert!(text.contains("return !(arg);"), "{text}");
    assert!(!source(8, &neg).contains("!(arg)"));
    assert!(!source(2, &[neg[0], 0x0a210500, neg[2]]).contains("!(arg)"));
    // Alternate between an evaluated Boolean call and a numerical input.
    // Values other than 0 and 1 cannot use ordinary nonzero conversion.
    for (literal, expected) in [(0u32, "false"), (1, "true"), (2, "is bool")] {
        let code = [
            0xb4000061,
            0x9400002f,
            0x14000002,
            0x52800000 | (literal << 5),
            0x12000000,
            0xd65f03c0,
        ];
        let text = source(2, &code);
        assert!(text.contains(expected), "{text}");
        if literal == 2 {
            assert!(text.contains(" & 1) != 0"), "{text}");
        } else {
            assert!(
                text.contains("bool __x0_")
                    && !text.contains("dynamic __x0_")
                    && !text.contains("Convert.ToBoolean"),
                "{text}"
            );
        }
        assert_eq!(text.matches("this.Do(").count(), 1);
    }
}

#[test]
fn scalar_demands_follow_only_unanimous_copies_and_conversions() {
    let fp = |code: &[u32], kind: u64| {
        let mut data = example(code);
        data.elf[0x7c8..0x7d0].copy_from_slice(&0x830u64.to_le_bytes());
        data.elf[0x838..0x840].copy_from_slice(&(kind << 16).to_le_bytes());
        let mut m = Model::load(&data).unwrap();
        m.md.methods[0].return_type = 17;
        recover(&m, 0, 128, true).unwrap().source
    };
    const RET: u32 = 0xd65f03c0;
    for (kind, mov, conv, expected) in [
        (12, 0x1e204020, 0x1e624020, "Int32BitsToSingle"),
        (13, 0x1e604020, 0x1e22c020, "Int64BitsToDouble"),
    ] {
        // sub sp,#16; ldr q1,[sp]; fmov s0,s1 or d0,d1; add sp,#16; ret
        let text = fp(&[0xd10043ff, 0x3dc003e1, mov, 0x910043ff, RET], kind);
        assert_eq!(
            text.matches("Native.StackRead_ldr16(-16)").count(),
            1,
            "{text}"
        );
        assert!(
            text.contains(expected) && !text.contains("Native.Lane_"),
            "{text}"
        );
        let mixed = fp(
            &[0xd10043ff, 0x3dc003e1, 0x3d800001, mov, 0x910043ff, RET],
            kind,
        );
        assert!(!mixed.contains(expected), "{mixed}");
        let zero = fp(&[0x2f00e401, conv, RET], kind);
        assert!(!zero.contains("Native.Neon_movi"), "{zero}");
    }
    // D0 read as two Singles. Reading the result as a Double or
    // writing the whole register must keep the original vector.
    let mut pair = vec![
        0xd10043ff, 0xfd4003e0, 0x0e20d401, 0x5e0c0422, 0x7ea2d420, 0x910043ff, RET,
    ];
    let text = fp(&pair, 12);
    assert!(
        text.contains("Vector2") && text.contains(".Y") && text.contains(".X"),
        "{text}"
    );
    assert_eq!(
        text.matches("Native.StackRead_ldr8(-16)").count(),
        1,
        "{text}"
    );
    pair.insert(4, 0x3d800001);
    let mixed = fp(&pair, 12);
    assert!(mixed.contains("Native.Neon_fadd_2s"), "{mixed}");
    // ldr q0, [x0]; fmul v0.2s,v0.2s,v0.s[1]
    let code = [0x3dc00000, 0x0fa09000, 0x1e202008, RET];
    let low = fp(&code, 12);
    assert!(
        !low.contains("Neon_fmul") && low.contains(", 1)") && low.contains(", 0)"),
        "{low}"
    );
    let mixed = fp(&code, 13);
    assert!(mixed.contains("Neon_fmul"), "{mixed}");
}

#[test]
fn movi_zero_is_typed_at_each_memory_or_fp_use() {
    const ZERO: u32 = 0x6f00e400; // movi v0.2d,#0
    const RET: u32 = 0xd65f03c0;
    let code = [ZERO, 0x3d800000, 0xfd000000, 0xbd000000, RET];
    let body = run(&code).source;
    for store in [
        "Native.str16(this, default(global::System.UInt128))",
        "Native.str8(this, 0UL)",
        "Native.str4(this, 0U)",
    ] {
        assert!(body.contains(store), "{body}");
    }
    // STP Q0,Q0 consumes both lanes twice, at distinct frame offsets.
    let frame = run(&[0xd10083ff, ZERO, 0xad0003e0, 0x94000100, 0x910083ff, RET]).source;
    for offset in [-32, -16] {
        assert!(
            frame.contains(&format!(
                "Native.StackWrite16({offset}, default(global::System.UInt128))"
            )),
            "{frame}"
        );
    }
    // D0 with a mixed use must keep the independent scalar observation.
    for (kind, fp) in [(12, "0.0F"), (13, "0.0D")] {
        let src = spilled_scalar_call(&[0x2f00e400, 0xfd000000], &[], kind, 9).source;
        assert!(
            src.contains(&format!("Use({fp},")) && src.contains("Native.str8(this, 0UL)"),
            "{src}"
        );
    }
}

#[test]
fn vector_store_cannot_guess_a_zero_or_hide_another_use() {
    const ZERO: u32 = 0x6f00e400;
    const RET: u32 = 0xd65f03c0;
    for code in [
        vec![0x6f07e7e0, 0x3d800000, RET],                   // all ones
        vec![0x6f00e420, 0x3d800000, RET],                   // one nonzero byte in each half
        vec![ZERO, 0x3dc00000, 0x3d800000, RET],             // unknown vector overwrites zero
        vec![ZERO, 0x94000100, 0x3d800000, RET],             // clobbered by a call
        vec![ZERO, 0x34000041, 0x6f07e7e0, 0x3d800000, RET], // conflicting phi
    ] {
        let text = run(&code).source;
        assert!(
            text.contains("Native.str16(") && !text.contains("System.UInt128"),
            "{code:x?} {text}"
        );
    }
    // One store sees known bits, the subsequent vector arithmetic still
    // needs the entire register. Do not substitute a scalar at the producer.
    let body = run(&[ZERO, 0x3d800000, 0x4e20d400, 0x3d800000, RET]).source;
    assert_eq!(body.matches("System.UInt128").count(), 1, "{body}");
    assert_eq!(body.matches("Native.str16").count(), 2, "{body}");
    assert!(body.contains("Native.Neon_movi_2d(0)"), "{body}");
}

#[test]
fn scalar_consumers_narrow_movi_through_phi_only_at_known_width() {
    let recover_fp = |code: &[u32], kind: u64| {
        let mut data = example(code);
        data.elf[0x7c8..0x7d0].copy_from_slice(&0x830u64.to_le_bytes());
        data.elf[0x838..0x840].copy_from_slice(&(kind << 16).to_le_bytes());
        let mut m = Model::load(&data).unwrap();
        m.md.methods[0].return_type = 17;
        recover(&m, 0, 128, true).unwrap().source
    };
    // cbz x0,zero ; ldr s0,[x0,#16] ; b done ; zero: movi d0,#0 ; done: ret
    let mut code = vec![0xb4000060, 0xbd401000, 0x14000002, 0x2f00e400, 0xd65f03c0];
    for (kind, load, expected) in [(12, 0xbd401000, "0.0F"), (13, 0xfd400800, "0.0D")] {
        code[1] = load;
        let src = recover_fp(&code, kind);
        assert!(
            src.contains(expected) && !src.contains("Neon_movi"),
            "{src}"
        );
    }
    // Both the phi result and the original vector have other uses.
    for before_join in [true, false] {
        let mut wide = code.clone();
        if before_join {
            wide[2] = 0x14000003;
        }
        wide.insert(4, 0x3d800400); // str q0,[x0,#16]
        let src = recover_fp(&wide, 13);
        assert!(src.contains("Neon_movi"), "{src}");
    }
    // A full-vector arithmetic operation is not a scalar consumer.
    let src = recover_fp(&[0x2f00e400, 0x4e20d400, 0xd65f03c0], 12);
    assert!(src.contains("Neon_movi"), "{src}");
    // Two scalar observations may agree even through a join. Changing
    // FCMP to D0 requires the original register bits again.
    let mut shared = code.clone();
    shared[1] = 0xbd401000;
    shared.insert(4, 0x1e202008); // fcmp s0,#0
    let same = recover_fp(&shared, 12);
    assert!(
        same.contains("0.0F") && !same.contains("Neon_movi"),
        "{same}"
    );
    shared[4] = 0x1e602008; // fcmp d0,#0
    let mixed = recover_fp(&shared, 12);
    assert!(mixed.contains("Neon_movi"), "{mixed}");
    for (cmp, ok) in [(0x1e202008, true), (0x1e602008, false)] {
        let text = recover_fp(&[0x2f00e400, cmp, 0xd65f03c0], 12);
        assert_eq!(!text.contains("Neon_movi"), ok, "{text}");
    }
    // fmul s0,s2,v3.s[1] consumes a different lane of V3, even
    // though the operation and the destination are scalar.
    let lane = recover_fp(&[0x2f00e603, 0x5fa39040, 0xd65f03c0], 12);
    assert!(
        lane.contains("Neon_movi") && lane.contains(", 1)"),
        "{lane}"
    );
    // Both operands alias V6. Only the scalar read sees its zero low word.
    let alias = recover_fp(&[0x2f00e606, 0x5fa690c0, 0xd65f03c0], 12);
    assert!(
        alias.contains("0.0F * Native.Lane_s(") && alias.contains(", 1)"),
        "{alias}"
    );
    // MOVI D0, #0xffffffffffffffff is NaN at both scalar widths.
    for kind in [12, 13] {
        let src = recover_fp(&[0x2f07e7e0, 0xd65f03c0], kind);
        assert!(src.contains("Neon_movi"), "{src}");
    }
    let src = recover_fp(&[0x0f026440, 0xd65f03c0], 12);
    assert!(src.contains("return 32.0F;"), "{src}");
}

#[test]
fn entry_integer_bits_are_reinterpreted_at_the_managed_use_only() {
    let invoke = |actual: u64, expected: u64, narrow: bool| {
        // mov w19,w1; mov w1,w19; bl callee; ret
        let mut input = example(&[
            if narrow { 0x2a0103f3 } else { 0xaa0103f3 },
            if narrow { 0x2a1303e1 } else { 0xaa1303e1 },
            0x9400007e,
            0xd65f03c0,
        ]);
        input.elf[0x7c8..0x7d0].copy_from_slice(&0x830u64.to_le_bytes());
        input.elf[0x838..0x840].copy_from_slice(&(actual << 16).to_le_bytes());
        input.elf[0x7d0..0x7d8].copy_from_slice(&0x840u64.to_le_bytes());
        input.elf[0x848..0x850].copy_from_slice(&(expected << 16).to_le_bytes());
        let mut m = Model::load(&input).unwrap();
        m.md.methods[0].parameters[0].type_index = 17;
        let mut called = m.md.methods[0].clone();
        called.name = "Take".into();
        called.parameters[0].type_index = 18;
        m.md.methods.push(called);
        m.addresses.push(Some(0x4300));
        m.address_map
            .insert(0x4300, crate::model::AddressMethods::Single(1));
        recover(&m, 0, 128, true).unwrap().source
    };
    for (a, b, narrow, want) in [
        (9, 8, true, "int"),
        (8, 9, false, "uint"),
        (10, 11, false, "ulong"),
        (11, 10, false, "long"),
    ] {
        let src = invoke(a, b, narrow);
        assert!(
            src.contains(&format!("Take(unchecked(({want})(arg)))")),
            "{src}"
        );
    }
    assert!(!invoke(10, 11, true).contains("Take(unchecked((ulong)"));
    assert!(invoke(9, 9, true).contains("Take(arg)"));
}

fn predicate_source(ops: &[u32], parameter: i32, result: i32) -> String {
    let mut data = example(ops);
    data.elf[0x7d0..0x7d8].copy_from_slice(&0x840u64.to_le_bytes());
    data.elf[0x848..0x850].copy_from_slice(&0x20000u64.to_le_bytes());
    let mut m = Model::load(&data).unwrap();
    m.md.methods[0].parameters[0].type_index = parameter;
    m.md.methods[0].return_type = result;
    recover(&m, 0, 128, true).unwrap().source
}

#[test]
fn boolean_call_packs_cset_but_not_masks_or_integer_formals() {
    let invoke = |param, result, op| {
        let mut input = example(&[0x7100003f, op, 0x9400007e, 0xd65f03c0]);
        input.elf[0x7d0..0x7d8].copy_from_slice(&0x840u64.to_le_bytes());
        input.elf[0x848..0x850].copy_from_slice(&0x20000u64.to_le_bytes());
        let mut m = Model::load(&input).unwrap();
        m.md.methods[0].parameters[0].type_index = param;
        let mut called = m.md.methods[0].clone();
        called.name = "Observe".into();
        called.parameters[0].type_index = result;
        m.md.methods.push(called);
        m.addresses.push(Some(0x4300));
        m.address_map
            .insert(0x4300, crate::model::AddressMethods::Single(1));
        recover(&m, 0, 128, true).unwrap().source
    };
    let eq = invoke(18, 18, 0x1a9f17e1);
    assert!(eq.contains("Observe(!(arg))"), "{eq}");
    let ne = invoke(18, 18, 0x1a9f07e1);
    assert!(ne.contains("Observe(arg)"), "{ne}");
    let num = invoke(0, 18, 0x1a9f07e1);
    assert!(num.contains("!= 0") && !num.contains("? 1 : 0"), "{num}");
    let mask = invoke(0, 18, 0x5a9f03e1);
    assert!(mask.contains("? -1 : 0"), "{mask}");
    let raw = invoke(18, 0, 0x1a9f07e1);
    assert!(raw.contains("? 1 : 0"), "{raw}");
}

#[test]
fn boolean_phi_requires_proven_bits_on_every_edge() {
    let run = |first, second, result| {
        predicate_source(
            &[first, 0x34000061, 0x7100043f, second, 0xd65f03c0],
            0,
            result,
        )
    };
    let joined = run(0x2a1f03e0, 0x1a9f07e0, 18);
    assert!(
        joined.contains("bool __x0_")
            && joined.contains(" = false;")
            && !joined.contains("? 1 : 0"),
        "{joined}"
    );
    for t in [
        run(0x52800040, 0x1a9f07e0, 18),
        run(0x2a1f03e0, 0x5a9f03e0, 18),
        run(0x2a1f03e0, 0x1a9f07e0, 0),
    ] {
        assert!(t.contains("? 1 : 0") || t.contains("? -1 : 0"), "{t}");
        assert!(!t.contains("bool __x0_"), "{t}");
    }
}

#[test]
fn boolean_tests_preserve_only_supported_comparisons() {
    let run = |word, cc| predicate_source(&[word, cc, 0xd65f03c0], 18, 18);
    for word in [0x7100003f, 0x7200003f] {
        let t = run(word, 0x1a9f07e0);
        assert!(!t.contains("? 1 : 0") && t.contains("arg"), "{t}");
    }
    for (word, cc) in [
        (0x7100083f, 0x1a9f07e0),
        (0x7100003f, 0x1a9f27e0),
        (0x721f003f, 0x1a9f07e0),
    ] {
        let t = run(word, cc);
        assert!(t.contains("? 1 : 0"), "{t}");
    }
}

#[test]
fn zero_comparison_requires_full_width_reference_and_equality() {
    let run = |cmp, set, kind| predicate_source(&[cmp, set, 0xd65f03c0], kind, 18);
    for cmp in [0xf100003f, 0xeb1f003f] {
        // cmp x1,#0 or xzr
        for (set, want) in [(0x1a9f07e0, "arg is not null"), (0x1a9f17e0, "arg is null")] {
            let src = run(cmp, set, 16);
            assert!(src.contains(want), "{src}");
        }
    }
    for (cmp, set, ty) in [
        (0x7100003f, 0x1a9f07e0, 16), // cmp w1,#0
        (0xf100043f, 0x1a9f07e0, 16), // cmp x1,#1
        (0xf100003f, 0x1a9f27e0, 16), // carry test
        (0xf100003f, 0x1a9f07e0, 0),  // integer operand
    ] {
        let src = run(cmp, set, ty);
        assert!(!src.contains("null"), "{src}");
    }
}

#[test]
fn register_logic_only_combines_boolean_results_with_proven_bits() {
    let run = |ins, ret| {
        predicate_source(
            &[
                0x52802e48, 0x7100243f, 0x1ac12508, 0x1a9f27e9, ins, 0xd65f03c0,
            ],
            0,
            ret,
        )
    };
    let src = run(0x0a080120, 18);
    assert!(
        src.contains("& 1) != 0") && !src.contains("? 1 : 0"),
        "{src}"
    );
    for (ins, ret) in [
        (0x0a080120, 0),  // integer result
        (0x0a080520, 18), // shifted operand
        (0x2a080120, 18), // ORR with a noncanonical integer
        (0x4a080120, 18), // EOR with a noncanonical integer
    ] {
        let src = run(ins, ret);
        assert!(src.contains("? 1 : 0"), "{src}");
    }
    for (ins, op) in [(0x0a080120, "&"), (0x2a080120, "|"), (0x4a080120, "^")] {
        let src = predicate_source(
            &[
                0x7100243f, 0x1a9f27e9, 0x7100083f, 0x1a9f07e8, ins, 0xd65f03c0,
            ],
            0,
            18,
        );
        assert!(src.contains(op) && !src.contains("? 1 : 0"), "{src}");
    }
}

#[test]
fn boolean_move_and_inversion_keep_their_integer_uses() {
    let run = |op, arg, ret| predicate_source(&[0x2a0103e8, op, 0xd65f03c0], arg, ret);
    let copy = run(0x12000100, 18, 18);
    assert!(copy.contains("return arg;"), "{copy}");
    let inverted = run(0x52000100, 18, 18);
    assert!(inverted.contains("!(arg)"), "{inverted}");
    let raw = run(0x52000100, 18, 0);
    assert!(raw.contains("? 1 : 0"), "{raw}");
    for (op, ty) in [(0x52000100, 0), (0x521f0100, 18)] {
        let src = run(op, ty, 18);
        assert!(!src.contains("!(arg)"), "{src}");
    }
}

#[test]
fn zero_return_needs_a_managed_reference_signature_for_null() {
    for (kind, want) in [
        (0x1cu64, "null"),
        (0x12, "null"),
        (0xe, "null"),
        (8, "0"),
        (0x18, "0"),
        (0x13, "0"),
    ] {
        let mut input = example(&[0xaa1f03e0, 0xd65f03c0]);
        input.elf[0x7c8..0x7d0].copy_from_slice(&0x830u64.to_le_bytes());
        input.elf[0x838..0x840].copy_from_slice(&(kind << 16).to_le_bytes());
        let mut m = Model::load(&input).unwrap();
        m.md.methods[0].return_type = 17;
        let src = recover(&m, 0, 128, true).unwrap().source;
        assert!(src.contains(&format!("return {want};")), "{src}");
    }
}

#[test]
fn managed_consumers_require_the_exact_metadata_resolver_output() {
    use crate::helpers::Helper;
    let run = |slot: u64, extra: u32, alloc: bool, relro: bool| {
        let mut data = example(&[
            0x90ffffe0, 0xf9425400, 0x9400003e, // resolve at 4200
            extra, 0xaa1303e0, 0x9400003f, 0xd65f03c0, // move x0,x19; raise at 4210
        ]);
        if alloc {
            data.elf[0x10c..0x110].copy_from_slice(&0x94000041u32.to_le_bytes());
            data.elf[0x110..0x114].copy_from_slice(&0xd65f03c0u32.to_le_bytes());
        }
        crate::native::tests::metadata_pointer(&mut data.elf);
        data.elf[0x870..0x878].copy_from_slice(&slot.to_le_bytes());
        if !relro {
            data.elf[56] = 3;
        }
        let mut m = Model::load(&data).unwrap();
        // A verbose label must not leave an otherwise dead slot load.
        m.md.methods[0].name = "LongName".repeat(24).into();
        m.md.types[0].generic_container = -1;
        m.helpers.insert(
            0x4200,
            Helper::new("il2cpp_codegen_initialize_runtime_metadata_inline", 1, true),
        );
        m.helpers.insert(
            0x4210,
            if alloc {
                Helper::new("il2cpp_object_new", 1, true)
            } else {
                Helper::new("il2cpp_codegen_raise_exception", 2, false)
            },
        );
        recover(&m, 0, 128, true).unwrap().source
    };
    let class = 0x20000021;
    let current = 0x60000001;
    let mov = 0xaa0003e1;
    let init = "il2cpp_codegen_initialize_runtime_metadata_inline";
    for (s, expected) in [
        (run(class, 0, true, true), "Native.Allocate<"),
        (run(current, mov, false, true), "throw "),
    ] {
        assert!(
            s.contains(expected)
                && !s.contains(init)
                && !s.contains("Native.MetadataSlot(")
                && s.contains("IL2CPP metadata initialization"),
            "{s}"
        );
    }
    for s in [
        run(current, 0x2a0003e1, false, true),
        run(current, mov, false, false),
        run(class, mov, false, true),
        run(class, 0, true, false),
        run(current, 0, true, true),
    ] {
        assert!(s.contains(init), "{s}");
    }
}

#[test]
fn eliminate_scaled_addresses_only_for_complete_array_uses() {
    let run = |ops: &[u32]| {
        let mut data = example(ops);
        for (at, word) in [(0x7c8, 0x830u64), (0x830, 0x810), (0x838, 0x1d0000)] {
            data.elf[at..at + 8].copy_from_slice(&word.to_le_bytes());
        }
        let mut m = Model::load(&data).unwrap();
        let f = &mut m.md.methods[0];
        f.flags |= 16;
        let mut index = f.parameters[0].clone();
        index.name = "index".to_owned().into();
        f.return_type = index.type_index;
        f.parameters[0].type_index = 17;
        f.parameters.push(index);
        recover(&m, 0, 128, true).unwrap().source
    };
    const ADDRESS: u32 = 0x8b21c80c; // add x12,x0,w1,sxtw #2
    const LOAD: u32 = 0xb9402180;
    const STORE: u32 = 0xb9002180;
    const RET: u32 = 0xd65f03c0;
    let clean = run(&[ADDRESS, LOAD, STORE, RET]);
    assert_eq!(clean.matches("arg[(int)(index)]").count(), 2, "{clean}");
    assert!(
        !clean.contains("arg + ") && !clean.contains("Native."),
        "{clean}"
    );
    for ops in [
        &[ADDRESS, LOAD, STORE, 0xaa0c03e0, RET][..], // address escapes
        &[ADDRESS, LOAD, 0x39008180, RET],            // partial overwrite
        &[0x8b21c40c, LOAD, STORE, RET],              // wrong stride
        &[ADDRESS, LOAD, 0xf900018c, RET],            // also stored as data
    ] {
        let raw = run(ops);
        assert!(raw.contains("arg + "), "{ops:x?} {raw}");
    }
}

#[test]
fn constant_index_uses_ssa_definition_and_real_field_width() {
    const LOAD: u32 = 0xb8686800; // ldr w0,[x0,x8]
    const SCALED: u32 = 0xb8685800; // ldr w0,[x0,w8,uxtw #2]
    const RET: u32 = 0xd65f03c0;
    const IMM: u32 = 0x52800208; // movz w8,#16
    for words in [
        &[IMM, LOAD, RET][..],
        &[0x52800088, SCALED, RET],    // #4 scaled by element width
        &[IMM, 0xb8286801, LOAD, RET], // store to same field
    ] {
        let v = run(words);
        assert!(
            v.source.contains("this.Field") && !v.source.contains("Native."),
            "{}",
            v.source
        );
    }
    for words in [
        &[0x52800228, LOAD, RET][..],              // offset 17
        &[IMM, 0x38686800, RET],                   // byte of int
        &[IMM, 0xaa0103e8, LOAD, RET],             // replacement definition
        &[IMM, 0x34000041, 0x52800008, LOAD, RET], // conflicting phi
        &[IMM, SCALED, RET],                       // offset 64
    ] {
        let v = run(words);
        assert!(
            v.source.contains("Native.") && !v.source.contains("this.Field"),
            "{}",
            v.source
        );
    }
}

#[test]
fn float_array_requires_exact_bits_and_matching_element() {
    let write = |kind: u64, src: u32, store: u32| {
        let mut data = example(&[src, store, 0xd65f03c0]);
        for (at, word) in [
            (0x7c8, 0x830u64),
            (0x830, 0x840),
            (0x838, 0x1d0000),
            (0x848, kind << 16),
            (0x7d0, 0x860),
            (0x868, 0x10000),
        ] {
            data.elf[at..at + 8].copy_from_slice(&word.to_le_bytes());
        }
        let mut m = Model::load(&data).unwrap();
        let f = &mut m.md.methods[0];
        f.flags |= 16;
        f.parameters[0].type_index = 17;
        f.return_type = 18;
        recover(&m, 0, 128, true).unwrap().source
    };
    const ONE: u32 = 0x52a7f008; // movz w8,#0x3f80,lsl #16
    const STORE: u32 = 0xb9002008;
    let good = write(12, ONE, STORE);
    assert!(good.contains("arg[0] = 1.0F;"), "{good}");
    let zero = write(12, 0x52b00008, STORE);
    assert!(zero.contains("arg[0] = -0.0F;"), "{zero}");
    let double = write(13, 0xd2e7fe08, 0xf9001408);
    assert!(double.contains("arg[1] = 1.0D;"), "{double}");
    for raw in [
        write(13, ONE, STORE),
        write(12, 0xaa0103e8, STORE),
        write(12, ONE, 0xb9001808),
    ] {
        assert!(raw.contains("Native.str4("), "{raw}");
    }
}

#[test]
fn indexed_bool_xor_stays_numeric_for_an_integer_consumer() {
    // movz w8,#16; ldrb w8,[x0,x8]; eor w0,w8,#1; ret
    let mut data = example(&[0x52800208, 0x38686808, 0x52000100, 0xd65f03c0]);
    data.elf[0x7c8..0x7d0].copy_from_slice(&0x830u64.to_le_bytes());
    data.elf[0x83a] = 2;
    let mut m = Model::load(&data).unwrap();
    m.md.fields[0].type_index = 17;
    m.md.methods[0].return_type = 1;
    let text = recover(&m, 0, 128, true).unwrap().source;
    assert!(
        text.contains("public int Do") && text.contains("this.Field") && text.contains("? 1 : 0)"),
        "{text}"
    );
    m.md.methods[0].return_type = 17;
    let text = recover(&m, 0, 128, true).unwrap().source;
    assert!(text.contains("return !("), "{text}");
}

fn spilled_scalar_call(prefix: &[u32], after: &[u32], kind: u64, count: usize) -> Recovered {
    let mut code = vec![0xd10083ff, 0x52a7f008]; // sub sp,sp,#32; mov w8,#0x3f800000
    code.extend(prefix);
    code.push(0x94000000 | (49 - code.len() as u32)); // bl 0x41c4
    code.extend(after);
    code.extend([0x910083ff, 0xd65f03c0]);
    let mut data = example(&code);
    data.elf[0x7c8..0x7d0].copy_from_slice(&0x830u64.to_le_bytes());
    data.elf[0x838..0x840].copy_from_slice(&(kind << 16).to_le_bytes());
    let mut m = Model::load(&data).unwrap();
    let mut sink = m.md.methods[0].clone();
    sink.flags |= 0x10;
    sink.name = "Use".into();
    sink.parameters[0].type_index = 17;
    sink.parameters = vec![sink.parameters[0].clone(); count];
    m.md.methods.push(sink);
    m.address_map.insert(
        0x41c4,
        crate::model::AddressMethods::Single(m.md.methods.len() - 1),
    );
    recover(&m, 0, 128, true).unwrap()
}

#[test]
fn outbound_stack_argument_uses_the_final_complete_definition() {
    const STORE: u32 = 0xb90003e8; // str w8,[sp]
    let emit = |pre: &[u32], post: &[u32]| spilled_scalar_call(pre, post, 12, 9).source;
    let good = emit(&[STORE], &[]);
    assert!(
        good.contains(", 1.0F)") && !good.contains("StackWrite"),
        "{good}"
    );
    let read = emit(&[STORE], &[0xbd4003e1]); // ldr s1,[sp] after BL
    assert!(
        read.contains(", 1.0F)") && read.contains("StackWrite") && read.contains("StackRead"),
        "{read}"
    );
    let zero = emit(&[STORE, 0xb90003ff], &[]);
    assert!(
        zero.contains(", 0.0F)") && !zero.contains(", 1.0F)"),
        "{zero}"
    );
    for uncertain in [
        vec![],
        vec![0xb9000be8],                    // different slot
        vec![STORE, 0x790007ff],             // overlapping halfword
        vec![STORE, 0xb9000001],             // possible alias
        vec![STORE, 0xb8213002],             // atomic modification through a possible alias
        vec![STORE, 0x94000100],             // intervening call
        vec![STORE, 0x34000041, 0xd503201f], // not the same block
        vec![0xf90003e8],                    // wrong store width
        vec![0x52bff008, STORE],             // infinity
    ] {
        let text = emit(&uncertain, &[]);
        assert!(text.contains("Native.StackArg()"), "{uncertain:x?} {text}");
    }
    let pair = spilled_scalar_call(&[STORE, 0xb9000bff], &[], 12, 10).source;
    assert!(pair.contains(", 1.0F, 0.0F)"), "{pair}");
    let wide = spilled_scalar_call(&[0xa9007fe8], &[], 11, 10).source; // stp x8,xzr,[sp]
    assert!(wide.contains(", 1065353216UL, 0UL)"), "{wide}");
    let integer = spilled_scalar_call(&[STORE], &[], 8, 9).source;
    assert!(integer.contains(", 1065353216)"), "{integer}");
}

#[test]
fn direct_arguments_require_a_boolean_signature_and_canonical_bits() {
    let call = |kind, word| spilled_scalar_call(&[word], &[], kind, 1).source;
    for (kind, word, expected) in [
        (2, 0x52800020, "Use(true)"),
        (2, 0x52800000, "Use(false)"),
        (2, 0x52800040, "Use(2)"),
        (8, 0x52800020, "Use(1)"),
        (8, 0x52800000, "Use(0)"),
    ] {
        let body = call(kind, word);
        assert!(body.contains(expected), "{body}");
    }
}

#[test]
fn converted_fp_select_keeps_a_signed_word_and_exact_infinity() {
    for (literal, transfer, flag, convert, expected) in [
        (
            0xd2effe08,
            0x9e670101,
            0x1e612000,
            0x1e780009,
            "double.PositiveInfinity",
        ),
        (
            0xd2fffe08,
            0x9e670101,
            0x1e612000,
            0x1e700009,
            "double.NegativeInfinity",
        ),
        (
            0x52aff008,
            0x1e270101,
            0x1e212000,
            0x1e300009,
            "float.PositiveInfinity",
        ),
        (
            0x52bff008,
            0x1e270101,
            0x1e212000,
            0x1e380009,
            "float.NegativeInfinity",
        ),
    ] {
        let build = |op| {
            run(&[
                literal, op, transfer, 0x52b00008, flag, 0x1a890100, 0xd65f03c0,
            ])
            .source
        };
        let signed = build(convert);
        assert!(
            signed.contains(expected)
                && signed.contains("int.MinValue")
                && !signed.contains("Bitcast_"),
            "{signed}"
        );
        let unsigned = build(convert | (1 << 16));
        assert!(
            !unsigned.contains("int.MinValue") && unsigned.contains("0x80000000"),
            "{unsigned}"
        );
    }
    let nan = run(&[0xd2efff08, 0x9e670101, 0x1e612000, 0x1a9f17e0, 0xd65f03c0]).source;
    assert!(
        !nan.contains("Infinity") && nan.contains("Bitcast_d"),
        "{nan}"
    );
}

#[test]
fn converted_selection_observes_zero_extension_of_w_writes() {
    let code = [
        0xd2effe08, 0x1e780009, 0x9e670101, 0x52b00008, 0x1e612000, 0x1a890100, 0xd65f03c0,
    ];
    for (kind, expected) in [
        (9u64, "(uint)("),
        (10, "(long)(uint)("),
        (11, "(ulong)(uint)("),
    ] {
        let mut pair = example(&code);
        pair.elf[0x818..0x820].copy_from_slice(&(kind << 16).to_le_bytes());
        let model = Model::load(&pair).unwrap();
        let text = recover(&model, 0, 128, true).unwrap().source;
        assert!(
            text.contains("int.MinValue") && text.contains(expected),
            "{text}"
        );
    }
    let mut wide = code.to_vec();
    wide.insert(6, 0xd360fc00); // lsr x0, x0, #32
    let text = run(&wide).source;
    assert!(!text.contains("int.MinValue"), "{text}");
}

#[test]
fn typed_fp_math_and_fixed_conversion_keep_scalar_shapes() {
    for (op, expected) in [
        (0x7ea1d400, "float.Abs("),
        (0x7ee1d400, "double.Abs("),
        (0x1e218800, "-((float)"),
        (0x1f010800, "float.FusedMultiplyAdd("),
        (0x1e21c000, "float.Sqrt("),
        (0x1e438000, "double.ScaleB("),
        (0x1e02e400, "float.ScaleB("),
        (0x9e030000, "-64)"),
        (0x1e18e400, "float.ConvertToInteger<int>(float.ScaleB("),
        (0x9e590000, "double.ConvertToInteger<ulong>(double.ScaleB("),
    ] {
        let mut pair = example(&[op, 0xd65f03c0]);
        let kind = if matches!(op, 0x7ee1d400 | 0x1e438000) {
            13u64
        } else if matches!(op, 0x1e18e400 | 0x9e590000) {
            8
        } else {
            12
        };
        pair.elf[0x818..0x820].copy_from_slice(&(kind << 16).to_le_bytes());
        let model = Model::load(&pair).unwrap();
        let text = recover(&model, 0, 128, true).unwrap().source;
        assert!(text.contains(expected), "{op:x} {text}");
    }
    for op in [0x5f39fc00, 0x5f39e400, 0x0f39e400] {
        let text = run(&[op, 0xd65f03c0]).source;
        assert!(!text.contains("ScaleB("), "{text}");
    }
}

#[test]
fn divides_form_remainders_only_for_an_exact_single_use() {
    for (div, mul) in [(0x1ac10c02, 0x1b018040), (0x9ac10802, 0x9b028020)] {
        let text = run(&[div, mul, 0xd65f03c0]).source;
        assert!(text.contains(" % ") && !text.contains("Native."), "{text}");
        for bad in [
            mul ^ 0x80000000,
            mul ^ (1 << 10),
            mul ^ (1 << 16),
            mul ^ (1 << 5),
        ] {
            let text = run(&[div, bad, 0xd65f03c0]).source;
            assert!(!text.contains(" % "), "{bad:x} {text}");
        }
        let text = run(&[div, mul, 0x0b020000, 0xd65f03c0]).source;
        assert!(!text.contains(" % ") && text.contains(" / "), "{text}");
    }
}

#[test]
fn divided_words_survive_copy_widening_and_signed_comparison() {
    let emit = |div, ops: &[u32], kind: u64| {
        let mut words = vec![div];
        words.extend_from_slice(ops);
        words.push(0xd65f03c0);
        let mut pair = example(&words);
        pair.elf[0x7c8..0x7d0].copy_from_slice(&0x830u64.to_le_bytes());
        pair.elf[0x838..0x840].copy_from_slice(&(kind << 16).to_le_bytes());
        let mut m = Model::load(&pair).unwrap();
        let f = &mut m.md.methods[0];
        f.flags |= 16;
        f.return_type = 17;
        let mut p = f.parameters[0].clone();
        p.name = "divisor".into();
        f.parameters.push(p);
        recover(&m, 0, 128, true).unwrap().source
    };
    for op in [0x1ac10c08, 0x1ac10808] {
        for copy in [0x2a0803e0, 0xaa0803e0, 0xd37ff900] {
            let text = emit(op, &[copy], 10);
            assert!(
                text.contains("(long)(uint)") && !text.contains("Native."),
                "{text}"
            );
        }
    }
    let text = emit(0x1ac10808, &[0x7100011f, 0x1a9fa7e0], 8);
    assert!(
        text.contains("unchecked((int)") && text.contains(" < 0"),
        "{text}"
    );
}

#[test]
fn mixed_q_stack_reader_keeps_raw_store_and_projects_only_scalar_uses() {
    let body = |input| {
        let data = example(&[
            0xd10043ff, input, 0x3d800001, 0x5fa19020, 0xbd000400, 0x910043ff, 0xd65f03c0,
        ]);
        recover(&Model::load(&data).unwrap(), 0, 128, true)
            .unwrap()
            .source
    };
    // ldr q1,[sp]; str q1,[x0]; fmul s0,s1,v1.s[1]; str s0,[x0,#4]
    let text = body(0x3dc003e1);
    assert_eq!(
        text.matches("Native.StackRead_ldr16(-16)").count(),
        1,
        "{text}"
    );
    assert!(
        text.contains("Native.str16(")
            && text.contains(" >> 32")
            && !text.contains("Native.Lane_s"),
        "{text}"
    );
    assert_eq!(text.matches("Int32BitsToSingle").count(), 2, "{text}");
    let heap = body(0x3dc00001);
    assert!(
        heap.contains("Native.Lane_s(") && !heap.contains("Int32BitsToSingle"),
        "{heap}"
    );
}

#[test]
fn d_stack_word_projects_both_inputs_of_indexed_scalar_product() {
    // ldr d1,[sp]; fmul s0,s1,v1.s[1]; str s0,[x0,#4]
    let data = example(&[
        0xd10043ff, 0xfd4003e1, 0x5fa19020, 0xbd000400, 0x910043ff, 0xd65f03c0,
    ]);
    let text = recover(&Model::load(&data).unwrap(), 0, 128, true)
        .unwrap()
        .source;
    assert_eq!(
        text.matches("Native.StackRead_ldr8(-16)").count(),
        1,
        "{text}"
    );
    assert_eq!(text.matches("Int32BitsToSingle").count(), 2, "{text}");
    assert!(
        text.contains(" >> 32") && !text.contains("Native.Lane_s"),
        "{text}"
    );
}

#[test]
fn variable_bit_mask_keeps_the_shift_register_width() {
    // mov w8,#1; lsl x0,x8,x1. Count 52 must not wrap to 20.
    for (word, wide) in [(0x9ac12100, true), (0x1ac12100, false)] {
        let mut input = example(&[0x52800028, word, 0xd65f03c0]);
        input.elf[0x7c8..0x7d0].copy_from_slice(&0x830u64.to_le_bytes());
        let result = if wide { 0x0a0000u64 } else { 0x080000u64 };
        input.elf[0x838..0x840].copy_from_slice(&result.to_le_bytes());
        let mut m = Model::load(&input).unwrap();
        m.md.methods[0].return_type = 17;
        let src = recover(&m, 0, 128, false).unwrap().source;
        assert_eq!(src.contains("1L <<"), wide, "{src}");
        assert!(
            src.contains(if wide {
                "unchecked(1L << (int)(long)(arg))"
            } else {
                "1 << arg"
            }),
            "{src}"
        );
    }
}

#[test]
fn runtime_type_token_requires_the_exact_core_signature_and_a_loaded_handle() {
    let mut input = example(&[0xf9400008, 0xaa0803e0, 0x9400007e, 0xd65f03c0]);
    input.elf[0x7c8..0x7d0].copy_from_slice(&0x830u64.to_le_bytes());
    input.elf[0x830..0x838].copy_from_slice(&1u64.to_le_bytes());
    input.elf[0x838..0x840].copy_from_slice(&0x110000u64.to_le_bytes());
    // Add a second v31 definition and register its two native tables.
    input.metadata = crate::metadata::tests::fixture_with_value_type();
    for offset in [0x550, 0x560] {
        input.elf[offset..offset + 8].copy_from_slice(&2u64.to_le_bytes());
    }
    let mut m = Model::load(&input).unwrap();
    for (t, name) in m.md.types.iter_mut().zip(["Type", "RuntimeTypeHandle"]) {
        t.namespace = "System".into();
        t.name = name.into();
    }
    let mut called = m.md.methods[0].clone();
    called.name = "GetTypeFromHandle".into();
    called.flags |= 16;
    called.return_type = 16;
    called.parameters[0].type_index = 17;
    called.generic_container = -1;
    m.md.methods.push(called);
    m.addresses.push(Some(0x4300));
    m.address_map
        .insert(0x4300, crate::model::AddressMethods::Single(1));
    for (image, param, load, ok) in [
        ("mscorlib.dll", 17, true, true),
        ("Game.dll", 17, true, false),
        ("mscorlib.dll", 16, true, false),
        ("mscorlib.dll", 17, false, false),
    ] {
        m.md.images[0].name = image.into();
        m.md.methods[1].parameters[0].type_index = param;
        let g = crate::graph::Graph::build(0x4100, &input.elf[0x100..0x110], |_| 1, 1).unwrap();
        let mut facts = crate::usage::Facts::default();
        let id = g.steps[0].written(8).unwrap();
        if load {
            facts.derefs.insert(id, "typeof(int)".into());
            facts.type_handles.insert(id);
        } else {
            facts.slots.insert(id, "typeof(int)".into());
        }
        let analysis = crate::infer::Analysis::new(&g, &m, 0, &facts);
        let src = crate::emit::render(&m, &g, 0, facts, analysis).unwrap().0;
        assert_eq!(!src.contains("GetTypeFromHandle("), ok, "{src}");
        if ok {
            assert!(src.contains("typeof(int)"), "{src}");
        }
    }
}

#[test]
fn variable_right_shift_counts_pass_through_a_full_word() {
    for op in [0x9ac12500u32, 0x9ac12900, 0x1ac12500, 0x1ac12900] {
        let text = run(&[0x52800028, op, 0xd65f03c0]).source;
        assert!(text.contains(">> (int)(long)(arg)"), "{text}");
    }
    let immediate = run(&[0x53017c20, 0xd65f03c0]).source;
    assert!(immediate.contains(">> 1"), "{immediate}");
}

#[test]
fn typed_bit_masks_require_unsigned_width_and_exclusive_use() {
    let render = |kind: u64, shift: u32, op: u32, extra: u32| {
        let wide = kind >= 10;
        let words = [
            0x52800029, // mov w9,#1
            shift,      // lsl w9,w9,w1 or lsl x9,x9,x1
            extra,
            if wide { 0xf940100a } else { 0xb940200a }, // element zero
            op,
            if wide { 0xf9001009 } else { 0xb9002009 },
            0xd65f03c0,
        ];
        let mut data = example(&words);
        for (at, word) in [
            (0x7c8, 0x830u64),
            (0x830, 0x840),
            (0x838, 0x1d0000),
            (0x848, kind << 16),
            (0x7d0, 0x860),
            (0x868, 0x10000),
        ] {
            data.elf[at..at + 8].copy_from_slice(&word.to_le_bytes());
        }
        let mut m = Model::load(&data).unwrap();
        let f = &mut m.md.methods[0];
        f.flags |= 16;
        let mut count = f.parameters[0].clone();
        count.name = "count".into();
        f.parameters[0].type_index = 17;
        f.parameters.push(count);
        f.return_type = 18;
        recover(&m, 0, 128, true).unwrap().source
    };
    const NOP: u32 = 0xd503201f;
    for (kind, shift, op, suffix) in [
        (11, 0x9ac12129, 0xca090149, "1UL"), // eor x9,x10,x9
        (11, 0x9ac12129, 0xaa0a0129, "1UL"), // orr x9,x9,x10
        (9, 0x1ac12129, 0x0a090149, "1U"),   // and w9,w10,w9
    ] {
        let typed = render(kind, shift, op, NOP);
        assert!(
            typed.contains(&format!("{suffix} << (int)(long)(count)"))
                && !typed.contains("Native."),
            "{typed}"
        );
        for rejected in [
            render(kind - 1, shift, op, NOP),           // signed element
            render(kind, shift ^ 0x8000_0000, op, NOP), // differing width
            render(kind, shift, op, 0xf9001c09),        // additional observer of mask
            render(kind, shift, op | 0x400, NOP),       // shifted second operand
        ] {
            assert!(
                !rejected.contains("1UL <<") && !rejected.contains("1U <<"),
                "{rejected}"
            );
        }
    }
}

#[test]
fn register_mask_needs_matching_result_and_operand_signedness() {
    let render = |kind: u64, result: u64, extra: u32| {
        let mut data = example(&[
            0x528000a9, // mov w9,#5
            0x9ac12129, // lsl x9,x9,x1
            0xca090000, // eor x0,x0,x9
            extra, 0xd65f03c0,
        ]);
        for (at, word) in [
            (0x7c8, 0x830u64),
            (0x838, kind << 16),
            (0x7d0, 0x840),
            (0x848, result << 16),
        ] {
            data.elf[at..at + 8].copy_from_slice(&word.to_le_bytes());
        }
        let mut m = Model::load(&data).unwrap();
        let f = &mut m.md.methods[0];
        f.flags |= 16;
        let mut count = f.parameters[0].clone();
        count.name = "count".into();
        f.parameters[0].type_index = 17;
        f.parameters.push(count);
        f.return_type = 18;
        recover(&m, 0, 128, true).unwrap().source
    };
    const NOP: u32 = 0xd503201f;
    let good = render(11, 11, NOP);
    assert!(
        good.contains("5UL <<") && !good.contains("Native."),
        "{good}"
    );
    for rejected in [
        render(10, 11, NOP),        // signed input
        render(11, 10, NOP),        // signed destination
        render(11, 11, 0xf9000180), // result shared with another use
    ] {
        assert!(!rejected.contains("5UL <<"), "{rejected}");
    }
}

#[test]
fn overflow_formal_requires_the_exact_incoming_stack_word_and_class() {
    let source = |ops: &[u32], fp: bool, count: usize| {
        let mut input = example(ops);
        if fp {
            input.elf[0x818..0x820].copy_from_slice(&0x0c0000u64.to_le_bytes());
        }
        let mut model = Model::load(&input).unwrap();
        let method = &mut model.md.methods[0];
        method.flags |= 16;
        method.generic_container = -1;
        let p = method.parameters[0].clone();
        method.parameters = (0..count)
            .map(|n| {
                let mut v = p.clone();
                v.name = format!("value{n}").into();
                v
            })
            .collect();
        recover(&model, 0, 128, false).unwrap().source
    };
    for (load, fp) in [(0xb94003e0, false), (0xbd4003e0, true)] {
        let text = source(&[load, 0xd65f03c0], fp, 9);
        assert!(
            text.contains("return value8;") && !text.contains("Native."),
            "{text}"
        );
        assert!(source(&[load, 0xd65f03c0], fp, 8).contains("Native."));
        assert!(source(&[0xb90003e2, load, 0xd65f03c0], fp, 9).contains("Native."));
        assert!(source(&[load, 0xd65f03c0], !fp, 9).contains("Native."));
    }
    let framed = [0xd10043ff, 0xb9401be0, 0x910043ff, 0xd65f03c0];
    let text = source(&framed, false, 10);
    assert!(
        text.contains("return value9;") && !text.contains("Native."),
        "{text}"
    );
    assert!(source(&framed, false, 9).contains("Native."));
    // A store through an independent copy of entry SP invalidates the read,
    // even if the write changes only a single byte of the nominal slot.
    let alias = [0x910003ea, 0x39000141, 0xb94003e0, 0xd65f03c0];
    assert!(source(&alias, false, 9).contains("Native."));
    for load in [
        0xf94003e0, // wrong width
        0xb94007e0, // middle of a slot
        0x294007e0, // pair of words, one eight-byte slot
    ] {
        assert!(source(&[load, 0xd65f03c0], false, 10).contains("Native."));
    }
    // An unresolved call may write its stack arguments. Only a load in
    // the unique entry prefix can be proved to precede it without a CFG walk.
    let mut call = [
        0xb94003f3, // ldr w19,[sp]
        0xd63f0180, // blr x12
        0x2a1303e0, // mov w0,w19
        0xd65f03c0,
    ];
    let before = source(&call, false, 9);
    assert!(
        before.contains("value8") && !before.contains("Native.Input(\"sp\")"),
        "{before}"
    );
    call.swap(0, 1);
    let after = source(&call, false, 9);
    assert!(after.contains("Native.Input(\"sp\")"), "{after}");
}

#[test]
fn low_bit_tests_of_boolean_formals_are_not_integer_conversions() {
    let branch = |kind: u8, op: u32| {
        let mut input = example(&[op, 0x52800020, 0xd65f03c0]);
        input.elf[0x81a] = kind;
        let model = Model::load(&input).unwrap();
        recover(&model, 0, 128, false).unwrap().source
    };
    let z = branch(2, 0x36000041); // tbz w1,#0
    let nz = branch(2, 0x37000041);
    for s in [&z, &nz] {
        assert!(s.contains("arg") && !s.contains("1UL <<"), "{s}");
    }
    assert_ne!(z, nz);
    assert!(branch(8, 0x36000041).contains("1UL <<"));
    assert!(branch(2, 0x36080041).contains("1UL <<"));
}

#[test]
fn literal_constructor_requires_fixed_slot_private_argument_and_same_memory() {
    use crate::helpers::Helper;
    use crate::model::AddressMethods;
    let run = |fixed: bool, mov: u32, extra: u32, kind: u64, slot: u64| {
        let mut data = example(&[
            0x90ffffe0, 0x91220000, 0x9400003e, // resolve type at 0x880
            0x94000041, 0xaa0003f3, // allocate and save in x19
            0x90ffffe0, 0xf9425400, 0x94000039, // resolve string via RELRO
            mov, extra, 0xaa1303e0, 0xaa1f03e2, 0x9400003c, // .ctor(string)
            0xaa1303e0, 0xd65f03c0,
        ]);
        crate::native::tests::metadata_pointer(&mut data.elf);
        data.elf[0x870..0x878].copy_from_slice(&slot.to_le_bytes());
        data.elf[0x880..0x888].copy_from_slice(&0x20000021u64.to_le_bytes());
        if !fixed {
            data.elf[56] = 3;
        }
        data.elf[0x7c8..0x7d0].copy_from_slice(&0x830u64.to_le_bytes());
        data.elf[0x838..0x840].copy_from_slice(&(kind << 16).to_le_bytes());
        data.elf[0x7d0..0x7d8].copy_from_slice(&0x840u64.to_le_bytes());
        data.elf[0x848..0x850].copy_from_slice(&0x10000u64.to_le_bytes());
        let mut m = Model::load(&data).unwrap();
        m.md.types[0].generic_container = -1;
        m.md.methods[0].return_type = 16;
        let mut ctor = m.md.methods[0].clone();
        ctor.name = ".ctor".into();
        ctor.parameters[0].type_index = 17;
        ctor.return_type = 18;
        ctor.flags = 6;
        ctor.generic_container = -1;
        let next = m.md.methods.len();
        m.md.methods.push(ctor);
        m.address_map.insert(0x4220, AddressMethods::Single(next));
        m.helpers.insert(
            0x4200,
            Helper::new("il2cpp_codegen_initialize_runtime_metadata_inline", 1, true),
        );
        m.helpers
            .insert(0x4210, Helper::new("il2cpp_object_new", 1, true));
        recover(&m, 0, 128, true).unwrap().source
    };
    let literal = 0xa0000001;
    let mov = 0xaa0003e1;
    let nop = 0xd503201f;
    let src = run(true, mov, nop, 14, literal);
    assert!(
        src.contains("(\"ok!\");") && src.contains(" = new ") && !src.contains("Native."),
        "{src}"
    );
    for s in [
        run(false, mov, nop, 14, literal),       // mutable slot pointer
        run(true, 0x2a0003e1, nop, 14, literal), // truncate the pointer
        run(true, mov, 0xf9000261, 14, literal), // another store
        run(true, mov, 0xaa0103f4, 14, literal), // shared argument
        run(true, mov, 0xf9400264, 14, literal), // unrelated memory read
        run(true, mov, 0xaa0203f4, 14, literal), // other clobber still live
        run(true, mov, nop, 8, literal),         // incompatible formal
        run(true, mov, nop, 14, 0x60000001),     // MethodInfo
    ] {
        assert!(
            s.contains("Native.il2cpp_codegen_initialize_runtime_metadata_inline"),
            "{s}"
        );
    }
}

fn scalar_reference(code: &[u32], kind: u64) -> String {
    let mut input = example(code);
    input.elf[0x7c8..0x7d0].copy_from_slice(&0x830u64.to_le_bytes());
    input.elf[0x838..0x840].copy_from_slice(&kind.to_le_bytes());
    let mut model = Model::load(&input).unwrap();
    let f = &mut model.md.methods[0];
    f.parameters[0].type_index = 17;
    f.return_type = 18;
    recover(&model, 0, 128, true).unwrap().source
}

#[test]
fn ref_scalar_read_precedes_aliased_store_and_reused_register() {
    // mov x9,x1 ; ldr s0,[x9] ; str wzr,[x1] ; str s0,[x9]
    let src = scalar_reference(
        &[
            0xaa0103e9, 0xbd400120, 0xb900003f, 0xbd000120, 0x52800000, 0xd65f03c0,
        ],
        0x200c0000,
    );
    assert!(src.contains("ref float arg"), "{src}");
    let read = src.find(" = arg;").unwrap_or(usize::MAX);
    let clear = src.find("arg = 0").unwrap_or(usize::MAX);
    assert!(
        read < clear && src[clear..].contains("arg = __v0_") && !src.contains("Native."),
        "{src}"
    );
    let src = scalar_reference(
        &[0xf900003f, 0xfd400021, 0xfd000021, 0x52800000, 0xd65f03c0],
        0x200d0002,
    );
    assert!(
        src.contains("out double arg") && src.contains(" = arg;") && !src.contains("Native."),
        "{src}"
    );
}

#[test]
fn out_scalar_requires_definite_assignment_and_exact_pointer_uses() {
    // cbz x0,join ; str wzr,[x1] ; join: ldr w0,[x1] ; ret
    let src = scalar_reference(
        &[0xb4000040, 0xb900003f, 0xb9400020, 0xd65f03c0],
        0x20080002,
    );
    assert!(
        src.contains("Native.ldr4") && src.contains("Native.str4"),
        "{src}"
    );
    // Both arms assign first.
    let src = scalar_reference(
        &[
            0xb4000060, 0xb900003f, 0x14000002, 0xb900003f, 0xb9400020, 0xd65f03c0,
        ],
        0x20080002,
    );
    assert!(
        src.contains("out int arg") && src.contains(" = arg;") && !src.contains("Native."),
        "{src}"
    );
    for bad in [
        0xb940003f, // no target SSA register for the read
        0xb9400420, // nonzero offset
        0xf9400020, // width mismatch
        0xbd400020, // integer loaded as floating bits
        0xb8404420, // post-index
        0xb9000021, // pointer stored as data
        0x2a0103e9, // copy truncates pointer
    ] {
        let src = scalar_reference(&[0xb900003f, bad, 0x52800000, 0xd65f03c0], 0x20080000);
        assert!(src.contains("Native.str4"), "{src}");
    }
}

#[test]
fn narrow_return_join_converts_the_selected_machine_word() {
    for (kind, ty) in [(4, "sbyte"), (5, "byte"), (6, "short"), (7, "ushort")] {
        let mut input = example(&[0x34000061, 0x52800020, 0x14000002, 0x52800040, 0xd65f03c0]);
        input.elf[0x7c8..0x7d0].copy_from_slice(&0x830u64.to_le_bytes());
        input.elf[0x83a] = kind;
        let mut model = Model::load(&input).unwrap();
        model.md.methods[0].return_type = 17;
        let src = recover(&model, 0, 128, true).unwrap().source;
        assert!(
            src.contains(&format!("return unchecked(({ty})(__x0_")),
            "{src}"
        );
    }
}
#[test]
fn copying_an_unassigned_out_address_must_not_read_the_argument() {
    let mut input = example(&[0xaa0103e9, 0xb900013f, 0xb9400120, 0xd65f03c0]);
    input.elf[0x7c8..0x7d0].copy_from_slice(&0x830u64.to_le_bytes());
    input.elf[0x838..0x840].copy_from_slice(&0x2008_0002u64.to_le_bytes());
    let mut model = Model::load(&input).unwrap();
    model.md.methods[0].parameters[0].type_index = 17;
    model.md.methods[0].parameters[0].name = "aLongParameterNameThatWouldOtherwiseBeCopied".into();
    let src = recover(&model, 0, 128, true).unwrap().source;
    assert_eq!(src.matches("aLongParameterName").count(), 3, "{src}");
}

#[test]
fn floating_stack_argument_uses_the_typed_snapshot_once() {
    const S: u32 = 0xbd400009; // ldr s9,[x0]
    const D: u32 = 0xfd400009; // ldr d9,[x0]
    const Q: u32 = 0x3dc00009; // ldr q9,[x0]
    const SAVE: u32 = 0xbd0003e9; // str s9,[sp]
    for (kind, load, store) in [(12, S, SAVE), (13, D, 0xfd0003e9)] {
        let text = spilled_scalar_call(&[load, store], &[], kind, 9).source;
        assert!(
            text.contains(", __v9_") && !text.contains("StackArg") && !text.contains("StackWrite"),
            "{text}"
        );
        let retained = spilled_scalar_call(&[load, store], &[0xbd4003e1], kind, 9).source;
        assert!(
            retained.contains(", __v9_")
                && !retained.contains("StackArg")
                && retained.contains("StackWrite"),
            "{retained}"
        );
    }
    for words in [
        vec![D, SAVE],
        vec![Q, SAVE],
        vec![S, SAVE, 0x790007ff],
        vec![S, SAVE, 0x94000100],
    ] {
        let text = spilled_scalar_call(&words, &[], 12, 9).source;
        assert!(text.contains("Native.StackArg()"), "{text}");
    }
}

#[test]
fn atomic_static_field_consumes_only_the_bound_address() {
    let render = |offset: u32, attrs: u64, helper, extra| {
        // ldr class; ldr statics; add x0, area, #offset; optional escape;
        // mov x2,xzr; bl helper; ret
        let code = [
            0xf9400009,
            0xf9405d28,
            0x91000100 | (offset << 10),
            extra,
            0xaa1f03e2,
            0x9400003b,
            0xd65f03c0,
        ];
        let mut data = example(&code);
        for (at, word) in [(0x7c8, 0x830u64), (0x838, 0x120010 | attrs)] {
            data.elf[at..at + 8].copy_from_slice(&word.to_le_bytes());
        }
        let mut m = Model::load(&data).unwrap();
        m.md.fields[0].type_index = 17;
        m.md.methods[0].parameters[0].type_index = 16;
        m.md.methods[0].return_type = 16;
        m.helpers.insert(0x4200, helper);
        let g = crate::graph::Graph::build(0x4100, &data.elf[0x100..0x11c], |_| 7, 1).unwrap();
        let mut facts = crate::usage::Facts::default();
        facts.classes.insert(g.steps[0].written(9).unwrap(), 16);
        let a = crate::infer::Analysis::new(&g, &m, 0, &facts);
        crate::emit::render(&m, &g, 0, facts, a).unwrap().0
    };
    use crate::helpers::memory::{CAS, STORE};
    let nop = 0xd503201f;
    let good = render(16, 0, CAS, nop);
    assert!(
        good.contains("CompareExchange<") && good.contains(".Field,"),
        "{good}"
    );
    assert!(!good.contains("Native.ldr8"), "{good}");
    for bad in [
        render(8, 0, CAS, nop),
        render(16, 0x20, CAS, nop),
        render(16, 0, STORE, nop),
        render(16, 0, CAS, 0xaa0003e1),
        render(16, 0, CAS, 0xaa0803e1),
    ] {
        assert!(bad.contains("Native.ldr8"), "{bad}");
    }
}

#[test]
fn static_reference_arguments_require_a_matching_byref_and_bound_target() {
    let render = |formal: u64, target, attrs: u64| {
        // Pass a static Int32 field to a managed ref parameter in x0.
        let mut data = example(&[0xf9400009, 0xf9405d28, 0x91004100, target, 0xd65f03c0]);
        for (at, word) in [
            (0x7c8, 0x830u64),
            (0x838, formal),
            (0x7d0, 0x840),
            (0x848, 0x80010 | attrs),
        ] {
            data.elf[at..at + 8].copy_from_slice(&word.to_le_bytes());
        }
        let mut m = Model::load(&data).unwrap();
        m.md.methods[0].flags |= 16;
        m.md.fields[0].type_index = 18;
        m.md.methods[0].parameters[0].type_index = 17;
        m.md.methods[0].return_type = 19;
        let g = crate::graph::Graph::build(0x4100, &data.elf[0x100..0x114], |_| 3, 1).unwrap();
        let mut facts = crate::usage::Facts::default();
        facts.classes.insert(g.steps[0].written(9).unwrap(), 16);
        let a = crate::infer::Analysis::new(&g, &m, 0, &facts);
        crate::emit::render(&m, &g, 0, facts, a).unwrap().0
    };
    let call = 0x9400002d;
    for good in [
        render(0x20080000, call, 0),
        render(0x20080002, call, 0),
        render(0x20080000, 0x1400002d, 0),
    ] {
        assert!(good.contains("Example.Field"), "{good}");
        assert!(!good.contains("Native.ldr8"), "{good}");
    }
    for bad in [
        render(0x00080000, call, 0),
        render(0x200c0000, call, 0),
        render(0x20080000, call + 4, 0),
        render(0x20080000, call, 0x20),
    ] {
        assert!(bad.contains("Native.ldr8"), "{bad}");
    }
}

#[test]
fn private_virtual_header_preserves_the_position_of_its_null_fault() {
    const CLASS: u32 = 0xf9400008; // ldr x8,[x0]
    const FIELD: u32 = 0xb940100a; // ldr w10,[x0,#16]
    const PAIR: u32 = 0xa9538909; // ldp x9,x2,[x8,#312]
    const CALL: u32 = 0xd63f0120;
    const RET: u32 = 0xd65f03c0;
    let render = |code: &[u32]| {
        let input = example(code);
        let mut m = Model::load(&input).unwrap();
        let d = &mut m.md.types[0];
        d.flags = 0x81;
        d.vtable_start = 0;
        d.vtable_count = 1;
        m.md.vtable_methods = vec![1];
        m.md.methods[0].flags = 0x446;
        m.md.methods[0].slot = 0;
        recover(&m, 0, 128, true).unwrap().source
    };
    let guard = "if (this is null) throw new System.NullReferenceException();";
    let src = render(&[CLASS, FIELD, PAIR, CALL, RET]);
    assert!(
        src.contains(guard) && src.contains("this.Do(") && !src.contains("Native.ldr8"),
        "{src}"
    );
    assert!(src.find(guard).unwrap() < src.find("this.Field").unwrap());
    let adjacent = render(&[CLASS, PAIR, CALL, RET]);
    assert!(
        !adjacent.contains(guard) && !adjacent.contains("Native.ldr8"),
        "{adjacent}"
    );
    for seq in [
        &[CLASS, FIELD, 0xaa0803ec, PAIR, CALL, RET][..], // extra use of the header
        &[CLASS, FIELD, PAIR, 0xaa0903ec, CALL, RET],     // escaping target
        &[CLASS, FIELD, 0xa9538509, CALL, RET],           // missing MethodInfo companion
        &[CLASS, FIELD, PAIR, 0xd63f0140, RET],           // other call target
        &[CLASS, FIELD, PAIR, 0xaa0103e0, CALL, RET],     // different receiver
        &[CLASS + 0x400, FIELD, PAIR, CALL, RET],         // not the header
    ] {
        let src = render(seq);
        assert!(
            !src.contains(guard) && src.contains("Native.ldr8"),
            "{seq:x?} {src}"
        );
    }
}

#[test]
fn repeated_virtual_dispatch_accounts_for_the_entire_class_pointer() {
    let render = |extra| {
        let input = example(&[
            0xaa0003f4, // mov x20,x0
            0xf9400293, // ldr x19,[x20]
            0xa9538a69, 0xd63f0120, // ldp x9,x2,[x19,#312]; blr x9
            extra, 0xaa1403e0, 0x528000e1, // restore receiver and set second argument
            0xa9538a69, 0xd63f0120, 0xd65f03c0,
        ]);
        let mut m = Model::load(&input).unwrap();
        m.md.types[0].vtable_start = 0;
        m.md.types[0].vtable_count = 1;
        m.md.vtable_methods = vec![0x60000001];
        m.md.methods[0].flags = 0x46;
        m.md.methods[0].slot = 0;
        recover(&m, 0, 128, true).unwrap().source
    };
    let src = render(0xd503201f);
    assert_eq!(src.matches("this.Do(").count(), 2, "{src}");
    assert_eq!(src.matches("is null").count(), 1, "{src}");
    assert!(!src.contains("Native.ldr8"), "{src}");
    let escaped = render(0xaa1303ec); // mov x12,x19
    assert!(
        escaped.contains("Native.ldr8(this)") && !escaped.contains("is null"),
        "{escaped}"
    );
}

#[test]
fn direct_calls_type_zero_only_at_proven_reference_parameters() {
    for (formal, public, value, expected) in [
        (16, true, 0, "Do((global::Sample.Handler)null)"),
        (16, true, 1, "Do(1)"),
        (16, false, 0, "Do(0)"),
        (17, true, 0, "Do(0)"),
    ] {
        // mov w1, #value ; bl Do ; ret. The return is still an integer.
        let input = example(&[0x52800001 | (value << 5), 0x9400002f, 0xd65f03c0]);
        let mut m = Model::load(&input).unwrap();
        let d = &mut m.md.types[0];
        d.flags = u32::from(public);
        d.declaring_type = -1;
        d.generic_container = -1;
        d.namespace = "Sample".into();
        d.name = "Handler".into();
        m.md.methods[0].parameters[0].type_index = formal;
        let b = recover(&m, 0, 128, true).unwrap();
        assert!(b.source.contains(expected), "{}", b.source);
        assert_eq!(b.unresolved_calls, 0);
    }
}

#[test]
fn managed_division_preserves_faults_and_observable_order() {
    // The quotient is overwritten. Its division may still throw, and must
    // precede later writes even if there is no SSA reader.
    let text = run(&[0x1ac10c08, 0x52800020, 0xd65f03c0]).source;
    assert!(
        text.contains("_ = unchecked(") && text.contains(" / "),
        "{text}"
    );
    for (div, ty) in [
        (0x1ac10c08, "int"),
        (0x1ac10808, "uint"),
        (0x9ac10c08, "long"),
        (0x9ac10808, "ulong"),
    ] {
        let text = run(&[div, 0xaa0803e0, 0xd65f03c0]).source;
        assert!(
            text.contains(&format!("{ty} __x8_")) && text.matches(" / ").count() == 1,
            "{text}"
        );
        assert!(
            !text.contains("== 0 ?") && !text.contains("(_, 0) =>"),
            "{text}"
        );
    }
}

#[test]
fn primitive_join_declarations_respect_loops_and_conflicting_readers() {
    // Both definitions are integer literals and the method returns Int32.
    let diamond = run(&[0x34000061, 0x52800060, 0x14000002, 0x528000e0, 0xd65f03c0]);
    assert!(
        diamond.source.contains("int __x0_") && !diamond.source.contains("dynamic"),
        "{}",
        diamond.source
    );
    // A loop-carried increment, including the initial zero edge.
    let looped = run(&[0x52800000, 0x11000400, 0x6b01001f, 0x54ffffcb, 0xd65f03c0]);
    assert!(
        looped.source.contains("int __x0_") && !looped.source.contains("dynamic"),
        "{}",
        looped.source
    );
    // Same result used as an address. The extra reader must block retyping
    // even though the other use still demands a signed integer.
    let alias = run(&[
        0x34000061, 0x52800060, 0x14000002, 0x528000e0, 0xb9000001, 0xd65f03c0,
    ]);
    assert!(alias.source.contains("dynamic __x0_"), "{}", alias.source);
}

#[test]
fn faulting_division_does_not_move_to_a_later_join_or_out_of_its_guard() {
    // cbz w1,zero ; sdiv w0,w1,w1 ; b join ; zero: mov w0,#0 ; join: ret
    let guarded = run(&[0x34000061, 0x1ac10c20, 0x14000002, 0x52800000, 0xd65f03c0]).source;
    assert!(
        guarded
            .find("if (")
            .zip(guarded.find(" / "))
            .is_some_and(|(guard, divide)| guard < divide)
            && guarded.matches(" / ").count() == 1,
        "{guarded}"
    );
    // The inverse ordering: division runs even when the later branch
    // overwrites the result. A lazy select would mask a zero denominator.
    let eager = run(&[0x1ac10c20, 0x35000041, 0x52800000, 0xd65f03c0]).source;
    assert!(
        eager
            .find(" / ")
            .zip(eager.find("if ("))
            .is_some_and(|(divide, guard)| divide < guard)
            && eager.matches(" / ").count() == 1,
        "{eager}"
    );
}

#[test]
fn discarded_bics_produces_bit_clear_flags_without_a_fictitious_destination() {
    // mov w2,#1 ; bics wzr,w1,w2 ; cset w0,ne ; ret
    let code = [0x52800022, 0x6a22003f, 0x1a9f07e0, 0xd65f03c0];
    let t = run(&code);
    assert!(
        t.source.contains("~(int)(1)")
            && t.source.contains("!= 0")
            && !t.source.contains("Native."),
        "{}",
        t.source
    );
    let mut shifted = code;
    shifted[1] |= 1 << 10;
    assert!(run(&shifted).source.contains("Native."));
    let mut wide = code;
    wide[1] |= 1 << 31;
    let t = run(&wide);
    assert!(
        t.source.contains("~(long)(1)") && !t.source.contains("Native."),
        "{}",
        t.source
    );
    let mut carry = code;
    carry[2] = 0x1a9f37e0; // cset w0,hs. BICS clears C and V
    let t = run(&carry);
    assert!(
        t.source.contains("false") && !t.source.contains("Native."),
        "{}",
        t.source
    );
}

#[test]
fn reference_guard_returns_false_only_on_its_exact_zero_edge() {
    let check = |branch: u32, after: u32| {
        let mut data = example(&[
            0xaa0103e0, // mov x0, x1 (string argument)
            branch,     // cbz x0, epilogue
            0x52800020, 0xd65f03c0, after, 0xd65f03c0,
        ]);
        data.elf[0x81a] = 14;
        data.elf[0x7d0..0x7d8].copy_from_slice(&0x840u64.to_le_bytes());
        data.elf[0x848..0x850].copy_from_slice(&0x20000u64.to_le_bytes());
        let mut m = Model::load(&data).unwrap();
        m.md.methods[0].return_type = 18;
        recover(&m, 0, 128, true).unwrap().source
    };
    let nop = 0xd503201f;
    let text = check(0xb4000060, nop);
    assert!(
        text.contains("return false;")
            && text.contains("return true;")
            && text.contains("arg is null"),
        "{text}"
    );
    for (guard, after) in [
        (0x34000060, nop),        // W test does not prove reference null
        (0xb5000060, nop),        // nonzero edge
        (0xb4000060, 0x52800020), // clobbered x0
    ] {
        let text = check(guard, after);
        assert!(!text.contains("return false;"), "{text}");
    }
}

#[test]
fn boolean_snapshot_follows_only_compatible_flag_readers() {
    let render = |cmp: u32, set: u32| {
        let mut data = example(&[0x39404008, cmp, set, 0xd65f03c0]);
        data.elf[0x81a] = 2;
        let m = Model::load(&data).unwrap();
        recover(&m, 0, 128, true).unwrap().source
    };
    for (cmp, set, exact) in [
        (0x7100011f, 0x1a9f07e0, true),  // cmp w8,#0; cset ne
        (0x7200011f, 0x1a9f17e0, true),  // tst w8,#1; cset eq
        (0x7100051f, 0x1a9f07e0, false), // cmp w8,#1
        (0x7100011f, 0x1a9f27e0, false), // carry test
    ] {
        let src = render(cmp, set);
        assert_eq!(src.contains("bool __x8_"), exact, "{src}");
    }
}

#[test]
fn boolean_snapshot_through_a_guarded_join_preserves_the_call() {
    let render = |op: u32, mask: u32| {
        let mut data = example(&[
            0x39404008, // ldrb w8,[x0,#16]
            0x34000068, // cbz w8,join
            0x9400002e, // bl Do
            op,         // eor w8,w0,#1
            mask,       // and w0,w8,#1
            0xd65f03c0,
        ]);
        data.elf[0x81a] = 2;
        let m = Model::load(&data).unwrap();
        recover(&m, 0, 128, true).unwrap().source
    };
    let mask = 0x12000100;
    let xor = 0x52000008;
    let src = render(xor, mask);
    assert!(
        !src.contains("dynamic __x8_")
            && !src.contains("dynamic __x0_")
            && !src.contains("Convert.ToBoolean")
            && src.matches("this.Do(").count() == 1,
        "{src}"
    );
    let wide = render(xor, 0x12000500); // mask 3
    assert!(wide.contains("dynamic __x8_"), "{wide}");
    let mixed = render(0x52800048, mask); // one arm produces 2
    assert!(mixed.contains("dynamic __x8_"), "{mixed}");
}

mod unity_math;

#[test]
fn multiply_before_wide_shift_preserves_both_halves() {
    // LDRSW X8,[X0,#24]; MOVZ/MOVK W9; MUL X8,X8,X9; LSR X0,X8,#32.
    let run_shift =
        |mul, shift| run(&[0xb9801808, 0x528aaac9, 0x72aaaaa9, mul, shift, 0xd65f03c0]).source;
    let wide = run_shift(0x9b097d08, 0xd360fd00);
    assert!(
        wide.contains("(long)(") && wide.contains("* (long)(uint)") && wide.contains(">> 32"),
        "{wide}"
    );
    assert!(!run_shift(0x1b097d08, 0xd360fd00).contains("* (long)(uint)"));
    assert!(!run_shift(0x9b097d08, 0x53017d00).contains("* (long)(uint)"));
}

#[test]
fn wide_product_tracks_word_writes_across_copies_and_distance() {
    let render = |prefix: &[u32], r: u32| {
        let mut code = prefix.to_vec();
        // mov w1,#3; mul x0,xN,x1; lsr x0,x0,#32; ret
        code.extend([0x52800061, 0x9b017c00 | r << 5, 0xd360fc00, 0xd65f03c0]);
        let mut data = example(&code);
        data.elf[0x7c8..0x7d0].copy_from_slice(&0x830u64.to_le_bytes());
        data.elf[0x838..0x840].copy_from_slice(&(8u64 << 16).to_le_bytes());
        data.elf[0x81a] = 11;
        let mut m = Model::load(&data).unwrap();
        let f = &mut m.md.methods[0];
        f.flags |= 16;
        f.return_type = 0;
        f.parameters[0].type_index = 17;
        f.parameters[0].name = "x".into();
        recover(&m, 0, 128, true).unwrap().source
    };
    // At x == -1, the upper word of 3 * UINT32_MAX is 2. Incorrectly
    // sign-extending that operand produces UINT32_MAX instead.
    let word = 0x2a0003e2; // mov w2,w0
    let copy = 0xaa0203e3; // mov x3,x2
    let mut distant = vec![word];
    distant.extend([0xd503201f; 27]);
    for body in [
        render(&[word], 2),
        render(&[word, copy], 3),
        render(&[word, copy, 0xaa0303e4], 4),
        render(&distant, 2),
    ] {
        assert!(body.contains("(long)(uint)(x) *"), "{body}");
    }
    let signed = render(&[word, 0x93407c42, copy], 3); // sxtw x2,w2
    assert!(signed.contains("(long)((int)(x)) *"), "{signed}");
    let unknown = render(&[0xaa0003e2, copy], 3); // no W definition
    assert!(!unknown.contains("(long)(uint)(x) *"), "{unknown}");
}
