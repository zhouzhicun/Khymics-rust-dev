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
fn unrelated_partial_access_is_not_a_field_assignment() {
    let b = run(&[0x39404000, 0xd65f03c0]); // ldrb w0,[x0,#16] for a 32-bit field
    assert!(!b.source.contains("this.Field"), "{}", b.source);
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
            crate::helpers::Helper {
                name: "il2cpp_codegen_get_interface_invoke_data",
                args: 3,
                returns: true,
            },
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
            crate::helpers::Helper {
                name: "il2cpp_object_new",
                args: 1,
                returns: true,
            },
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
