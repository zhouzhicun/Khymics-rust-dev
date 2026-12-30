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
