use super::*;
use crate::input::Inputs;

const RET: u32 = 0xd65f03c0;
const PAGE: u32 = 0xd0ffffe8; // adrp x8,0x2000
const LOAD: [u32; 8] = [
    0x7100_043f, // cmp w1,#1
    0x5400_00a8, // b.hi miss
    PAGE,
    0x9100_0108, // add x8,x8,#0
    0xb861_5900, // ldr w0,[x8,w1,uxtw #2]
    RET,
    0x1280_0000, // movn w0,#0
    RET,
];

fn sample(words: &[u32], result: u8, bytes: &[u8], writable: bool) -> String {
    let mut elf = crate::native::tests::readonly_example();
    elf[0x480..0x48b].copy_from_slice(b"Example.dll");
    if writable {
        elf[236] |= 2;
    }
    elf[0x900..0x900 + bytes.len()].copy_from_slice(bytes);
    elf[0x688..0x690].copy_from_slice(&0x80000_u64.to_le_bytes());
    elf[0x698..0x6a0].copy_from_slice(&0x120000_u64.to_le_bytes());
    elf[0x6a8..0x6b0].copy_from_slice(&(u64::from(result) << 16).to_le_bytes());
    let data = Inputs {
        elf,
        metadata: crate::metadata::tests::fixture(31, 4),
    };
    let mut m = Model::load(&data).unwrap();
    m.md.types[0].byval_type = 1;
    m.md.methods[0].parameters[0].type_index = 0;
    m.md.methods[0].return_type = 2;
    let code = words
        .iter()
        .flat_map(|w| w.to_le_bytes())
        .collect::<Vec<_>>();
    recover_body(&m, 0, 64, false, (0x4000, &code))
        .unwrap()
        .source
}

#[test]
fn unsigned_limit_and_immutable_rows_must_agree() {
    let bytes = [4, 0, 0, 0, 0, 0, 0, 128];
    let text = sample(&LOAD, 8, &bytes, false);
    assert!(
        text.contains("0U => 4,")
            && text.contains("1U => int.MinValue,")
            && text.contains("_ => -1")
            && !text.contains("Native."),
        "{text}"
    );
    assert!(!sample(&LOAD, 8, &bytes, true).contains(" switch"));
    for (i, w) in [
        (0, 0x7100_043f + 32 * 1024), // larger than the bounded table
        (0, 0x7100_041f),             // guard on the other argument
        (1, 0x5400_00ac),             // signed comparison
        (3, 0x9100_0508),             // unaligned
        (3, 0x9101_f108),             // last row in bss
        (4, 0xb861_4900),             // stride one
        (4, 0xb860_5900),             // different index
        (6, 0x5280_0041),             // fallback does not set w0
    ] {
        let mut bad = LOAD;
        bad[i] = w;
        let t = sample(&bad, 8, &bytes, false);
        assert!(!t.contains(" switch"), "{i} {w:x} {t}");
    }
}

#[test]
fn low_bit_select_uses_the_correct_row_and_preserves_negative_zero() {
    // cmp w1,#0; cset w9,eq; adrp x8; ldr s0,[x8,w9,uxtw #2]; ret
    let mut words = [0x7100_003f, 0x1a9f_17e9, PAGE, 0xbc69_5900, RET];
    let run = |words: &[u32], high: f32| {
        sample(
            words,
            12,
            &[(-0.0_f32).to_le_bytes(), high.to_le_bytes()].concat(),
            false,
        )
    };
    let text = run(&words, 1.5);
    assert!(
        text.contains("? 1.5F : -0.0F") && !text.contains("Native.ldr4"),
        "{text}"
    );
    for high in [f32::NAN, f32::INFINITY] {
        assert!(run(&words, high).contains("Native.ldr4"));
    }
    words[1] = 0x5a9f_13e9; // csetm w9,eq can produce all ones
    assert!(run(&words, 1.5).contains("Native.ldr4"));
}
