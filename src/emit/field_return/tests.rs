use crate::{emit::recover_body, input::Inputs, model::Model};
const RET: u32 = 0xd65f03c0;
const READ: u32 = 0xb9401000; // ldr w0,[x0,#16]

fn body(words: &[u32], field: u64, result: u64, second: Option<(u32, &str)>, arg: bool) -> String {
    let mut elf = crate::native::tests::example();
    elf[0x480..0x48b].copy_from_slice(b"Example.dll");
    let mut put = |p: usize, v: u64| elf[p..p + 8].copy_from_slice(&v.to_le_bytes());
    put(0x530, 20);
    put(0x538, 0x740);
    for i in 0..20 {
        put(
            0x740 + i * 8,
            if i < 16 {
                0x800
            } else {
                0x800 + 16 * (i - 16) as u64
            },
        );
    }
    put(0x808, 0x120000);
    put(0x818, result << 16);
    put(0x828, field << 16);
    put(0x838, 0x080000);
    if let Some((offset, _)) = second {
        elf[0x6f4..0x6f8].copy_from_slice(&offset.to_le_bytes());
    }
    let input = Inputs {
        elf,
        metadata: crate::metadata::tests::fixture(31, 4),
    };
    let mut m = Model::load(&input).unwrap();
    if arg {
        m.md.methods[0].parameters[0].type_index = 16;
    }
    if let Some((_, name)) = second {
        m.md.types[0].field_count = 2;
        let mut extra = m.md.fields[0].clone();
        extra.name = name.to_owned().into();
        m.md.fields.push(extra);
    }
    let bytes = words
        .iter()
        .flat_map(|w| w.to_le_bytes())
        .collect::<Vec<_>>();
    recover_body(&m, 0, 128, false, (0x4100, &bytes))
        .unwrap()
        .source
}

#[test]
fn direct_instance_returns_use_the_declared_type() {
    for (opcode, kind) in [
        (0x39404000, 2),
        (READ, 8),
        (READ, 9),
        (0xf9400800, 10),
        (0xbd401000, 12),
        (0xfd400800, 13),
        (0xf9400800, 14),
        (0xf9400800, 0x1c),
    ] {
        let s = body(&[opcode, RET], kind, kind, None, false);
        assert!(
            s.contains("return this.Field;") && !s.contains("dynamic"),
            "{s}"
        );
    }
    let s = body(&[0xb9401020, RET], 8, 8, None, true);
    assert!(
        s.contains("return arg.Field;") && !s.contains("dynamic"),
        "{s}"
    );
    // A managed reference can widen to object without a conversion or a box.
    let s = body(&[0xf9400800, RET], 14, 0x1c, None, false);
    assert!(s.contains("return this.Field;"), "{s}");
}
#[test]
fn retain_read_order_and_reject_unproven_shapes() {
    for (words, kind, result) in [
        (&[READ, RET][..], 8, 9),
        (&[READ, RET], 8, 0x2008),
        (&[0x39404000, RET], 8, 8),
        (&[0x79402000, RET], 6, 6),
        (&[0xbd401000, RET], 8, 12),
        (&[0xf9400800, RET], 0x1c, 14),
        (&[0xb9401008, 0xaa0803e0, RET], 8, 8),
        (&[0xbd401000, 0xb900101f, RET], 12, 12), // overwrite after the load
        (&[0xbd401000, 0xbd001400, RET], 12, 12), // two consumers of S0
    ] {
        let s = body(words, kind, result, None, false);
        assert!(!s.contains("return this.Field;"), "{s}");
    }
    for (offset, name) in [
        (16, "Other"),
        (18, "Other"),
        (20, "Field"),
        (u32::MAX, "Other"),
    ] {
        let s = body(&[READ, RET], 8, 8, Some((offset, name)), false);
        assert!(!s.contains("return this.Field;"), "{s}");
    }
}
