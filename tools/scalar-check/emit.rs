#[test]
fn generate_arithmetic() {
    let mut code = String::new();
    for (n, name) in [
        "smull", "smnegl", "smaddl", "smsubl", "umull", "umnegl", "umaddl", "umsubl", "lsr32",
        "lsr64", "asr32", "asr64",
    ]
    .iter()
    .enumerate()
    {
        let word = if n < 8 {
            0x9b210000
                | (if n & 1 != 0 { 0x8000 } else { 0 })
                | (if n & 4 != 0 { 0x800000 } else { 0 })
                | ((if n & 2 != 0 { 2 } else { 31 }) << 10)
        } else {
            0x1ac12000
                | (if n & 1 != 0 { 0x80000000 } else { 0 })
                | (if n & 2 != 0 { 0x800 } else { 0x400 })
        };
        let mut data = example(&[word, 0xd65f03c0]);
        data.elf[0x7c8..0x7d0].copy_from_slice(&0x830u64.to_le_bytes());
        data.elf[0x838..0x840].copy_from_slice(&0xa0000u64.to_le_bytes());
        let mut model = Model::load(&data).unwrap();
        let m = &mut model.md.methods[0];
        m.flags |= 16;
        m.name = (*name).to_string();
        let w = if n < 8 || n & 1 != 0 { 17 } else { 0 };
        m.return_type = w;
        let param = m.parameters[0].clone();
        m.parameters = ["arg1", "arg2", "acc"]
            .iter()
            .enumerate()
            .map(|(i, k)| {
                let mut p = param.clone();
                p.name = k.to_string();
                p.type_index = if i == 2 {
                    17
                } else if n >= 8 {
                    w
                } else {
                    0
                };
                p
            })
            .collect();
        let out = recover(&model, 0, 128, false).unwrap();
        assert_eq!(out.opaque, 0, "{}", out.source);
        assert!(!out.source.contains("Native."), "{}", out.source);
        code.push_str(&out.source);
    }
    std::fs::write(std::env::var("ARITH_OUT").unwrap(), code).unwrap();
}
