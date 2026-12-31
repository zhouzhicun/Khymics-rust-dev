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
        m.name = (*name).into();
        let w = if n < 8 || n & 1 != 0 { 17 } else { 0 };
        m.return_type = w;
        let param = m.parameters[0].clone();
        m.parameters = ["arg1", "arg2", "acc"]
            .iter()
            .enumerate()
            .map(|(i, k)| {
                let mut p = param.clone();
                p.name = k.to_string().into();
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

// Encode independent flag producers followed by CSET for every non-trivial
// A64 condition. The C# runner computes NZCV independently using BigInteger.
#[test]
fn generate_predicates() {
    let mut methods = String::new();
    for (op, ins, kind, ty) in [
        ("Sub32", 0x6b01001fu32, 8u64, "int"),
        ("Sub64", 0xeb01001f, 10, "long"),
        ("Add32", 0x2b01001f, 8, "int"),
        ("Add64", 0xab01001f, 10, "long"),
        ("And32", 0x6a01001f, 8, "int"),
        ("And64", 0xea01001f, 10, "long"),
        ("F32", 0x1e212000, 12, "float"),
        ("F64", 0x1e612000, 13, "double"),
        ("SubU32", 0x6b01001f, 9, "uint"),
        ("SubU64", 0xeb01001f, 11, "ulong"),
        ("SubLow", 0x6b01001f, 10, "long"),
        ("SubExt", 0xeb214c1f, 10, "long"),
        ("SubBool", 0x6b01001f, 2, "bool"),
        ("GateSub", 0x7a41100a, 8, "int"),
        ("GateAdd", 0x3a411005, 8, "int"),
        ("GateFloat", 0x1e211406, 12, "float"),
    ] {
        for cc in 0..14 {
            let mut code = Vec::new();
            match op {
                "GateSub" | "GateAdd" => code.push(0x7100001f), // cmp w0, #0
                "GateFloat" => code.push(0x1e202008),           // fcmp s0, #0
                _ => {}
            }
            code.extend([ins, 0x1a9f07e0 | ((cc ^ 1) << 12), 0xd65f03c0]);
            let mut data = example(&code);
            data.elf[0x7c8..0x7d0].copy_from_slice(&0x830u64.to_le_bytes());
            data.elf[0x838..0x840].copy_from_slice(&(kind << 16).to_le_bytes());
            let mut m = Model::load(&data).unwrap();
            let f = &mut m.md.methods[0];
            f.flags |= 16;
            f.name = format!("Test{op}_{cc}").into();
            f.return_type = 0;
            let param = f.parameters[0].clone();
            f.parameters = ["a", "b"]
                .map(|name| {
                    let mut p = param.clone();
                    p.type_index = 17;
                    p.name = name.into();
                    p
                })
                .to_vec();
            let out = recover(&m, 0, 128, true).unwrap();
            assert_eq!(out.opaque, 0, "{}", out.source);
            assert!(
                !out.source.contains("Native."),
                "{} {}",
                out.ssa,
                out.source
            );
            methods.push_str(&out.source);
        }
        let names = (0..14)
            .map(|i| format!("Test{op}_{i}"))
            .collect::<Vec<_>>()
            .join(", ");
        methods.push_str(&format!(
            "static Func<{ty}, {ty}, int>[] {op} = {{ {names} }};\n"
        ));
    }
    std::fs::write(std::env::var("PRED_OUT").unwrap(), methods).unwrap();
}

// Scalar A64 op S0,S0,S1 and op D0,D0,D1, followed by RET. Test the
// actually recovered method body, including parameter and return widths.
#[test]
fn generate_minmax() {
    let mut methods = String::new();
    for (op, single) in [
        ("fmin", 0x1e215800u32),
        ("fmax", 0x1e214800),
        ("fminnm", 0x1e217800),
        ("fmaxnm", 0x1e216800),
    ] {
        for (bits, kind, word) in [(32, 12u64, single), (64, 13, single | 0x00400000)] {
            let mut data = example(&[word, 0xd65f03c0]);
            data.elf[0x7c8..0x7d0].copy_from_slice(&0x830u64.to_le_bytes());
            data.elf[0x838..0x840].copy_from_slice(&(kind << 16).to_le_bytes());
            let mut m = Model::load(&data).unwrap();
            let f = &mut m.md.methods[0];
            f.flags |= 16;
            f.name = format!("{op}{bits}").into();
            f.return_type = 17;
            let param = f.parameters[0].clone();
            f.parameters = ["a", "b"]
                .map(|name| {
                    let mut p = param.clone();
                    p.type_index = 17;
                    p.name = name.into();
                    p
                })
                .to_vec();
            let out = recover(&m, 0, 128, true).unwrap();
            assert_eq!(out.opaque, 0, "{}", out.source);
            assert!(
                !out.source.contains("Native."),
                "{} {}",
                out.ssa,
                out.source
            );
            methods.push_str(&out.source);
        }
    }
    std::fs::write(std::env::var("MINMAX_OUT").unwrap(), methods).unwrap();
}

#[test]
fn generate_rounding() {
    let mut methods = String::new();
    // (FRINT scalar, FCVT to signed W with the same rounding mode).
    for (mode, frint, fcvt) in [
        ('N', 0x1e24_4000u32, 0x1e20_0000u32),
        ('A', 0x1e26_4000, 0x1e24_0000),
        ('P', 0x1e24_c000, 0x1e28_0000),
        ('M', 0x1e25_4000, 0x1e30_0000),
        ('Z', 0x1e25_c000, 0x1e38_0000),
    ] {
        for (bits, fp, size) in [(32, 12u64, 0), (64, 13, 1 << 22)] {
            for (kind, name, op) in [
                (fp, "F", frint),
                (8, "I", fcvt),
                (9, "U", fcvt | (1 << 16)),
                (10, "L", fcvt | (1 << 31)),
                (11, "UL", fcvt | (1 << 31) | (1 << 16)),
            ] {
                let mut data = example(&[op | size, 0xd65f03c0]);
                data.elf[0x7c8..0x7d0].copy_from_slice(&0x830u64.to_le_bytes());
                data.elf[0x838..0x840].copy_from_slice(&(fp << 16).to_le_bytes());
                data.elf[0x818..0x820].copy_from_slice(&(kind << 16).to_le_bytes());
                let mut m = Model::load(&data).unwrap();
                let f = &mut m.md.methods[0];
                f.flags |= 16;
                f.name = format!("Round{bits}{mode}{name}").into();
                f.return_type = 0;
                f.parameters[0].type_index = 17;
                let out = recover(&m, 0, 128, true).unwrap();
                assert_eq!(out.opaque, 0, "{} {}", out.ssa, out.source);
                assert!(!out.source.contains("Native."), "{}", out.source);
                methods.push_str(&out.source);
            }
        }
    }
    // FCVTZS W9,D0; compare D0 with +Inf and select the sign bit
    // or W9. W0 must be zero-extended for both wide return types.
    for (kind, name) in [(8u64, "I"), (9, "U"), (10, "L"), (11, "UL")] {
        let mut data = example(&[
            0xd2effe08, 0x1e780009, 0x9e670101, 0x52b00008, 0x1e612000, 0x1a890100, 0xd65f03c0,
        ]);
        data.elf[0x7c8..0x7d0].copy_from_slice(&0x830u64.to_le_bytes());
        data.elf[0x838..0x840].copy_from_slice(&(13u64 << 16).to_le_bytes());
        data.elf[0x818..0x820].copy_from_slice(&(kind << 16).to_le_bytes());
        let mut m = Model::load(&data).unwrap();
        let f = &mut m.md.methods[0];
        f.flags |= 16;
        f.name = format!("Select{name}").into();
        f.return_type = 0;
        f.parameters[0].type_index = 17;
        let out = recover(&m, 0, 128, true).unwrap();
        assert_eq!(out.opaque, 0, "{} {}", out.ssa, out.source);
        assert!(!out.source.contains("Native."), "{}", out.source);
        methods.push_str(&out.source);
    }
    std::fs::write(std::env::var("ROUND_OUT").unwrap(), methods).unwrap();
}
