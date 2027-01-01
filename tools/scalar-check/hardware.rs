// Appended to the synthetic ELF pipeline tests. Emit exactly the words
// decompiled by recover(), including RET, as an independent ARM64 oracle.
#[test]
fn emit_hardware_arithmetic() {
    use std::fmt::Write;
    let mut asm = String::from(".text\n");
    let mut methods = String::new();
    let mut calls = String::new();
    let ty = |kind: u64| ["int", "uint", "long", "ulong", "float", "double"][kind as usize - 8];
    let mut count = 0;
    let mut emit = |words: &[u32], input: u64, output: u64, arity: usize| {
        let mut code = words.to_vec();
        code.push(0xd65f03c0);
        let mut data = example(&code);
        data.elf[0x7c8..0x7d0].copy_from_slice(&0x830u64.to_le_bytes());
        data.elf[0x838..0x840].copy_from_slice(&(input << 16).to_le_bytes());
        data.elf[0x818..0x820].copy_from_slice(&(output << 16).to_le_bytes());
        let mut model = Model::load(&data).unwrap();
        let f = &mut model.md.methods[0];
        let name = format!("Arithmetic{count}");
        f.flags |= 16;
        f.name = name.clone().into();
        f.return_type = 0;
        let mut p = f.parameters[0].clone();
        p.type_index = 17;
        let names = &["x", "y", "z"][..arity];
        f.parameters = names
            .iter()
            .map(|n| {
                p.name = (*n).into();
                p.clone()
            })
            .collect();
        let result = recover(&model, 0, 128, true).unwrap();
        assert!(
            !result.source.contains("Native.") && result.opaque == 0,
            "{words:x?}\n{}",
            result.source
        );
        let decl = names
            .iter()
            .map(|n| format!("{} {n}", ty(input)))
            .collect::<Vec<_>>()
            .join(", ");
        let args = names
            .iter()
            .map(|n| format!("{n}{}", ty(input)))
            .collect::<Vec<_>>()
            .join(", ");
        writeln!(methods,"{}\n[System.Runtime.InteropServices.DllImport(\"oracle\")]\nstatic extern {} Hw{name}({decl});",result.source,ty(output)).unwrap();
        // ARM64 returns a number for divisors that would trap in managed
        // code. Check those against the C# operator and keep the hardware
        // oracle for every non-throwing case (including widening/copies).
        let first = words[0];
        if first & 0x7fff_fbe0 == 0x1ac1_0800 {
            let signed = first & (1 << 10) != 0;
            let wide = first >> 31 != 0;
            let rem = words.get(1).is_some_and(|w| w & 0x7fe0_8000 == 0x1b00_8000);
            writeln!(calls,
                "CheckInteger(() => {name}({args}), Hw{name}({args}), x, y, {signed}, {wide}, {rem}, \"{name} {words:x?}\");"
            ).unwrap();
        } else {
            writeln!(
                calls,
                "Check({name}({args}), Hw{name}({args}), \"{name} {words:x?}\");"
            )
            .unwrap();
        }
        let prefix = if cfg!(target_os = "macos") { "_" } else { "" };
        writeln!(
            asm,
            ".p2align 2\n.globl {prefix}Hw{name}\n{prefix}Hw{name}:"
        )
        .unwrap();
        for w in code {
            writeln!(asm, ".long 0x{w:08x}").unwrap();
        }
        count += 1;
    };
    // A vector comparison followed by a low-lane bitcast returns an
    // all-ones integer on true, including comparisons with signed zeros.
    for op in [0x0e21e400, 0x2e21e400, 0x2ea1e400] {
        emit(&[op, 0x1e260000], 12, 8, 2);
        emit(&[op | 0x40000001, 0x1e260020], 12, 8, 2);
        emit(&[op | 0x40400000, 0x9e660000], 13, 10, 2);
    }
    // Pairwise addition must use the old low lane and the inserted lane,
    // at the original precision. Exercise Rd == Rn and a distinct result.
    for (kind, ins, add) in [(12, 0x6e0c0420, 0x7e30d800), (13, 0x6e180420, 0x7e70d800)] {
        emit(&[ins, add], kind, kind, 2);
        emit(&[ins | 1, add | 0x20], kind, kind, 2);
    }
    for wide in [false, true] {
        let bit = u32::from(wide) << 31;
        let int = if wide { 10 } else { 8 };
        for signed in [false, true] {
            let op = 0x1ac10800 | bit | (u32::from(signed) << 10);
            for ret in [int, int + 1] {
                emit(&[op], int, ret, 2);
                emit(&[op | 2, 0x1b018040 | bit], int, ret, 2);
                emit(&[op | 2, 0x1b028020 | bit], int, ret, 2);
            }
            if !wide {
                emit(&[op], 8, 10, 2);
            }
            for fp in [12, 13] {
                let flags = bit | (u32::from(!signed) << 16) | (u32::from(fp == 13) << 22);
                for scale in [1, 7, if wide { 64 } else { 32 }] {
                    let imm = (64 - scale) << 10;
                    emit(&[0x1e020000 | flags | imm], int, fp, 1);
                    emit(&[0x1e180000 | flags | imm], fp, int, 1);
                }
            }
        }
        let fp = if wide { 13 } else { 12 };
        for (w, n) in [
            (0x7ea1d400, 2),
            (0x1e218800, 2),
            (0x1f010800, 3),
            (0x1f018800, 3),
            (0x1f210800, 3),
            (0x1f218800, 3),
            (0x1e21c000, 1),
        ] {
            emit(&[w | (u32::from(wide) << 22)], fp, fp, n);
        }
    }
    // The MOV may keep a W value or read its full X view. An X
    // consumer must always see a zero high word after W division.
    for div in [0x1ac10c08, 0x1ac10808] {
        for after in [0x2a0803e0, 0xaa0803e0, 0xd37ff900] {
            emit(&[div, after], 8, 10, 2);
        }
    }
    for div in [0x1ac10c08, 0x1ac10808] {
        emit(&[div, 0x8b020100], 10, 10, 3);
        emit(&[div, 0x7100011f, 0x1a9fa7e0], 8, 8, 2);
        emit(&[div | 0x80000000, 0xf100011f, 0x1a9fa7e0], 10, 8, 2);
    }
    std::fs::write("oracle.s", asm).unwrap();
    std::fs::write("Arithmetic.cs", methods).unwrap();
    std::fs::write("calls.cs", calls).unwrap();
}
