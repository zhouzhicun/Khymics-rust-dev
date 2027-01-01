use super::*;

#[test]
fn pc_relative_and_indirect_flow() {
    for (word, asm, flow) in [
        (0x14000002, "b #0x100c", Flow::Jump(0x100c)),
        (0x97ffffff, "bl #0x1000", Flow::Call(0x1000)),
        (0x54ffffe1, "b.ne #0x1000", Flow::Conditional(0x1000)),
        (0x54000033, "bc.lo #0x1008", Flow::Conditional(0x1008)),
        (0x35ffffc1, "cbnz w1, #0xffc", Flow::Conditional(0xffc)),
        (
            0xb7f80021,
            "tbnz x1, #0x3f, #0x1008",
            Flow::Conditional(0x1008),
        ),
        (0xd61f0040, "br x2", Flow::JumpIndirect),
        (0xd71f0822, "braa x1, x2", Flow::JumpIndirect),
        (0xd63f0060, "blr x3", Flow::CallIndirect),
        (0xd73f0c22, "blrab x1, x2", Flow::CallIndirect),
        (0xd65f03c0, "ret", Flow::Return),
        (0xd65f0bff, "retaa", Flow::Return),
        (0xd4200000, "brk #0x0", Flow::Trap),
        (0, "udf #0x0", Flow::Trap),
        (0xb0000020, "adrp x0, #0x6000", Flow::Next),
        (0x10000020, "adr x0, #0x1008", Flow::Next),
        (0x58000020, "ldr x0, #0x1008", Flow::Next),
        (0xffffffff, ".word #0xffffffff", Flow::Next),
    ] {
        let inst = decode(word, 0x1004);
        assert_eq!(inst.asm(), asm, "{word:08x}");
        assert_eq!(inst.flow, flow, "{word:08x}");
    }
    assert_eq!(decode(0x17ffffff, 0).flow, Flow::Jump(u64::MAX - 3));
    assert_eq!(decode(0x14000001, u64::MAX - 3).flow, Flow::Jump(0));
}

#[test]
fn register_effects_are_versioned_before_writeback() {
    for (word, asm, reads, writes) in [
        (0x910003fd, "mov x29, sp", "sp", "x29"),
        (0xf2a00020, "movk x0, #0x1, lsl #0x10", "x0", "x0"),
        (0x2a0103e0, "mov w0, w1", "w1", "w0"),
        (0x8b22c820, "add x0, x1, w2, sxtw #0x2", "x1,w2", "x0"),
        (0xeb224c3f, "cmp x1, w2, uxtw #0x3", "x1,w2", "nzcv"),
        (0xeb22403f, "cmp x1, w2, uxtw", "x1,w2", "nzcv"),
        (0xeb020c3f, "cmp x1, x2, lsl #0x3", "x1,x2", "nzcv"),
        (0xeb02003f, "cmp x1, x2", "x1,x2", "nzcv"),
        (0x9a9f17e0, "cset x0, eq", "nzcv", "x0"),
        (0xd53b4200, "mrs x0, nzcv", "nzcv", "x0"),
        (0xd51b4200, "msr nzcv, x0", "x0", "nzcv"),
        (0xd65f03c0, "ret", "x30", ""),
        (0xd63f0040, "blr x2", "x2", "x30"),
        (
            0xa9bf7bfd,
            "stp x29, x30, [sp, #-0x10]!",
            "x29,x30,sp",
            "sp",
        ),
        (0xa8c17bfd, "ldp x29, x30, [sp], #0x10", "sp", "x29,x30,sp"),
        (0xc8027c20, "stxr w2, x0, [x1]", "x0,x1", "w2"),
        (0xc8a07c21, "cas x0, x1, [x1]", "x0,x1", "x0"),
        (0x4e041c20, "ins v0.s[0], w1", "v0.s[0],w1", "v0.s[0]"),
        (
            0x6eb44634,
            "ushl v20.4s, v17.4s, v20.4s",
            "v17.4s,v20.4s",
            "v20.4s",
        ),
    ] {
        let inst = decode(word, 0);
        assert_eq!(inst.asm(), asm);
        assert_eq!(inst.reads().join(","), reads, "{asm}");
        assert_eq!(inst.writes().join(","), writes, "{asm}");
    }
    let simd = decode(0x6eb44634, 0);
    assert_eq!(simd.register_masks(), ((1 << 49) | (1 << 52), 1 << 52));
    assert_eq!(register_bits("v17.4s"), Some(128));
    assert_eq!(register_bits("v17.2s"), Some(64));
    assert_eq!(register_bits("x31"), None);
    assert_eq!(register_bits("wzr"), Some(32));
    assert_eq!(register_bits("sxtw"), None);
}

#[test]
fn effective_addresses_preserve_access_order_and_sign() {
    let pre = decode(0xa9bf7bfd, 0).memory.unwrap();
    assert_eq!(pre.address(64, 0), (48, Some(48)));
    let post = decode(0xa8c17bfd, 0).memory.unwrap();
    assert_eq!(post.address(48, 0), (48, Some(64)));
    let indexed = decode(0xf862d820, 0).memory.unwrap();
    assert_eq!(indexed.address(64, 0xffff_ffff), (56, None));
    assert_eq!(indexed.extend.as_deref(), Some("sxtw"));
}

#[test]
fn condition_truth_table_including_nv_and_inverted_aliases() {
    for flags in 0..16 {
        let (n, z, c, v) = (
            flags & 8 != 0,
            flags & 4 != 0,
            flags & 2 != 0,
            flags & 1 != 0,
        );
        let expected = [
            z,
            !z,
            c,
            !c,
            n,
            !n,
            v,
            !v,
            c && !z,
            !c || z,
            n == v,
            n != v,
            !z && n == v,
            z || n != v,
            true,
            true,
        ];
        for (code, expected) in expected.into_iter().enumerate() {
            let inst = decode(0x54000000 | code as u32, 0);
            assert_eq!(inst.condition.unwrap().test(flags), expected);
        }
    }
    assert_eq!(decode(0x9a9f17e0, 0).condition, Some(Condition::Eq));
}

#[test]
fn bitfield_aliases_and_exhaustive_masks() {
    for (word, asm) in [
        (0x53001c20, "uxtb w0, w1"),
        (0x93407c21, "sxtw x1, w1"),
        (0xd37cec20, "lsl x0, x1, #0x4"),
        (0xd342fc20, "lsr x0, x1, #0x2"),
        (0xb37c0c20, "bfi x0, x1, #0x4, #0x4"),
        (0x93402820, "sbfx x0, x1, #0x0, #0xb"),
    ] {
        assert_eq!(decode(word, 0).asm(), asm);
    }
    let mask = |len: u32| u64::MAX >> (64 - len);
    for bits in [32u32, 64] {
        for kind in 0..3 {
            for r in 0..bits {
                for s in 0..bits {
                    let word = (if bits == 64 { 0x93400000 } else { 0x13000000 })
                        | kind << 29
                        | r << 16
                        | s << 10;
                    let inst = decode(word, 0);
                    let bf = inst.bitfield.unwrap();
                    let rotate = |value: u64| {
                        if bits == 32 {
                            u64::from((value as u32).rotate_right(r))
                        } else {
                            value.rotate_right(r)
                        }
                    };
                    let field_mask = rotate(mask(s + 1));
                    let output_mask = mask((s + bits - r) % bits + 1);
                    for value in [0, u64::MAX, 0x8000_55aa_33cc_1089] {
                        let prior = 0xdead_beef_fff0_1248;
                        let base = if kind == 1 { prior } else { 0 };
                        let low = (rotate(value) & field_mask) | (base & !field_mask);
                        let high = if kind == 0 && (value >> s) & 1 != 0 {
                            u64::MAX
                        } else {
                            base
                        };
                        assert_eq!(
                            bf.eval(value, prior),
                            ((high & !output_mask) | (low & output_mask)) & mask(bits),
                            "{word:08x}"
                        );
                    }
                }
            }
        }
    }
}

#[test]
fn simd_register_shift_all_sizes_signs_and_counts() {
    for (opcode, width, lanes) in [
        (0x0e204400, 8, 8),
        (0x4e204400, 8, 16),
        (0x0e604400, 16, 4),
        (0x4e604400, 16, 8),
        (0x0ea04400, 32, 2),
        (0x4ea04400, 32, 4),
        (0x4ee04400, 64, 2),
        (0x5ee04400, 64, 1),
    ] {
        for signed in [false, true] {
            let word = opcode | (u32::from(!signed) << 29) | 20 << 16 | 17 << 5 | 20;
            let inst = decode(word, 0);
            let shift = inst.simd_shift.unwrap();
            assert_eq!(
                shift,
                SimdShift {
                    bits: width,
                    lanes,
                    signed
                }
            );
            let mask = (1u128 << width) - 1;
            for control in -128i32..128 {
                let mut expected = 0;
                let mut counts = 0;
                let data = 0x80000001_ff001234_ffffffff_02031011u128;
                for i in 0..lanes {
                    let start = i * width;
                    let value = (data >> start) & mask;
                    let amount = (control as u8).wrapping_add(i * 13) as i8;
                    counts |= ((0x22222222_aaaaaa00 | (amount as u8 as u128)) & mask) << start;
                    let value = if signed && value > mask / 2 {
                        value as i128 - (1i128 << width)
                    } else {
                        value as i128
                    };
                    let out = if amount >= 0 {
                        value << amount
                    } else {
                        value >> amount.unsigned_abs().min(127)
                    };
                    expected |= ((out as u128) & mask) << start;
                }
                assert_eq!(
                    shift.eval(data, counts),
                    expected,
                    "word {word:08x} shift {control}"
                );
            }
        }
    }
    for reserved in [0x0ee14400, 0x2ee14400, 0x7ea14400] {
        assert_eq!(decode(reserved, 0).status(), "invalid");
    }
}

#[test]
fn system_register_source_keeps_high_bit_and_sysl_defines_destination() {
    let write = decode(0xd51b421e, 0);
    assert_eq!(write.asm(), "msr nzcv, x30");
    assert_eq!(write.register_masks(), (1 << 30, 1 << 64));
    let sys = decode(0xd50b7420, 0);
    assert_eq!(sys.asm(), "sys #0x3, c7, c4, #0x1, x0");
    assert_eq!(sys.register_masks(), (1, 0));
    let sysl = decode(0xd528001f - 1, 0);
    assert_eq!(sysl.asm(), "sysl x30, #0x0, c0, c0, #0x0");
    assert_eq!(sysl.register_masks(), (0, 1 << 30));
}

#[test]
fn modified_immediates_cover_each_byte_selector_and_vector_width() {
    // Reference expansion by bytes, independent of the lane replication in
    // the evaluator. A 64-bit write clears the high half even for ORR/BIC.
    let prior = 0x4321fedcabcd1234_f00ff10a55667788u128;
    for size in 0..2 {
        for invert in 0..2 {
            for mode in 0..16 {
                for v in 0..256u32 {
                    let word = 0x0f000400
                        | size << 30
                        | invert << 29
                        | mode << 12
                        | (v >> 5) << 16
                        | (v & 31) << 5;
                    let value = VectorImmediate::from_word(word);
                    if mode == 15 {
                        assert!(value.is_none());
                        continue;
                    }
                    let value = value.unwrap();
                    let logic = mode < 12 && mode % 2 == 1;
                    let mut result = [0u8; 16];
                    for i in 0..8 << size {
                        let old = prior.to_le_bytes()[i];
                        let x = v as u8;
                        let mask = match mode {
                            0..=7 => {
                                if i % 4 == (mode / 2) as usize {
                                    x
                                } else {
                                    0
                                }
                            }
                            8..=11 => {
                                if i % 2 == ((mode - 8) / 2) as usize {
                                    x
                                } else {
                                    0
                                }
                            }
                            12 => [255, x, 0, 0][i % 4],
                            13 => [255, 255, x, 0][i % 4],
                            _ if invert == 0 => x,
                            _ => {
                                if (x >> (i % 8)) & 1 == 0 {
                                    0
                                } else {
                                    255
                                }
                            }
                        };
                        result[i] = match (logic, invert) {
                            (true, 0) => old | mask,
                            (true, _) => old & !mask,
                            (false, 1) if mode != 14 => !mask,
                            _ => mask,
                        };
                    }
                    assert_eq!(
                        value.eval(Some(prior)),
                        Some(u128::from_le_bytes(result)),
                        "{word:#x}"
                    );
                    assert_eq!(value.eval(None).is_none(), logic);
                }
            }
        }
    }
}

#[test]
fn register_banks_match_decoder_and_keep_zero_distinct_from_sp() {
    use crate::graph::{SP, V0, name, reg};
    for size in [SizeCode::X, SizeCode::W] {
        for n in 0..=32 {
            let zero = gpr(size, n, false);
            let stack = gpr(size, n, true);
            assert_eq!(zero, Operand::Register(size, n).to_string());
            assert_eq!(stack, Operand::RegisterOrSP(size, n).to_string());
            assert_eq!(reg(&zero), (n < 31).then_some(n as u8));
            assert_eq!(reg(&stack), (n <= 31).then_some(n as u8));
            if n < 31 {
                assert_eq!(name(n as u8), format!("x{n}"));
            }
        }
    }
    assert_eq!(reg("  wsp "), Some(SP));
    assert_eq!(reg("　fp　"), Some(29));
    for n in 0..32 {
        for bank in ['b', 'h', 's', 'd', 'q', 'v'] {
            assert_eq!(reg(&format!("{bank}{n}")), Some(V0 + n));
        }
        assert_eq!(reg(&format!("v{n}.4s[0]")), Some(V0 + n));
        assert_eq!(name(V0 + n), format!("v{n}"));
    }
    for s in ["x", "W1", "v32", "w100", "x2x", "s0 ", "x1汉", "汉", "x😀"] {
        assert_eq!(register_bits(s), None);
        if s != "s0 " {
            assert_eq!(reg(s), None);
        }
    }
}

#[test]
fn pairwise_float_reduction_uses_one_old_vector_and_one_scalar_result() {
    use super::PairSum;
    use crate::graph::{V0, bit};
    for (base, bits) in [(0x7e30_d800u32, 32), (0x7e70_d800, 64)] {
        for src in 0..32 {
            for dst in 0..32 {
                let word = base | u32::from(src) << 5 | u32::from(dst);
                assert_eq!(PairSum::decode(word), Some(PairSum { src, dst, bits }));
                let ins = super::decode(word, 0x1000);
                assert_eq!(ins.op, super::Op::Float);
                assert_eq!(ins.register_masks(), (bit(V0 + src), bit(V0 + dst)));
            }
        }
    }
    for word in [
        0x7e30_f800,
        0x7e30_c800,
        0x2e20_d400,
        0x7e30_d400,
        0x5ef1_b800,
        0x1e20_2800,
    ] {
        assert_eq!(PairSum::decode(word), None);
    }
}

#[test]
fn thread_pointer_is_a_distinct_64_bit_read() {
    for r in 0..32 {
        let ins = decode(0xd53b_d040 | r, 0x1000);
        assert_eq!(ins.op, Op::ThreadPointer);
        assert_eq!(ins.register_masks(), (0, if r == 31 { 0 } else { 1 << r }));
    }
    for w in [0xd53b_d060, 0xd51b_d040, 0xd53b_4200] {
        assert_ne!(decode(w, 0x1000).op, Op::ThreadPointer)
    }
}

#[test]
fn vector_compare_mask_encodings_exclude_fp16_scalars_and_reserved_q0_double() {
    use crate::graph::{V0, bit};
    for (shape, width, lanes) in [(0, 32, 2), (0x40000000, 32, 4), (0x40400000, 64, 2)] {
        for (op, relation) in [(0x0e20e400, "=="), (0x2e20e400, ">="), (0x2ea0e400, ">")] {
            for r in 0u8..32 {
                let word = op | shape | u32::from(r) << 16 | u32::from(31 - r) << 5 | u32::from(r);
                let value = FloatMask::decode(word).unwrap();
                assert_eq!(
                    (value.width, value.lanes, value.relation),
                    (width, lanes, relation)
                );
                assert_eq!((value.left, value.right, value.result), (31 - r, r, r));
                assert_eq!(
                    decode(word, 0x1000).register_masks(),
                    (bit(V0 + r) | bit(V0 + 31 - r), bit(V0 + r))
                );
            }
        }
    }
    for w in [0x2ee1e400, 0x7ea1e400, 0x2ea12400, 0x2ea1ec00, 0x0ea0c800] {
        assert_eq!(FloatMask::decode(w), None);
    }
}
