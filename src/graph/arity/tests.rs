use super::*;

const RET: u32 = 0xd65f03c0;
const CALL: u32 = 0x94000080;
fn bytes(code: &[u32]) -> Vec<u8> {
    code.iter().copied().flat_map(u32::to_le_bytes).collect()
}
fn leaf(code: &[u32]) -> Option<Summary> {
    analyze(0x1000, &bytes(code), |_| None)
}

#[test]
fn incoming_registers_are_read_before_writes_and_revisited_at_joins() {
    let direct = leaf(&[
        0x91000421, // add x1,x1,#1
        0x52800002, // mov w2,#0 kills full X2
        0xaa0203e3, // mov x3,x2
        0xf2a00004, // movk x4,#0,lsl#16 reads X4
        RET,
    ])
    .unwrap();
    assert_eq!(direct.reads, bit(1) | bit(4));
    let join = leaf(&[
        0xb4000040, // cbz x0, join
        0x52800002, // mov w2,#0
        0xaa0203e3, // join: mov x3,x2
        0xb5ffffc1, // cbnz x1, -8
        RET,
    ])
    .unwrap();
    assert_eq!(join.reads, bit(0) | bit(1) | bit(2));
    assert_ne!(join.preserved & bit(2), 0);
}

#[test]
fn simd_and_indirect_result_paths_remain_conservative() {
    let scalar = leaf(&[
        0x1e222820, // fadd s0,s1,s2
        0xfd0003e0, // str d0,[sp]
        RET,
    ])
    .unwrap();
    assert_eq!(scalar.reads, bit(V0 + 1) | bit(V0 + 2));
    assert_eq!(scalar.preserved & bit(V0), 0);
    let result = leaf(&[0xf9000100, RET]).unwrap(); // str x0,[x8]
    assert_eq!(result.reads, bit(8) | bit(0));
    assert!(result.mask(0).is_none());
    let identity = leaf(&[RET]).unwrap();
    assert_eq!(
        identity.mask(bit(1) | bit(V0 + 3)),
        Some(bit(1) | bit(V0 + 3))
    );
    assert_eq!(identity.mask(0), Some(0));
    let system = leaf(&[0xd53bd048, 0xaa0803e0, RET]).unwrap(); // mrs x8,TPIDR_EL0
    assert_eq!(system.reads, 0);
}

#[test]
fn unknown_edges_or_incomplete_register_effects_abort_the_proof() {
    for op in [
        0xffffffff, // unknown
        0x4e041c00, // partial lane insert
        0xd53b4200, // unrelated system register
        0xd61f0100, // br x8
        0xd63f0100, // blr x8
        CALL,       // no nested summary
        0x14000040, // external B
        0xb4000800, // one unproven conditional edge
    ] {
        assert!(leaf(&[op, RET]).is_none(), "{op:#x}");
    }
    assert!(leaf(&[0x14000000]).is_none()); // self-loop with no exit
    assert!(leaf(&[0xd503201f]).is_none()); // no fallthrough instruction
    assert!(leaf(&[RET; WORDS + 1]).is_none());
    assert!(analyze(0x1002, &bytes(&[RET]), |_| None).is_none());
    assert!(analyze(0x1000, &[0, 0, 0], |_| None).is_none());
}

#[test]
fn nested_reads_and_preserved_registers_are_independent() {
    let seq = bytes(&[CALL, 0xaa0303e0, RET]); // mov x0,x3 after call
    let child = leaf(&[0xaa0103e0, RET]).unwrap(); // mov x0,x1
    let summary = analyze(0x1000, &seq, |target| (target == 0x1200).then_some(child)).unwrap();
    assert_eq!(summary.reads, bit(1) | bit(3));
    let child = leaf(&[0x52800003, RET]).unwrap();
    assert_eq!(analyze(0x1000, &seq, |_| Some(child)).unwrap().reads, 0);
    let mut calls = vec![CALL; 9];
    calls.push(RET);
    assert!(analyze(0x1000, &bytes(&calls), |_| Some(child)).is_none());
}

#[test]
fn positional_arguments_keep_holes_and_the_memory_dependency() {
    let mut g = Graph::build(0x1000, &bytes(&[CALL, RET]), |_| BANK, 0).unwrap();
    let s = &mut g.steps[0];
    let mem = s.read(MEM);
    assert!(trim(s, bit(V0 + 1)));
    assert!(s.read(7).is_some() && s.read(V0).is_some() && s.read(V0 + 1).is_some());
    assert!(s.read(V0 + 2).is_none());
    assert!(trim(s, bit(0) | bit(2)));
    assert!(s.read(1).is_some() && s.read(2).is_some() && s.read(3).is_none());
    assert!(!trim(s, BANK));
    assert_eq!(s.read(MEM), mem);
    assert!(trim(s, 0));
    assert_eq!(s.inputs, [(MEM, mem.unwrap())]);
}

#[test]
fn context_queries_stop_only_when_the_requested_register_is_dead_on_all_paths() {
    let check =
        |ops: &[u32]| candidate_inputs(bit(3), 0x1000, &bytes(ops), |_| None).map(|s| s.reads);
    // Both sides of CBZ X0 clear X3 before the unknown call.
    let mut branch = [0xb4000060, 0xaa1f03e3, CALL, 0x2a1f03e3, CALL, RET];
    assert_eq!(check(&branch), Some(0));
    branch[3] = 0xaa1f03e2;
    assert_eq!(check(&branch), None);
    branch[3] = 0xaa0303e2;
    branch[4] = RET;
    assert_eq!(check(&branch), Some(bit(3)));
    assert_eq!(check(&[0xf9000003, 0xaa1f03e3, CALL]), Some(bit(3)));
}

#[test]
fn overwrite_only_simd_reads_sources_before_killing_the_destination() {
    for op in [0x0e20d400, 0x0ea0d400, 0x2e20dc00, 0x2e20fc00] {
        for shape in [0, 0x40000000, 0x40400000] {
            let f = leaf(&[op | shape | (5 << 16) | (2 << 5) | 3, RET]).unwrap();
            assert_eq!(f.reads, bit(V0 + 2) | bit(V0 + 5));
            assert_eq!(f.preserved & bit(V0 + 3), 0);
        }
        assert!(vector_accesses(op | 0x00400000).is_none());
    }
    let f = leaf(&[
        0x2e22dc21, // fmul v1.2s,v1.2s,v2.2s
        0x5e0c0423, // mov s3,v1.s[1]
        0x0e040464, // dup v4.2s,v3.s[0]
        0x2e24fc81, // fdiv v1.2s,v4.2s,v4.2s
        RET,
    ])
    .unwrap();
    assert_eq!(f.reads, bit(V0 + 1) | bit(V0 + 2));
    assert_eq!(f.preserved & (bit(V0 + 1) | bit(V0 + 3) | bit(V0 + 4)), 0);
    for w in [0x4e041c00, 0x0e080400, 0x0e000400, 0x4e20cc00, 0x4f829021] {
        assert!(vector_accesses(w).is_none());
    }
}

#[test]
fn hidden_context_tracks_exact_nested_reads_clobbers_and_unvisited_suffixes() {
    // BL inner; MOV X9, X2; RET. Only a complete kill inside the inner
    // frame can make the outer read independent of the incoming X2.
    let run = |inner: &[u32], outer: &[u32]| {
        let a = bytes(outer);
        let b = bytes(inner);
        context_inputs(
            0x2000,
            bit(2),
            &mut 8,
            &|addr| match addr {
                0x2000 => Some(&a),
                0x2100 => Some(&b),
                _ => None,
            },
            &|_| None,
        )
        .is_some_and(|s| s.reads == 0)
    };
    let ret = 0xd65f03c0;
    let read = 0xaa0203e9;
    let kill = 0xaa1f03e2;
    let nested = [0x94000040, read, ret];
    assert!(run(&[kill, ret], &nested));
    assert!(!run(&[ret], &nested));
    assert!(!run(&[read, kill, ret], &nested));
    assert!(!run(&[0x34000040, kill, ret], &nested)); // one path preserves it
    assert!(!run(&[0x94000000, ret], &nested)); // recursive budget
    assert!(!run(&[0x94000001, ret], &nested)); // unknown call
    let mut long = vec![0xd503201f; WORDS + 1];
    long[WORDS] = ret;
    assert!(!run(&long, &nested));
    long[0] = kill;
    assert!(run(&long, &nested));
}

#[test]
fn hidden_context_tail_transfers_must_prove_every_nested_return() {
    let run = |tail: u32, inner: &[u32]| {
        let outer = bytes(&[0x94000040, 0xaa0203e9, RET]); // BL middle, read x2
        let middle = bytes(&[0xd503201f, tail]);
        let nested = bytes(inner);
        context_inputs(
            0x2000,
            bit(2),
            &mut 8,
            &|pc| match pc {
                0x2000 => Some(&outer),
                0x2100 => Some(&middle),
                0x2200 => Some(&nested),
                _ => None,
            },
            &|_| None,
        )
        .is_some_and(|s| s.reads == 0)
    };
    let branch = 0x1400003f;
    let kill = 0xaa1f03e2;
    assert!(run(branch, &[kill, RET]));
    assert!(!run(branch, &[RET]));
    assert!(!run(branch, &[0xaa0203e9, kill, RET]));
    assert!(!run(branch, &[0x34000040, kill, RET]));
    assert!(!run(branch + 1, &[kill, RET]));
    assert!(!run(0xd61f0200, &[kill, RET]));
}

#[test]
fn hidden_context_helper_requires_a_real_overwrite() {
    let mask = bit(2);
    let check = |declared: u128, code: &[u32]| {
        let b = bytes(code);
        let s = context_helper(mask, declared, Some((0x4000, &b)));
        (s.reads & mask != 0, s.preserved & mask != 0)
    };
    let kill = 0xaa1f03e2;
    assert_eq!(check(0, &[kill, RET]), (false, false));
    assert_eq!(check(0, &[RET]), (false, true));
    assert_eq!(check(0, &[0x94000020, RET]), (false, true));
    assert!(check(mask, &[kill, RET]).0);
    assert!(check(0, &[0xaa0203e9, kill, RET]).0);
    assert_eq!(context_helper(mask, 0, None).preserved, mask);
}
