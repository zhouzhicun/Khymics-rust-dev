//! Dynamic subframes lose the exact SP delta. Recognize only a fixed X29
//! record with an independently verified epilogue. Removing the saves also
//! needs closed exits and proof of every use of each dynamic frame address.
use super::*;
use crate::graph::Step;
use gimli::{CfaRule, Register, RegisterRule};

const FP: Reg = 29;
const SET_FP: u32 = 0x910003fd;
const RESET_SP: u32 = 0x910003bf;
const PAIR_IMM: u32 = 127 << 15;

pub(super) fn restores(g: &Graph, m: &Model<'_>, plan: &mut Plan) -> Option<()> {
    let start = g.steps.first()?.ins.pc;
    if g.steps[0].ins.word & !PAIR_IMM != 0xa9807bfd {
        return None;
    }
    let end = m.native.function_end(start)?;
    let calls = g.steps.iter().filter_map(|s| {
        matches!(s.ins.flow, Flow::Call(_) | Flow::CallIndirect).then_some(s.ins.pc)
    });
    let (size, slots) = m.native.common_frame(start, calls, |row| {
        let CfaRule::RegisterAndOffset {
            register: Register(29),
            offset,
        } = row.cfa()
        else {
            return None;
        };
        let slots = std::array::from_fn(|n| match row.register(Register(19 + n as u16)) {
            RegisterRule::Offset(a) => Some(a),
            _ => None,
        });
        Some((*offset, slots))
    })?;
    apply(g, plan, end, size, slots, Some(m))
}

// SP must move down by an unsigned multiple of 16, never up. Match the
// actual definitions, including ABI clobbers, without treating a masked
// register as a constant displacement.
fn descends(steps: &[Step], i: usize, aligned: &HashSet<Id>) -> Option<Id> {
    let mov = &steps[i];
    if mov.ins.word & !0x3e0 != 0x9100001f {
        return None;
    }
    let r = reg(mov.ins.operands.get(1)?)?;
    let prior = &steps[i.saturating_sub(16)..i];
    let sub = prior.iter().rev().find(|s| s.written(r).is_some())?;
    if sub.ins.word & 0xffe0fc00 != 0xcb000000 || sub.written(r) != mov.read(r) {
        return None;
    }
    let a = reg(sub.ins.operands.get(1)?)?;
    let b = reg(sub.ins.operands.get(2)?)?;
    let src = sub.read(a)?;
    if !aligned.contains(&sub.read(b)?) {
        return None;
    }
    let copy = prior.iter().rposition(|s| s.written(a) == Some(src))?;
    (prior[copy].ins.word & !31 == 0x910003e0
        && !prior[copy + 1..].iter().any(|s| s.written(SP).is_some()))
    .then_some(src)
}

// A local or incoming address may be passed directly or selected against another
// argument. Only follow explicit, single-use 64-bit copies into a call.
// The address and every memory operation involving it remain materialized.
fn argument(g: &Graph, steps: &[Step], fixed: i64, size: i64) -> Option<()> {
    let s = steps.first()?;
    let offset = i64::from(s.ins.word >> 10 & 4095);
    match s.ins.word & 0xffc003e0 {
        0xd10003a0 if (1..=fixed).contains(&offset) => {} // FP - local offset
        0x910003a0 if offset >= size => {}                // FP + size = entry SP
        _ => return None,
    }
    let mut r = (s.ins.word & 31) as Reg;
    if r >= FP {
        return None;
    }
    let mut value = s.written(r)?;
    for next in steps.iter().skip(1).take(16) {
        if next.read(r) != Some(value) {
            continue;
        }
        if g.uses[value as usize] != 1 {
            return None;
        }
        if matches!(next.ins.flow, Flow::Call(_) | Flow::CallIndirect) {
            return (r < 8 && next.ins.operands.first().and_then(|o| reg(o)) != Some(r))
                .then_some(());
        }
        if !matches!(next.ins.mnemonic.as_str(), "csel" | "mov")
            || !next.ins.operands.first()?.starts_with('x')
        {
            return None;
        }
        r = reg(next.ins.operands.first()?)?;
        value = next.written(r)?;
    }
    None
}

fn transfer(s: &Step, plan: &Plan, slots: &[Option<i64>; 12], load: bool) -> Option<u32> {
    let (8, n) = layout(&s.ins)? else { return None };
    let mem = s.ins.memory.as_ref()?;
    let first = *plan.get(&s.ins.pc)?;
    if mem.base != "sp"
        || mem.index.is_some()
        || mem.writeback
        || s.ins.mnemonic.starts_with("ld") != load
    {
        return None;
    }
    let mut mask = 0;
    for (k, operand) in s.ins.operands.iter().take(n).enumerate() {
        let r = reg(operand)?;
        if !(19..=28).contains(&r)
            || !operand.starts_with('x')
            || mask & (1 << r) != 0
            || slots[(r - 19) as usize] != Some(first + 8 * k as i64)
            || !load && s.read(r) != Some(Id::from(r))
        {
            return None;
        }
        mask |= 1 << r;
    }
    Some(mask)
}

// Each dynamic allocation is below a fixed, nonempty local area below FP.
// As in the SP-based CFI rule, a well-formed ABI call must preserve its
// caller's live save area. Check every known outgoing window as well as
// direct uses of the new addresses: a store of an address, arithmetic,
// reloading through memory, unknown views and phi merges all veto removal.
fn private_buffers(
    g: &Graph,
    mut uses: HashMap<Id, u32>,
    fixed: i64,
    outgoing: impl Fn(u64) -> Option<u64>,
) -> bool {
    for step in &g.steps {
        let ins = &step.ins;
        if let Flow::Call(target) = ins.flow
            && outgoing(target).is_some_and(|n| n > fixed as u64)
        {
            return false;
        }
        for &(r, id) in &step.inputs {
            let Some(n) = uses.get_mut(&id) else { continue };
            *n += 1;
            if ins.word & !0x3e0 == 0x9100001f {
                continue; // MOV SP,Xn already checked by descends
            }
            if ins.word & !0x001f001f == 0xaa0003e0 {
                let dst = (ins.word & 31) as Reg;
                // X8 may carry the indirect result even if omitted from
                // the call's explicit SSA inputs. Zero uses cannot clear it.
                if dst == 8 || dst >= FP {
                    return false;
                }
                let Some(alias) = step.written(dst) else {
                    return false;
                };
                uses.insert(alias, 0);
                continue;
            }
            if matches!(ins.flow, Flow::Call(_) | Flow::CallIndirect)
                && r < 8
                // A pointer-returning helper could hand the address back
                // for further arithmetic outside this direct def-use walk.
                && step.written(0).is_some_and(|v|g.uses[v as usize]==0)
                && ins.operands.first().and_then(|v| reg(v)) != Some(r)
            {
                continue;
            }
            return false;
        }
    }
    uses.into_iter().all(|(id, n)| n == g.uses[id as usize])
}

fn apply(
    g: &Graph,
    plan: &mut Plan,
    end: u64,
    size: i64,
    slots: [Option<i64>; 12],
    model: Option<&Model<'_>>,
) -> Option<()> {
    let entry = g.blocks.first()?;
    if !(32..=96).contains(&size)
        || size % 16 != 0
        || !entry.preds.is_empty()
        || slots[10] != Some(-size)
        || slots[11] != Some(8 - size)
        || g.steps[0].ins.word & !PAIR_IMM != 0xa9807bfd
        || plan.get(&g.steps[0].ins.pc) != Some(&-size)
    {
        return None;
    }
    let mut saved = 0;
    let mut setup = 1;
    for s in g.steps.get(1..entry.ops.end)? {
        if s.ins.word == SET_FP {
            break;
        }
        let part = transfer(s, plan, &slots, false)?;
        if saved & part != 0 {
            return None;
        }
        saved |= part;
        setup += 1;
    }
    if setup + 1 >= entry.ops.end || saved == 0 || g.steps[setup].ins.word != SET_FP {
        return None;
    }
    let mut seen = HashSet::new();
    for (k, off) in slots[..10].iter().enumerate() {
        if off.is_some() != (saved & (1 << (k + 19)) != 0)
            || off.is_some_and(|off| {
                off % 8 != 0 || !(16 - size..0).contains(&off) || !seen.insert(off)
            })
        {
            return None;
        }
    }
    let fp = g.steps[setup].written(FP)?;
    let reserve = g.steps[setup + 1].ins.word;
    let fixed = i64::from(reserve >> 10 & 4095);
    if reserve & 0xffc003ff != 0xd10003ff || fixed == 0 || fixed % 16 != 0 {
        return None;
    }
    let mut aligned = HashSet::new();
    let mut bases = HashSet::new();
    let mut drops = Vec::new();
    let mut dynamic = false;
    let mut buffers = HashMap::new();
    let mut pops = Vec::new();
    let mut private = true;
    for b in &g.blocks {
        let last = &g.steps[b.ops.end - 1];
        // No extrapolation beyond a truncated method. Even an exact-end
        // BL can have an unknown continuation; this rule never removes the
        // stores or changes that exit.
        if b.edges.iter().any(|pc| !g.index.contains_key(pc))
            && !(matches!(last.ins.flow, Flow::Call(_)) && last.ins.pc + 4 == end)
        {
            return None;
        }
        if last.ins.pc >= end || last.ins.flow == Flow::JumpIndirect && b.switch.is_none() {
            return None;
        }
        if b.edges.iter().any(|pc| !g.index.contains_key(pc))
            || b.edges.is_empty()
                && last.ins.flow != Flow::Return
                && !matches!(last.ins.flow,Flow::Call(target) if model.and_then(|m|m.helpers.get(&target)).is_some_and(|h|h.noreturn()))
        {
            private = false;
        }
        let body_end = if last.ins.flow == Flow::Return {
            if last.ins.word != 0xd65f03c0 || b.ops.len() < 4 {
                return None;
            }
            let pop = &g.steps[b.ops.end - 2];
            if pop.ins.word != 0xa8c07bfd | ((size as u32 / 8) << 15)
                || plan.get(&pop.ins.pc) != Some(&-size)
            {
                return None;
            }
            let lr = pop.written(30)?;
            if last.read(30) != Some(lr)
                || g.uses[lr as usize] != 1
                || g.uses[pop.written(FP)? as usize] != 0
            {
                private = false;
            }
            pops.push(b.ops.end - 2);
            let mut restores = 0;
            let mut i = b.ops.end - 2;
            while i > b.ops.start && g.steps[i - 1].ins.word != RESET_SP {
                i -= 1;
                let op = &g.steps[i];
                let part = transfer(op, plan, &slots, true)?;
                if restores & part != 0
                    || op.outputs.iter().any(|&(_, id)| g.uses[id as usize] != 0)
                {
                    return None;
                }
                restores |= part;
                drops.push(i);
            }
            if i == b.ops.start || restores != saved || g.steps[i - 1].read(FP) != Some(fp) {
                return None;
            }
            i - 1
        } else {
            b.ops.end
        };
        for i in b.ops.start.max(setup + 2)..body_end {
            let s = &g.steps[i];
            if s.ins.pc >= end || s.ins.mnemonic == ".word" || s.written(FP).is_some() {
                return None;
            }
            if s.read(FP).is_some() {
                if s.ins.memory.is_none() && s.read(FP) == Some(fp) {
                    private = false;
                    argument(g, &g.steps[i..body_end], fixed, size)?;
                    continue;
                }
                let m = s.ins.memory.as_ref()?;
                let (width, n) = layout(&s.ins)?;
                // Incoming arguments start at CFA. A caller-owned load is
                // disjoint from both the local allocation and the record.
                let caller = m.offset >= size && s.ins.mnemonic.starts_with("ld");
                let local = m.offset >= -fixed && m.offset <= -width * n as i64;
                if m.base != "x29"
                    || m.index.is_some()
                    || m.writeback
                    || !(caller || local)
                    || s.read(FP) != Some(fp)
                    || s.ins.operands.iter().take(n).any(|o| reg(o) == Some(FP))
                {
                    return None;
                }
            }
            if s.ins.word & 0xff800000 == 0x92000000 {
                let mask =
                    u64::from_str_radix(s.ins.operands.get(2)?.strip_prefix("#0x")?, 16).ok()?;
                if mask & 15 == 0 && mask <= 0x1fffffff0 {
                    aligned.insert(s.written((s.ins.word & 31) as Reg)?);
                }
            }
            if s.read(SP).is_some() {
                let id = s.written((s.ins.word & 31) as Reg)?;
                if s.ins.word & !31 != 0x910003e0 || g.uses[id as usize] != 1 {
                    return None;
                }
                bases.insert(id);
            }
            if s.written(SP).is_some() {
                let id = descends(&g.steps[b.ops.clone()], i - b.ops.start, &aligned)?;
                if !bases.remove(&id) {
                    return None;
                }
                let result = reg(s.ins.operands.get(1)?)?;
                // The SUB itself can place a new allocation in hidden X8.
                private &= result != 8;
                buffers.insert(s.read(result)?, 0);
                dynamic = true;
            }
        }
    }
    if !dynamic || !bases.is_empty() || drops.is_empty() {
        return None;
    }
    // The weaker proof still permits only dead callee-register reloads.
    if private
        && private_buffers(g, buffers, fixed, |target| {
            model.and_then(|m| m.outgoing_stack(target))
        })
    {
        for i in (0..setup).chain(pops) {
            let s = &g.steps[i];
            for n in 0..layout(&s.ins)?.1 {
                plan.actions.insert((s.ins.pc, n), Action::Drop);
            }
        }
    }
    for i in drops {
        let s = &g.steps[i];
        for n in 0..s.outputs.len() {
            plan.actions.insert((s.ins.pc, n), Action::Drop);
        }
    }
    Some(())
}

#[cfg(test)]
mod tests {
    use super::*;
    const PC: u64 = 0x1000;
    const CALL: u32 = 0x94001000;
    const CODE: [u32; 13] = [
        0xa9be7bfd, // stp fp,lr,[sp,#-32]!
        0xa9014ff4, // stp x20,x19,[sp,#16]
        SET_FP, 0xd10083ff, // sub sp,sp,#32
        0x910003e8, // mov x8,sp
        0x927c7129, // and x9,x9,#0x1fffffff0
        0xcb090113, // sub x19,x8,x9
        0x9100027f, // mov sp,x19
        CALL, RESET_SP, 0xa9414ff4, 0xa8c27bfd, 0xd65f03c0,
    ];
    fn check(code: &[u32], returns: u128, change: impl FnOnce(&mut [Option<i64>; 12])) -> Plan {
        let bytes = code
            .iter()
            .copied()
            .flat_map(u32::to_le_bytes)
            .collect::<Vec<_>>();
        let g = Graph::build(PC, &bytes, |_| 0xff, returns).unwrap();
        let mut p = Plan::new(&g, |_| None);
        let mut slots = [None; 12];
        slots[0] = Some(-8);
        slots[1] = Some(-16);
        slots[10] = Some(-32);
        slots[11] = Some(-24);
        change(&mut slots);
        apply(&g, &mut p, PC + bytes.len() as u64, 32, slots, None);
        p
    }
    #[test]
    fn normal_restore_is_dead_but_the_saved_values_remain_visible() {
        let mut code = CODE.to_vec();
        code.insert(9, 0xb40000a0); // cbz x0: alternate BL with a live frame
        code.push(CALL);
        let p = check(&code, 0, |_| {});
        assert_eq!(p.actions.len(), 2);
        for n in 0..2 {
            assert_eq!(p.action(PC + 44, n), Action::Drop);
            assert_eq!(p.action(PC + 4, n), Action::Keep);
            assert_eq!(p.action(PC + 48, n), Action::Keep);
        }
        let mut caller = CODE.to_vec();
        caller.insert(8, 0xf94013a2); // incoming x2 load above the entire record
        caller.insert(9, 0xd10043a3); // sub x3,x29,#16, consumed by BL
        assert_eq!(check(&caller, 0, |_| {}).actions.len(), 2);
        caller[9] = 0x910083a3; // add x3,x29,#32: exactly at CFA
        assert_eq!(check(&caller, 0, |_| {}).actions.len(), 2);
        caller[9] = 0x910063a3; // add x3,x29,#24: within the saved area
        assert!(check(&caller, 0, |_| {}).actions.is_empty());
    }
    #[test]
    fn retire_only_closed_frames_with_isolated_dynamic_buffers() {
        let mut body = CODE.to_vec();
        body.insert(8, 0xaa1303e0); // MOV X0,X19
        let plan = check(&body, 0, |_| {});
        assert_eq!(plan.actions.len(), 8);
        for n in 0..2 {
            for i in [0, 1, 11, 12] {
                assert_eq!(plan.action(PC + 4 * i, n), Action::Drop);
            }
        }
        for word in [
            0x91008260, // ADD X0,X19,#32 can reach FP
            0xf9401260, // LDR X0,[X19,#32]
            0xf9000013, // STR X19,[X0]
            0x2a1303e0, // MOV W0,W19
            0x910043a0, // ADD X0,X29,#16 into save record
        ] {
            body[8] = word;
            let plan = check(&body, 0, |_| {});
            assert_eq!(plan.action(PC, 0), Action::Keep, "{word:08x}");
            assert_eq!(plan.action(PC + 4, 1), Action::Keep);
        }
        body[8] = 0xaa1303e0;
        assert_eq!(check(&body, 1, |_| {}).action(PC, 0), Action::Keep);
        body[9] = 0xd63f0000; // BLR X0 uses the address as a target
        assert_eq!(check(&body, 0, |_| {}).action(PC, 0), Action::Keep);
        let bytes = CODE
            .into_iter()
            .flat_map(u32::to_le_bytes)
            .collect::<Vec<_>>();
        let g = Graph::build(PC, &bytes, |_| 0xff, 0).unwrap();
        let buffers = HashMap::from([(g.steps[6].written(19).unwrap(), 0)]);
        assert!(private_buffers(&g, buffers.clone(), 32, |_| Some(32)));
        assert!(!private_buffers(&g, buffers, 32, |_| Some(40)));
    }
    #[test]
    fn hidden_result_pointer_is_not_a_dead_copy() {
        // Signature refinement can remove X8 from the explicit read mask.
        // Its address can still reach an indirect aggregate return.
        let mut alias = CODE.to_vec();
        alias.insert(8, 0xaa1303e8); // MOV X8,X19
        let mut direct = CODE;
        direct[6] = 0xcb090108; // SUB X8,X8,X9
        direct[7] = 0x9100011f; // MOV SP,X8
        for code in [alias.as_slice(), direct.as_slice()] {
            let p = check(code, 0, |_| {});
            assert_eq!(p.action(PC, 0), Action::Keep);
            assert_eq!(p.action(PC + 4, 0), Action::Keep);
        }
    }
    #[test]
    fn require_the_full_ssa_and_cfi_evidence() {
        for (n, word) in [
            (5, 0xaa0003e9),  // unknown decrement
            (5, 0x92407d29),  // low bits not cleared
            (6, 0x8b090113),  // upward
            (6, 0xcb090513),  // shifted
            (6, 0xcb090133),  // unrelated base
            (7, 0x9100029f),  // unrelated SP
            (8, 0xf9400ba1),  // ordinary load from saved x20
            (8, 0xd10043a3),  // unconsumed address
            (8, 0x910043fd),  // modified FP
            (9, 0x9100027f),  // reset to dynamic SP instead of FP
            (10, 0xa94153f3), // swapped x20/x19
            (11, 0xa8c17bfd), // short pop
            (12, 0xd61f0120), // unresolved target
        ] {
            let mut w = CODE;
            w[n] = word;
            assert!(check(&w, 0, |_| {}).actions.is_empty(), "{n} {word:08x}");
        }
        assert!(check(&CODE, 1 << 19, |_| {}).actions.is_empty());
        for (n, off) in [
            (0, None),
            (0, Some(-16)),
            (10, Some(-24)),
            (11, None),
            (2, Some(-8)),
        ] {
            assert!(check(&CODE, 0, |slots| slots[n] = off).actions.is_empty());
        }
        let mut changed = CODE.to_vec();
        changed.insert(6, CALL); // scratch registers invalidated before SUB
        assert!(check(&changed, 0, |_| {}).actions.is_empty());
    }
}
