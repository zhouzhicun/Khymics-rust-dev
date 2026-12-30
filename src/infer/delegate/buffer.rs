//! A fully shared generic trampoline can receive addresses for scalar
//! parameters and an explicit result slot. Keep every physical store and
//! reload. Require both a matching descriptor and caller-side evidence.
use super::*;

type Stored = (Indirect, (u8, Id));

pub(crate) struct Buffered {
    pub args: Vec<Stored>,
    pub result: Indirect,
}

type Frame = (i64, [Option<i64>; 9]);

fn slot(prior: &[Step], call: &Step, (sp, offsets): Frame, reg: u8, bytes: u8) -> Option<Indirect> {
    let offset = offsets[reg as usize]?;
    let define = prior.iter().rev().find(|p| p.written(reg).is_some())?;
    if define.ins.word & 0xffc0_03e0 != 0x9100_03e0 // ADD Xd, SP, #imm
        || define.written(reg) != call.read(reg)
        || sp.checked_add(i64::from(define.ins.word >> 10 & 4095))? != offset
        || offset < sp || offset.checked_add(i64::from(bytes))? > 0
        || offset % i64::from(bytes.min(8)) != 0
    {
        return None;
    }
    Some(Indirect { reg, offset, bytes })
}

fn range(step: &Step, sp: i64) -> Option<(i64, i64, usize)> {
    let mem = step.ins.memory.as_ref()?;
    if mem.base != "sp" || mem.index.is_some() || mem.writeback || mem.post_index {
        return None;
    }
    let (bytes, count) = stack::layout(&step.ins)?;
    Some((sp.checked_add(mem.offset)?, bytes, count))
}

// Require the first SP access after the call to read exactly the proposed
// result in this block. A clobber or any change to the stack kills the fact.
fn reloaded(after: &[Step], call: &Step, sp: i64, slot: Indirect) -> bool {
    let Some(version) = call.written(MEM) else {
        return false;
    };
    for s in after.iter().take(8) {
        if s.ins.flow != Flow::Next || s.written(SP).is_some() || s.written(MEM).is_some() {
            return false;
        }
        if let Some(mem) = &s.ins.memory
            && mem.base == "sp"
        {
            return s.read(MEM) == Some(version)
                && matches!(s.ins.mnemonic.as_str(), "ldr" | "ldp" | "ldrb" | "ldrh")
                && range(s, sp).is_some_and(|(at, bytes, n)| {
                    at == slot.offset && bytes * n as i64 == i64::from(slot.bytes)
                });
        }
    }
    false
}

fn prepared(prior: &[Step], call: &Step, sp: i64, args: &[Indirect]) -> Option<Vec<Stored>> {
    let mut sources = Vec::new();
    if args.is_empty() {
        return Some(sources);
    }
    let mut live = args.to_vec();
    let mut version = call.read(MEM)?;
    for step in prior.iter().rev() {
        if step.ins.flow != Flow::Next || step.written(SP).is_some() {
            return None;
        }
        if let Some(next) = step.written(MEM) {
            if next != version
                || !matches!(step.ins.mnemonic.as_str(), "str" | "strb" | "strh" | "stp")
            {
                return None;
            }
            let (at, bytes, count) = range(step, sp)?;
            for lane in 0..count {
                let pos = live.iter().position(|a| {
                    a.offset == at + lane as i64 * bytes && i64::from(a.bytes) == bytes
                })?;
                let name = step.ins.operands.get(lane)?;
                if !name.starts_with('w') {
                    return None;
                }
                let r = reg(name)?;
                let source = (r, step.read(r)?);
                sources.push((live.swap_remove(pos), source));
            }
            version = step.read(MEM)?;
            if live.is_empty() {
                return Some(sources);
            }
        }
    }
    None
}

impl Buffered {
    pub(super) fn prove(
        g: &Graph,
        m: &Model<'_>,
        prior: &[Step],
        call: &Step,
        after: &[Step],
        frame: Frame,
        (open, closed): (&MethodDef, &MethodDef),
    ) -> Option<Self> {
        let variable = |id: i32| {
            m.info(id as u32)
                .is_some_and(|t| t.kind == 0x13 && !t.by_ref)
        };
        if !variable(open.return_type)
            || open.parameters.iter().any(|p| !variable(p.type_index))
            // The only accepted ordinary result shapes are X0 or X0:X1.
            // FP outputs are clobbers and retain their normal SSA handling.
            || [0, 1]
                .iter()
                .any(|&r| call.written(r).is_some_and(|id| g.uses[id as usize] != 0))
        {
            return None;
        }
        let ret = m.info(closed.return_type as u32)?;
        let size = if reference(m, ret) {
            8
        } else if matches!(ret.kind, 2..=11) {
            u8::try_from(width(m, ret)?).ok()?
        } else {
            m.pair_size(closed.return_type)?
        };
        let result = slot(prior, call, frame, closed.parameters.len() as u8 + 1, size)?;
        if !reloaded(after, call, frame.0, result) {
            return None;
        }
        let mut args = Vec::new();
        for (i, p) in closed.parameters.iter().enumerate() {
            let reg = i as u8 + 1;
            let t = m.info(p.type_index as u32)?;
            if reference(m, t) && frame.1[reg as usize].is_none() {
                continue;
            }
            if !matches!(t.kind, 8 | 9) {
                return None;
            }
            let arg = slot(prior, call, frame, reg, u8::try_from(width(m, t)?).ok()?)?;
            if args.iter().chain([&result]).any(|other| {
                arg.offset < other.offset + i64::from(other.bytes)
                    && other.offset < arg.offset + i64::from(arg.bytes)
            }) {
                return None;
            }
            args.push(arg);
        }
        let args = prepared(prior, call, frame.0, &args)?;
        Some(Self { args, result })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    // Two W stores occupy adjacent words in the opposite order to their
    // argument addresses. The result follows in X3, not in the implicit X8.
    const BODY: [u32; 10] = [
        0xd102_03ff, // sub sp,sp,#128
        0x290f_6be0, // stp w0,w26,[sp,#120]
        0xf940_2300, // ldr x0,[x24,#64]
        0xf940_0f08, // ldr x8,[x24,#24]
        0xf940_1704, // ldr x4,[x24,#40]
        0x9101_f3e1, // add x1,sp,#124
        0x9101_e3e2, // add x2,sp,#120
        0x9101_a3e3, // add x3,sp,#104
        0xd63f_0100, // blr x8
        0xf940_37e1, // ldr x1,[sp,#104]
    ];
    fn graph(words: &[u32]) -> Graph {
        let bytes = words
            .iter()
            .copied()
            .chain([0xd65f03c0])
            .flat_map(u32::to_le_bytes)
            .collect::<Vec<_>>();
        Graph::build(0x1000, &bytes, |_| 0, 0).unwrap()
    }
    fn check(words: &[u32]) -> Option<(i64, Vec<(u8, Id)>)> {
        let g = graph(words);
        let i = g
            .steps
            .iter()
            .position(|s| s.ins.flow == Flow::CallIndirect)?;
        let call = &g.steps[i];
        let frame = *stack::indirect_frames(&g).get(&call.ins.pc)?;
        let prior = &g.steps[..i];
        let result = slot(prior, call, frame, 3, 8)?;
        let a = slot(prior, call, frame, 1, 4)?;
        let b = slot(prior, call, frame, 2, 4)?;
        let sources = prepared(prior, call, frame.0, &[a, b])?;
        reloaded(&g.steps[i + 1..], call, frame.0, result).then(|| {
            (
                result.offset,
                sources
                    .into_iter()
                    .map(|(a, (_, id))| (a.reg, id))
                    .collect(),
            )
        })
    }
    #[test]
    fn stored_words_follow_argument_addresses() {
        assert_eq!(check(&BODY), Some((-24, vec![(2, 0), (1, 26)])));
        for (i, word) in [
            (1, 0x290e_6be0), // wrong pair
            (1, 0xb900_7be0), // one word
            (2, 0xf900_2300), // intervening write
            (5, 0x9101_e3e1), // both arguments alias
            (6, 0x9101_e7e2), // unaligned
        ] {
            let mut bad = BODY;
            bad[i] = word;
            assert!(check(&bad).is_none(), "{i}");
        }
    }
    #[test]
    fn result_pointer_requires_exact_reload_before_a_clobber() {
        for (i, word) in [
            (7, 0x9102_03e3), // outside frame
            (7, 0x9101_a003), // wrong base
            (9, 0xf940_33e1), // wrong offset
            (9, 0xb940_6be1), // wrong width
            (9, 0xf940_36e1), // not SP
        ] {
            let mut bad = BODY;
            bad[i] = word;
            assert!(check(&bad).is_none(), "{i}");
        }
        for word in [0xf900_37e1, 0x9400_0010, 0xd100_43ff] {
            let mut bad = BODY.to_vec();
            bad.insert(9, word);
            assert!(check(&bad).is_none());
        }
    }
}
