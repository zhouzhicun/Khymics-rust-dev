//! Reconstruct a guarded initializer whose private arm also reloads
//! a managed value. Keep the helper and the subsequent load together.
//! On an initialized class the helper is a no-op. On a cold or reentrant
//! path the reload must observe the state after the helper returns.
use super::*;
use crate::infer::Access;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Source {
    Length(Id),
    Literal(u64),
    Static(i32, usize),
    ReadOnly(i32, usize),
}

pub(super) fn source(a: &Analysis, m: &Model<'_>, s: &Step, bytes: i64) -> Option<Source> {
    match a.access(m, s, 0, bytes)? {
        Access::Length(id) => Some(Source::Length(a.root(id))),
        Access::Static(ty, f) if f.is_static && f.width == bytes => {
            if m.info(f.ty as u32)
                .is_some_and(|t| t.attributes & 0x70 == 0x30 && !t.by_ref)
            {
                Some(Source::ReadOnly(ty, f.number))
            } else {
                Some(Source::Static(ty, f.number))
            }
        }
        _ => None,
    }
}

// The entry guard dominates both reads. Identity comes from the
// published metadata slot, not from equality of the rendered strings.
pub(super) fn literal(g: &Graph, f: &Facts, s: &Step) -> Option<Source> {
    let (value, base, 0) = pointer(s)? else {
        return None;
    };
    let va = *f.literal_slots.get(&base)?;
    if !f.fixed_slot_addresses.contains(&base)
        || f.derefs.get(&value)? != f.slots.get(&base)?
        || !f.slots[&base].starts_with('"')
    {
        return None;
    }
    let init = g.blocks.get(1)?;
    g.steps[init.ops.clone()]
        .iter()
        .any(|step| {
            matches!(step.ins.flow, Flow::Call(_))
                && step.read(0).and_then(|id| f.literal_slots.get(&id)) == Some(&va)
        })
        .then_some(Source::Literal(va))
}

fn load(s: &Step) -> Option<(Id, Id, i64)> {
    let mem = s.ins.memory.as_ref()?;
    let [(r, out)] = *s.outputs.as_slice() else {
        return None;
    };
    if !matches!(
        s.ins.mnemonic.as_str(),
        "ldr" | "ldur" | "ldrb" | "ldurb" | "ldrh" | "ldurh"
    ) || mem.writeback
        || mem.post_index
        || mem.index.is_some()
        || r == MEM
        || !mem.base.starts_with('x')
    {
        return None;
    }
    Some((out, s.read(reg(&mem.base)?)?, mem.offset))
}

// Bound discovery to the unique incoming chain. The equality of the SSA
// memory version is necessary but does not by itself exclude a fence.
fn earlier(g: &Graph, mut block: usize, mut fast: Id, requires_nonzero: bool) -> Option<&Step> {
    let mut nonzero = !requires_nonzero;
    let mut budget = 64usize;
    loop {
        let b = &g.blocks[block];
        for i in b.ops.clone().rev() {
            budget = budget.checked_sub(1)?;
            let s = &g.steps[i];
            if s.outputs.iter().any(|&(_, id)| id == fast) {
                // Clang can put a copy of the original value into
                // the phi register just before the branch.
                if !requires_nonzero && s.ins.word & 0xffe0_ffe0 == 0xaa00_03e0 {
                    fast = s.read(((s.ins.word >> 16) & 31) as u8)?;
                    continue;
                }
                return nonzero.then_some(s);
            }
            if !matches!(
                s.ins.flow,
                Flow::Next | Flow::Conditional(_) | Flow::Jump(_)
            ) || s.written(MEM).is_some()
                || s.ins.op == Op::Opaque
                || s.read(MEM).is_some()
                    && !matches!(
                        s.ins.mnemonic.as_str(),
                        "ldr" | "ldur" | "ldrb" | "ldurb" | "ldrh" | "ldurh" | "ldp"
                    )
            {
                return None;
            }
        }
        let &[p] = b.preds.as_slice() else {
            return None;
        };
        if p >= block || g.blocks[p].ops.is_empty() {
            return None;
        }
        let end = &g.steps[g.blocks[p].ops.end - 1];
        if let Flow::Conditional(target) = end.ins.flow
            && let Some(src) = end.ins.operands.first().filter(|r| r.starts_with('x'))
            && end.read(reg(src)?) == Some(fast)
            && matches!(
                (end.ins.mnemonic.as_str(), target == b.start),
                ("cbz", false) | ("cbnz", true)
            )
        {
            nonzero = true;
        }
        block = p;
    }
}

impl Addresses {
    pub(super) fn reload(
        &self,
        g: &Graph,
        i: usize,
        slot: Slot,
        ops: &[Step],
        classify: &impl Fn(&Step, i64) -> Option<Source>,
    ) -> Option<()> {
        let [call, rest @ ..] = ops else { return None };
        let arm = &g.blocks[i + 1];
        let join = &g.blocks[i + 2];
        // A reload can also carry its class pointer to the next guard.
        // Only ignore an already retired class merge from this exact slot.
        let mut phis = join.phis.iter().filter(|p| p.reg != MEM);
        let first = phis.next()?;
        let (phi, companion) = if let Some(second) = phis.next() {
            let (klass, value) = if self.classes.contains_key(&first.id) {
                (first, second)
            } else {
                (second, first)
            };
            if !self.retired(g, klass.id)
                || self.classes.get(&klass.id) != Some(&slot)
                || klass.args.len() != 2
            {
                return None;
            }
            let arg = |b| klass.args.iter().find(|a| a.0 == Some(b)).map(|a| a.1);
            let pair = (arg(i)?, arg(i + 1)?);
            if self.classes.get(&pair.0) != Some(&slot) || self.classes.get(&pair.1) != Some(&slot)
            {
                return None;
            }
            (value, Some(pair))
        } else {
            (first, None)
        };
        if phis.next().is_some() || join.preds.len() != 2 || phi.args.len() != 2 {
            return None;
        }
        let input = |b| phi.args.iter().find(|a| a.0 == Some(b)).map(|a| a.1);
        let fast = input(i)?;
        let slow = input(i + 1)?;
        let (reads, check) = match arm.edges.as_slice() {
            [target] if *target == join.start => (rest, false),
            [other, target] if *other != join.start && *target == join.start => {
                let (test, reads) = rest.split_last()?;
                let name = test.ins.operands.first()?;
                if test.ins.flow != Flow::Conditional(*other)
                    || test.ins.mnemonic != "cbz"
                    || !name.starts_with('x')
                    || test.read(reg(name)?) != Some(slow)
                {
                    return None;
                }
                (reads, true)
            }
            _ => return None,
        };
        let (after, prefix) = reads.split_last()?;
        let (out, base, offset) = load(after)?;
        if out != slow
            || g.uses[out as usize] != 1 + u32::from(check)
            || after.read(MEM)? != call.written(MEM)?
        {
            return None;
        }
        let before = earlier(g, i, fast, check)?;
        let (_, prior, old_offset) = load(before)?;
        let (bytes, 1) = crate::stack::layout(&after.ins)? else {
            return None;
        };
        if old_offset != offset
            || before.ins.mnemonic != after.ins.mnemonic
            || before.ins.operands.first()?.as_bytes().first()
                != after.ins.operands.first()?.as_bytes().first()
            || before.read(MEM)? != call.read(MEM)?
        {
            return None;
        }
        let key = classify(after, bytes)?;
        if classify(before, bytes) != Some(key)
            || companion.is_some() && !matches!(key, Source::ReadOnly(..))
        {
            return None;
        }
        match (key, prefix) {
            (Source::Length(_) | Source::Literal(_), []) if !check && prior == base => Some(()),
            (Source::Static(..) | Source::ReadOnly(..), [meta, storage]) => {
                let (class, _, _) = pointer(meta)?;
                let (area, parent, off) = pointer(storage)?;
                // A previous diamond can merge the class and its static
                // area together. The area then has no single SSA parent.
                // Its incoming slots must agree and all uses must be
                // accounted for before collapsing a second guard.
                if !matches!(slot.location, Location::Fixed(_))
                    || self.area_slot(prior) != Some(slot)
                    || self.joined_storage.contains_key(&prior) && !self.retired(g, prior)
                    || self.classes.get(&class) != Some(&slot)
                    || parent != class
                    || self.statics != Some(off)
                    || area != base
                    || companion.is_some_and(|(prev, next)| {
                        self.storage.get(&prior) != Some(&prev) || next != class
                    })
                    || g.uses[class as usize] != 1 + u32::from(companion.is_some())
                    || g.uses[area as usize] != 1
                    || !self.retired(g, area)
                    || !self.retired(g, class)
                {
                    return None;
                }
                Some(())
            }
            _ => None,
        }
    }
}
