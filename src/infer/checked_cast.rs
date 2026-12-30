//! A checked class cast is an edge fact. Keep the original checks and
//! failure path, and narrow only the receiver of proven virtual calls.
use super::*;
use crate::graph::MEM;

struct Cast {
    receiver: Id,
    class: Id,
    expected: Id,
    ty: i32,
    memory: Id,
    exact: bool,
    success: usize,
}

fn output(s: &Step) -> Option<Id> {
    s.written(reg(s.ins.operands.first()?)?)
}

// Both depth reads must name the same field. The class layout varies
// across Unity releases even within a single metadata version.
fn hierarchy(version: u32, first: &[Step], second: &[Step], mem: Id) -> Option<Id> {
    let [.., actual, required, compare, branch] = first else {
        return None;
    };
    let [table, add, entry, check, ..] = second else {
        return None;
    };
    let depth = actual.ins.memory.as_ref()?.offset;
    // Offsets from the arm64 Il2CppClass profiles. Accept either known
    // layout for versions 29 and 31 only when both actual loads agree.
    let known = matches!(
        (version, depth),
        (24, 296) | (27, 300) | (29 | 31, 300 | 304) | (39, 304)
    );
    if !known
        || actual.ins.word >> 22 != 0x3940_0000 >> 22
        || required.ins.word >> 22 != 0x3940_0000 >> 22
        || required.ins.memory.as_ref()?.offset != depth
        || compare.ins.word & 0xffe0_fc1f != 0x6b00_001f
        || op_id(compare, 0)? != output(actual)?
        || op_id(compare, 1)? != output(required)?
        || branch.ins.mnemonic != "b.lo"
        || table.ins.word & 0xffff_fc00 != 0xf940_6400 // typeHierarchy, +200
        || add.ins.word & 0xffe0_fc00 != 0x8b00_0c00 // LSL #3
        || op_id(add, 1)? != output(table)?
        || op_id(add, 2)? != output(required)?
        || entry.ins.word & 0xffff_fc00 != 0xf85f_8000 // LDUR X, [base, #-8]
        || entry.read(reg(&entry.ins.memory.as_ref()?.base)?)? != output(add)?
        || op_id(check, 0)? != output(entry)?
        || [actual, required, table, entry].iter().any(|s| s.read(MEM) != Some(mem))
    {
        return None;
    }
    let base = |s: &Step| s.read(reg(&s.ins.memory.as_ref()?.base)?);
    let class = base(actual)?;
    (base(required)? == op_id(check, 1)? && base(table)? == class).then_some(class)
}

impl Analysis {
    fn checked_cast(&self, g: &Graph, m: &Model<'_>, b: usize) -> Option<Cast> {
        let block = &g.blocks[b];
        let [fail, yes] = block.edges[..] else {
            return None;
        };
        let ops = &g.steps[block.ops.clone()];
        let [.., cmp, br] = ops else { return None };
        if br.ins.mnemonic != "b.ne" || cmp.ins.word & 0xffe0_fc1f != 0xeb00_001f {
            return None;
        }
        let success = *g.index.get(&yes)?;
        let bad = &g.blocks[*g.index.get(&fail)?];
        let raise = g.steps.get(bad.ops.clone())?.last()?;
        let Flow::Call(pc) = raise.ins.flow else {
            return None;
        };
        let h = m.helpers.get(&pc)?;
        if h.name != "il2cpp_codegen_raise_invalid_cast_exception"
            || h.args != 2
            || !h.noreturn()
            || !bad.edges.is_empty()
            || fail == yes
            || success == 0
            || g.blocks[success].preds != [b]
        {
            return None;
        }
        let expected = op_id(cmp, 1)?;
        if raise.read(1)? != expected {
            return None;
        }
        let ty = self.class(expected)?;
        let info = m.info(ty as u32)?;
        let d = m.md.types.get(info.definition? as usize)?;
        if info.kind != 0x12
            || info.by_ref
            || d.generic_container != -1
            || d.declaring_type != -1
            || d.flags & 0x20 != 0
            || d.bitfield & 1 != 0
        {
            return None;
        }
        let receiver = self.root(raise.read(0)?);
        let exact = self
            .loads
            .get(&op_id(cmp, 0)?)
            .is_some_and(|a| a.root == receiver && a.index.is_none() && a.offset == 0);
        let (prior, class) = if exact {
            (ops, op_id(cmp, 0)?)
        } else {
            let [head] = block.preds[..] else { return None };
            let pre = &g.blocks[head];
            if pre.edges != [fail, block.start] || ops.len() != 5 || b == 0 {
                return None;
            }
            let prior = &g.steps[pre.ops.clone()];
            let class = hierarchy(m.md.version, prior, ops, ops[0].read(MEM)?)?;
            (prior, class)
        };
        let load = prior
            .iter()
            .rev()
            .take(12)
            .find(|s| output(s) == Some(class))?;
        let memory = load.read(MEM)?;
        if load.ins.word & 0xffff_fc00 != 0xf940_0000
            || self.root(load.read(reg(&load.ins.memory.as_ref()?.base)?)?) != receiver
            || (!exact && ops[0].read(MEM)? != memory)
        {
            return None;
        }
        Some(Cast {
            receiver,
            class,
            expected,
            ty,
            memory,
            exact,
            success,
        })
    }
}

// Reject the fact if the entry can still reach the call without taking
// the unique success edge. The graph only contains reachable blocks.
fn bypass(g: &Graph, success: usize) -> Vec<bool> {
    let mut seen = vec![false; g.blocks.len()];
    let mut todo = vec![0];
    seen[0] = true;
    while let Some(b) = todo.pop() {
        for pc in &g.blocks[b].edges {
            if let Some(&next) = g.index.get(pc)
                && next != success
                && !seen[next]
            {
                seen[next] = true;
                todo.push(next);
            }
        }
    }
    seen
}

impl Analysis {
    pub(super) fn bind_checked_virtuals(&mut self, g: &Graph, m: &Model<'_>) {
        let Some(layout) = layout(m.md.version) else {
            return;
        };
        if !g
            .steps
            .iter()
            .any(|s| s.ins.flow == Flow::CallIndirect && !self.calls.contains_key(&s.ins.pc))
        {
            return;
        }
        let mut guards = HashMap::new();
        for i in 0..g.blocks.len() {
            if let Some(cast) = self.checked_cast(g, m, i) {
                // A second cast of this receiver could describe a different
                // type. Avoid choosing a type by block or iteration order.
                guards
                    .entry(cast.receiver)
                    .and_modify(|v| *v = None)
                    .or_insert(Some((cast, std::cell::OnceCell::new())));
            }
        }
        if guards.is_empty() {
            return;
        }
        // Build at most 16 reachability bitmaps per method, lazily and
        // only for matching slot pairs. Further casts stay unbound.
        let mut budget = 16;
        for (b, block) in g.blocks.iter().enumerate() {
            for i in block.ops.clone() {
                let s = &g.steps[i];
                if s.ins.flow != Flow::CallIndirect
                    || s.ins.mnemonic != "blr"
                    || self.calls.contains_key(&s.ins.pc)
                {
                    continue;
                }
                let Some((cast, excluded)) = s
                    .read(0)
                    .and_then(|id| guards.get(&self.root(id)))
                    .and_then(Option::as_ref)
                else {
                    continue;
                };
                let Some(target) = op_id(s, 0) else { continue };
                let Some(&a) = self.loads.get(&target) else {
                    continue;
                };
                let Some(off) = a.offset.checked_sub(layout.vtable) else {
                    continue;
                };
                let Ok(slot) = u32::try_from(off / 16) else {
                    continue;
                };
                if a.index.is_some() || off < 0 || off % 16 != 0 {
                    continue;
                }
                let Some(mid) = abstract_slots::declaration(m, cast.ty, slot) else {
                    continue;
                };
                let method = &m.md.methods[mid];
                let mask = m.param_mask(method);
                let hidden = (mask & 255).count_ones() as u8;
                if method.flags & 0x57 != 0x46
                    || hidden >= 8
                    || (mask & 255) != (1u128 << hidden) - 1
                    || s.inputs
                        .iter()
                        .fold(0u128, |bits, &(r, _)| bits | crate::graph::bit(r))
                        & mask
                        != mask
                    || m.return_mask(mid) & 1 == 0
                        && s.written(0).is_some_and(|id| g.uses[id as usize] != 0)
                {
                    continue;
                }
                let Some(info) = s.read(hidden) else { continue };
                let prior = &g.steps[block.ops.start.max(i.saturating_sub(24))..i];
                let private = |id| abstract_slots::private_read(prior, s, id, || None);
                let same = a.root == cast.class || (cast.exact && a.root == cast.expected);
                let reload = self.loads.get(&a.root).is_some_and(|base| {
                    base.offset == 0
                        && base.index.is_none()
                        && base.root == cast.receiver
                        && private(a.root)
                });
                if !(reload || same && s.read(MEM) == Some(cast.memory))
                    || !private(target)
                    || !private(info)
                {
                    continue;
                }
                if excluded.get().is_none() {
                    if budget == 0 {
                        continue;
                    }
                    budget -= 1;
                }
                if !excluded.get_or_init(|| bypass(g, cast.success))[b]
                    && self.confirm_pair(s, a, hidden)
                {
                    self.calls.insert(s.ins.pc, mid);
                    self.checked_receivers.insert(s.ins.pc, cast.ty);
                }
            }
        }
    }
}
