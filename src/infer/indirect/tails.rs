//! A BR alone says nothing about the target ABI. Resolve only terminal
//! dispatches with intact caller state and an independently identified
//! slot pair or delegate trampoline. No speculative target becomes an edge.
use super::*;
mod current;
mod joined;
use crate::{
    graph::{MEM, bit},
    metadata::MethodDef,
    stack::{Action, Plan},
};
use std::collections::HashSet;

fn restore(s: &Step, plan: &Plan) -> bool {
    if !matches!(s.ins.mnemonic.as_str(), "ldr" | "ldp")
        || !s
            .ins
            .memory
            .as_ref()
            .is_some_and(|m| m.base == "sp" && m.index.is_none())
        || plan.get(&s.ins.pc).is_none()
    {
        return false;
    }
    let Some((8, count)) = stack::layout(&s.ins) else {
        return false;
    };
    (0..count).all(|i| {
        s.ins
            .operands
            .get(i)
            .and_then(|r| reg(r))
            .is_some_and(|r| (19..=30).contains(&r) || (40..=47).contains(&r))
            && plan.action(s.ins.pc, i) == Action::Drop
    })
}

fn caller_restored(s: &Step, prior: &[Step], plan: &Plan) -> bool {
    // Plan only retires an LR restore after establishing balanced SP,
    // same entry save, disjoint byte ranges and a restore on every exit.
    if s.read(30) == Some(30) {
        return s.read(SP) == Some(Id::from(SP));
    }
    prior
        .iter()
        .rev()
        .any(|p| p.written(30).is_some_and(|id| Some(id) == s.read(30)) && restore(p, plan))
}

// A terminal BR forwards control, not necessarily a result. An ordinary
// virtual call can supply a scalar that its void caller never observes.
// Keep the receiver, hidden MethodInfo and argument checks unchanged. No
// such rule for byrefs, X8, composite returns, or special-name accessors.
fn result_compatible(
    caller: crate::native::TypeInfo,
    callee: crate::native::TypeInfo,
    expected: u128,
    actual: u128,
    flags: u16,
) -> bool {
    if caller.by_ref || callee.by_ref {
        return false;
    }
    if caller.kind == callee.kind && caller.data == callee.data && expected == actual {
        return true;
    }
    caller.kind == 1
        && expected == 0
        && flags & 0x857 == 0x46
        && match callee.kind {
            12 | 13 => actual == bit(crate::graph::V0),
            2..=11 | 14 | 0x12 | 0x1c | 0x1d => actual == bit(0),
            _ => false,
        }
}

fn signature(
    m: &Model<'_>,
    caller: usize,
    callee: &MethodDef,
    s: &Step,
    available: impl Fn(Id) -> bool,
) -> bool {
    let from = &m.md.methods[caller];
    let Some((a, b)) = m
        .info(from.return_type as u32)
        .zip(m.info(callee.return_type as u32))
    else {
        return false;
    };
    if !result_compatible(
        a,
        b,
        m.result_mask(from),
        m.result_mask(callee),
        callee.flags,
    ) || !register_call(m, callee)
    {
        return false;
    }
    let mask = m.param_mask(callee);
    let supplied = s.inputs.iter().fold(0u128, |all, &(r, _)| all | bit(r));
    mask & !supplied == 0
        && !s
            .inputs
            .iter()
            .any(|&(r, id)| mask & bit(r) != 0 && !available(id))
}

// Require the receiver's vtable pair in this block, read at the same
// memory version as the exit. In particular never merge a stale MethodInfo
// after an intervening write or a call that could replace the target.
fn paired(a: &Analysis, g: &Graph, prior: &[Step], s: &Step, (target, hidden): (Id, Id)) -> bool {
    // The compiler may load MethodInfo into a scratch register before
    // moving it into the hidden argument. Require one private full-width
    // move in this block and check the original load's memory version.
    let Some(source) = a.pointer_source(prior, hidden) else {
        return false;
    };
    if source != hidden && g.uses[hidden as usize] != 1 {
        return false;
    }
    let Some(mem) = s.read(MEM) else { return false };
    [target, source].into_iter().all(|id| {
        g.uses[id as usize] == 1
            && prior.iter().rev().any(|p| {
                p.ins.op == Op::Load
                    && p.read(MEM) == Some(mem)
                    && p.ins
                        .memory
                        .as_ref()
                        .is_some_and(|q| !q.writeback && !q.post_index && q.index.is_none())
                    && p.outputs.iter().any(|&(_, v)| v == id)
            })
    })
}

impl Analysis {
    // The speculative argument bank includes clobbers, e.g. V1..V3
    // after a function with no known HFA result. A phi cannot turn such
    // a value into a proven argument simply by adding a defined edge.
    pub(super) fn unavailable(&self, g: &Graph, m: &Model<'_>, caller: usize) -> HashSet<Id> {
        let incoming = m.param_mask(&m.md.methods[caller]);
        let mut unknown: HashSet<Id> = (0..MEM)
            .filter(|&r| incoming & bit(r) == 0)
            .map(Id::from)
            .collect();
        for step in &g.steps {
            let result = match step.ins.flow {
                Flow::Call(_) | Flow::CallIndirect => {
                    let pc = step.ins.pc;
                    if let Some((method, _)) = self.specialized.get(&pc) {
                        self.special_result(m, pc, method)
                    } else if let Some(&method) = self.calls.get(&pc) {
                        m.return_mask(method)
                    } else if let Flow::Call(addr) = step.ins.flow {
                        if let Some(h) = m.helpers.get(&addr) {
                            h.result()
                        } else {
                            m.unique(addr).map_or(0, |id| m.return_mask(id))
                        }
                    } else {
                        0
                    }
                }
                _ if step.ins.mnemonic == ".word" => 0,
                _ => continue,
            };
            for &(r, id) in &step.outputs {
                if r < MEM && result & bit(r) == 0 && g.uses[id as usize] != 0 {
                    unknown.insert(id);
                }
            }
        }
        let mut users = HashMap::<Id, Vec<Id>>::new();
        let mut work = Vec::new();
        for p in g
            .blocks
            .iter()
            .flat_map(|b| &b.phis)
            .filter(|p| p.reg < MEM)
        {
            for &(_, arg) in &p.args {
                let origin = self.root(arg);
                if unknown.contains(&origin) {
                    work.push(p.id);
                    break;
                }
                users.entry(origin).or_default().push(p.id);
            }
        }
        while let Some(id) = work.pop() {
            if unknown.insert(id)
                && let Some(mut next) = users.remove(&id)
            {
                work.append(&mut next)
            }
        }
        unknown
    }

    pub(super) fn bind_tails(
        &mut self,
        g: &Graph,
        m: &Model<'_>,
        f: &Facts,
        interfaces: &HashMap<Id, Interface>,
        caller: usize,
        mut generics: HashMap<u64, generic::Tail>,
    ) {
        let stack = std::cell::OnceCell::new();
        let unknown = std::cell::OnceCell::new();
        for (bi, b) in g.blocks.iter().enumerate() {
            let i = b.ops.end - 1;
            let s = &g.steps[i];
            if s.ins.flow != Flow::JumpIndirect
                || !b.edges.is_empty()
                || b.switch.is_some()
                || s.ins.mnemonic != "br"
                || !s
                    .ins
                    .operands
                    .first()
                    .and_then(|r| reg(r))
                    .is_some_and(|r| (1..30).contains(&r))
                || s.read(MEM).is_none()
            {
                continue;
            }
            let prior = &g.steps[b.ops.start.max(i.saturating_sub(32))..i];
            let plan = stack.get_or_init(|| {
                Plan::build(
                    g,
                    |pc| {
                        if m.helpers.contains_key(&pc) || f.init.contains(&pc) {
                            Some(0)
                        } else {
                            m.outgoing_stack(pc)
                        }
                    },
                    Some((m, self)),
                )
            });
            if !caller_restored(s, prior, plan) {
                continue;
            }
            if self.bind_open_tail(g, m, caller, b, i) {
                self.tail_restores
                    .extend(prior.iter().filter(|p| restore(p, plan)).map(|p| p.ins.pc));
                continue;
            }
            let pc = s.ins.pc;
            let unavailable = unknown.get_or_init(|| {
                self.shared_pair = g
                    .blocks
                    .first()
                    .and_then(|b| crate::layout::shared_reference_pair(m, caller, b.start))
                    .map(Box::new);
                self.unavailable(g, m, caller)
            });
            if let Some(tail) = generics.remove(&pc) {
                if signature(m, caller, &tail.signature, s, |id| {
                    !unavailable.contains(&self.root(id))
                }) {
                    self.calls.insert(pc, tail.method);
                    self.specialized.insert(pc, (tail.signature, tail.suffix));
                    self.tail_restores
                        .extend(prior.iter().filter(|p| restore(p, plan)).map(|p| p.ins.pc));
                }
                continue;
            }
            if let Some((mid, sig, rx, ids)) = self.delegate_at(m, prior, s) {
                if !signature(m, caller, &sig, s, |id| {
                    !unavailable.contains(&self.root(id))
                }) || !ids.iter().all(|&id| g.uses[id as usize] == 1)
                    || !generic::private_target(s, (m.param_mask(&sig) & 255).count_ones() as u8)
                {
                    continue;
                }
                self.calls.insert(pc, mid);
                self.specialized.insert(pc, (sig, String::new()));
                self.delegate_receivers.insert(pc, rx);
                self.delegate_inputs.insert(pc, ids);
                continue;
            }
            if let Some((mid, sig, join)) = self.joined_delegate(g, m, caller, b, unavailable, plan)
            {
                self.calls.insert(pc, mid);
                self.specialized.insert(pc, (sig, String::new()));
                self.delegate_joins.push(join);
                self.tail_restores
                    .extend(prior.iter().filter(|s| restore(s, plan)).map(|s| s.ins.pc));
                continue;
            }
            if b.preds.len() == 2
                && b.ops.len() <= 33
                && let Some(join) = self.branch_dispatch(g, m, b, s, unavailable)
                && prior.iter().all(|p| {
                    restore(p, plan)
                        || p.ins.word & 0xffe0_ffff == 0xaa00_03e0
                        || p.ins.word & 0xffc0_0000 == 0xf940_0000
                            && p.outputs.iter().any(|(_, id)| join.private.contains(id))
                })
                && m.return_mask(caller) == 0
                && m.return_mask(join.methods[0]) == 0
            {
                self.virtual_joins.insert(pc, join);
                self.tail_restores
                    .extend(prior.iter().filter(|p| restore(p, plan)).map(|p| p.ins.pc));
                continue;
            }
            // The high word is available only for the two forwarding
            // rules below, which also check the projected field types.
            let split = self.shared_pair.is_some();
            let available = |id: Id| (split && id == 2) || !unavailable.contains(&id);
            if let Some((mid, receiver)) = self.equality_tail(g, m, b, s, caller) {
                if self
                    .dispatch_reads
                    .get(&pc)
                    .is_some_and(|&ids| paired(self, g, prior, s, ids))
                    && signature(m, caller, &m.md.methods[mid], s, |id| {
                        available(self.root(id))
                    })
                {
                    self.calls.insert(pc, mid);
                    self.equality_tails.push((pc, receiver));
                    self.tail_restores
                        .extend(prior.iter().filter(|p| restore(p, plan)).map(|p| p.ins.pc));
                    continue;
                }
                self.dispatch_reads.remove(&pc);
            }
            if let Some(mid) = self.current_tail(g, m, prior, s, caller) {
                if self
                    .dispatch_reads
                    .get(&pc)
                    .is_some_and(|&ids| paired(self, g, prior, s, ids))
                    && (0..=m.md.methods[mid].parameters.len())
                        .all(|n| s.read(n as u8).is_some_and(|v| available(self.root(v))))
                {
                    self.calls.insert(pc, mid);
                    self.current_tails.push(pc);
                    self.tail_restores
                        .extend(prior.iter().filter(|p| restore(p, plan)).map(|p| p.ins.pc));
                    continue;
                }
                self.dispatch_reads.remove(&pc);
            }
            let Some(mid) = self
                .dispatch(m, s, f, interfaces)
                .or_else(|| self.joined_class(g, m, b, i))
                .or_else(|| self.checked_tail(g, m, s, bi))
            else {
                continue;
            };
            let sig = self
                .specialized
                .get(&pc)
                .map_or(&m.md.methods[mid], |v| &v.0);
            if !self
                .dispatch_reads
                .get(&pc)
                .is_some_and(|&ids| paired(self, g, prior, s, ids))
                || !signature(m, caller, sig, s, |id| {
                    !unavailable.contains(&self.root(id))
                })
            {
                self.dispatch_reads.remove(&pc);
                self.specialized.remove(&pc);
                self.checked_receivers.remove(&pc);
                continue;
            }
            self.calls.insert(pc, mid);
            self.tail_restores
                .extend(prior.iter().filter(|p| restore(p, plan)).map(|p| p.ins.pc));
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::native::TypeInfo;
    #[test]
    fn void_caller_can_discard_only_a_proven_register_result() {
        let ty = |kind| TypeInfo {
            kind,
            attributes: 0,
            by_ref: false,
            definition: None,
            data: 0,
        };
        let compatible = |t, mask, flags| result_compatible(ty(1), t, 0, mask, flags);
        assert!(compatible(ty(2), 1, 0x146));
        assert!(compatible(ty(12), bit(crate::graph::V0), 0x46));
        assert!(!compatible(ty(12), 1, 0x46));
        assert!(!compatible(ty(2), 1, 0x846));
        assert!(!compatible(ty(2), 1, 0x56));
        assert!(!compatible(
            TypeInfo {
                by_ref: true,
                ..ty(2)
            },
            1,
            0x46
        ));
        assert!(!compatible(ty(17), 1, 0x46));
        assert!(!compatible(ty(17), 3, 0x46));
        assert!(!result_compatible(ty(8), ty(2), 1, 1, 0x46));
        assert!(!result_compatible(ty(8), ty(1), 1, 0, 0x46));
        assert!(result_compatible(ty(8), ty(8), 1, 1, 0x06));
    }
}
