//! An empty value type can lose its implicit address argument to
//! optimization. In particular, a void call need not leave a receiver in
//! x0 for the next call. Verify this using only a bounded entry window.
use super::*;

/// Follow forward edges while x0 still denotes the incoming address.
/// Stop each path at an unconditional write. Unknown instructions, escaping
/// edges, loops and calls before the first overwrite defeat the proof.
fn unused_on_entry(start: u64, bytes: &[u8], terminal: impl Fn(u64) -> bool) -> bool {
    let mut pending = 1u64;
    while pending != 0 {
        let i = pending.trailing_zeros() as usize;
        pending &= pending - 1;
        let Some(raw) = bytes.get(4 * i..4 * i + 4) else {
            return false;
        };
        let Some(pc) = start.checked_add((i * 4) as u64) else {
            return false;
        };
        let ins = crate::arm64::decode(u32::from_le_bytes(raw.try_into().unwrap()), pc);
        if let Flow::Call(to) = ins.flow
            && terminal(to)
        {
            continue;
        }
        let (reads, writes) = ins.register_masks();
        if reads & bit(0) != 0 {
            return false;
        }
        match ins.flow {
            Flow::Next
                if matches!(
                    ins.mnemonic.as_str(),
                    "ldr"
                        | "ldrb"
                        | "ldrh"
                        | "ldp"
                        | "str"
                        | "strb"
                        | "strh"
                        | "stp"
                        | "adrp"
                        | "adr"
                        | "mov"
                        | "movz"
                        | "add"
                        | "sub"
                        | "cmp"
                        | "nop"
                ) =>
            {
                if writes & bit(0) != 0 {
                    continue;
                }
            }
            Flow::Conditional(to) | Flow::Jump(to) => {
                if to <= pc || to - start >= 64 * 4 || (to - start) % 4 != 0 {
                    return false;
                }
                pending |= 1 << ((to - start) / 4);
                if matches!(ins.flow, Flow::Jump(_)) {
                    continue;
                }
            }
            Flow::Return if ins.word == 0xd65f03c0 => continue, // void only
            _ => return false,
        }
        if i == 63 {
            return false;
        }
        pending |= 1 << (i + 1);
    }
    true
}

impl Writer<'_> {
    // A Boolean or a clobber from a void call cannot be a managed receiver. Only use
    // this for a private, nonvirtual member of the current class when the
    // entry value is dead on every path (including zero-argument throws).
    pub(super) fn unused_this(&self, s: &Step, id: usize) -> bool {
        let (Flow::Jump(pc) | Flow::Call(pc)) = s.ins.flow else {
            return false;
        };
        let method = &self.model.md.methods[id];
        let current = &self.model.md.methods[self.id];
        if method.flags & 0x57 != 1
            || current.flags & 16 != 0
            || method.declaring_type != current.declaring_type
            || method.generic_container != -1
            || !method.parameters.is_empty()
            || !s.read(0).is_some_and(|v| {
                self.managed_bools.contains(&self.analysis.root(v)) || self.after_void_call(s, v)
            })
            || self.model.return_mask(id) != 0
            || self.model.unique(pc) != Some(id)
            || self.model.addresses[id] != Some(pc)
        {
            return false;
        }
        let d = self.model.typedef(method.declaring_type);
        if d.generic_container != -1 || d.flags & 0x20 != 0 || d.bitfield & 1 != 0 {
            return false;
        }
        // The proof walks at most 64 entry instructions, independently
        // of the size of the rest of the (borrowed) method body.
        self.model.body(id, usize::MAX).is_ok_and(|(start, bytes)| {
            unused_on_entry(start, bytes, |target| {
                self.model
                    .helpers
                    .get(&target)
                    .is_some_and(|h| h.args == 0 && h.noreturn())
            })
        })
    }

    fn after_void_call(&self, site: &Step, x0: Id) -> bool {
        let Some(previous) = self.at.checked_sub(1).and_then(|i| self.g.steps.get(i)) else {
            return false;
        };
        let Flow::Call(target) = previous.ins.flow else {
            return false;
        };
        if previous.ins.pc.checked_add(4) != Some(site.ins.pc)
            || previous.written(0) != Some(x0)
            || self.g.index.contains_key(&site.ins.pc)
            || self.model.helpers.contains_key(&target)
        {
            return false;
        }
        let Some(method) = self.model.unique(target) else {
            return false;
        };
        let f = &self.model.md.methods[method];
        f.generic_container == -1
            && self
                .model
                .info(f.return_type as u32)
                .is_some_and(|t| t.kind == 1 && !t.by_ref)
    }

    pub(super) fn elided_receiver(&self, s: &Step, id: usize) -> Option<String> {
        let Flow::Call(target) = s.ins.flow else {
            return None;
        };
        let method = &self.model.md.methods[id];
        let def = self.model.typedef(method.declaring_type);
        if def.field_count != 0
            || def.bitfield & 3 != 1
            || def.generic_container != -1
            || method.flags & 16 != 0
            || method.generic_container != -1
            || self.model.return_mask(id) != 0
            || self.model.unique(target) != Some(id)
            || self.model.addresses[id] != Some(target)
            || !crate::specialize::register_call(self.model, method)
        {
            return None;
        }
        let (start, bytes) = self.model.body(id, 128).ok()?;
        unused_on_entry(start, bytes, |_| false).then(|| bare(&def.name))
    }
}

#[test]
fn receiver_must_be_dead_even_on_cold_paths() {
    let bytes = |words: &[u32]| {
        words
            .iter()
            .copied()
            .flat_map(u32::to_le_bytes)
            .collect::<Vec<_>>()
    };
    // cbz x8,+12 ; mov x0,x1 ; ret ; bl terminal
    let guarded = bytes(&[0xb4000068, 0xaa0103e0, 0xd65f03c0, 0x94000010]);
    assert!(unused_on_entry(0x1000, &guarded, |to| to == 0x104c));
    assert!(!unused_on_entry(0x1000, &guarded, |_| false));
    assert!(!unused_on_entry(
        0x1000,
        &bytes(&[0xaa0003e1, 0xd65f03c0]),
        |_| false
    ));
}

// Optimizers can delete the incoming X0 when a direct instance method
// never observes its receiver. A metadata guard then appears to select
// between this and a slot helper's clobber. Restore the fast edge's this
// only if the other edge is *entirely* metadata publication, the join is
// private to the call, and every callee path discards X0 before reading it.
pub(super) fn metadata_this(
    g: &mut Graph,
    m: &Model<'_>,
    caller: usize,
    facts: &crate::usage::Facts,
) {
    let Some((pos, at, value)) = dead_metadata_receiver(g, m, caller) else {
        return;
    };
    // Ask the regular guard proof to validate the entire slow arm without
    // its sole dead result. On failure put both use counts and phi back.
    let phi = g.blocks[2].phis.remove(pos);
    g.uses[value as usize] -= 1;
    if crate::guard::detect(g, m, facts, &crate::stack::Plan::default()).is_none() {
        g.blocks[2].phis.insert(pos, phi);
        g.uses[value as usize] += 1;
        return;
    }
    g.uses[phi.id as usize] = 0;
    // The old use of entry X0 at the phi becomes the new call input.
    let binding = g.steps[at].inputs.iter_mut().find(|x| x.0 == 0).unwrap();
    binding.1 = 0;
}

fn dead_metadata_receiver(g: &Graph, m: &Model<'_>, caller: usize) -> Option<(usize, usize, Id)> {
    let [head, slow, join, ..] = &g.blocks[..] else {
        return None;
    };
    if head.edges != [join.start, slow.start] || join.preds.len() != 2 || slow.edges != [join.start]
    {
        return None;
    }
    let pos = join.phis.iter().position(|p| p.reg == 0)?;
    let p = &join.phis[pos];
    let value = metadata_merge(g, p)?;
    let (at, call) = g
        .steps
        .iter()
        .enumerate()
        .skip(join.ops.start)
        .take(128)
        .find(|(_, s)| s.read(0) == Some(p.id))?;
    let Flow::Call(pc) = call.ins.flow else {
        return None;
    };
    let id = m.unique(pc)?;
    let f = &m.md.methods[id];
    let from = &m.md.methods[caller];
    let d = m.typedef(f.declaring_type);
    if from.flags & 16 != 0
        || from.declaring_type != f.declaring_type
        || from.name == ".ctor"
        || f.flags & 0xc50 != 0
        || f.impl_flags & 0x20 != 0
        || f.generic_container != -1
        || m.return_mask(id) != 0
        || m.addresses[id] != Some(pc)
        || d.generic_container != -1
        || d.flags & 0x20 != 0
        || d.bitfield & 1 != 0
    {
        return None;
    }
    let (start, bytes) = m.body(id, 128).ok()?;
    unused_on_entry(start, bytes, |_| false).then_some((pos, at, value))
}

fn metadata_merge(g: &Graph, p: &crate::graph::Phi) -> Option<Id> {
    if p.reg != 0
        || p.args.len() != 2
        || g.uses[p.id as usize] != 1
        || !p.args.contains(&(Some(0), 0))
    {
        return None;
    }
    let &(_, value) = p.args.iter().find(|x| x.0 == Some(1))?;
    if g.uses[value as usize] != 1 {
        return None;
    }
    g.steps[g.blocks[1].ops.clone()]
        .iter()
        .any(|s| matches!(s.ins.flow, Flow::Call(_)) && s.written(0) == Some(value))
        .then_some(value)
}
