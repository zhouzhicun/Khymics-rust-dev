//! Preserve a dispatch that joins after selecting the virtual method.
//! Follow the target, hidden MethodInfo, receiver and memory together on
//! each CFG edge. Propagate a selector only when the targets differ.
use super::*;
use crate::graph::{Block, MEM, bit};
use std::collections::{HashMap, HashSet};

#[derive(Clone, Copy)]
enum Hidden {
    Value(Id),
    // The hidden argument was read from a merged class pointer.
    Field(Id, i64),
}

#[derive(Clone, Copy)]
struct Path {
    target: Id,
    info: Hidden,
    receiver: Id,
    memory: Id,
}

// The budget also bounds nested diamonds. A shared predecessor or cycle
// cannot participate twice in this proof.
#[derive(Default)]
struct Proof {
    blocks: HashSet<usize>,
    words: HashSet<usize>,
    private: HashSet<Id>,
    uses: HashMap<Id, u32>,
}

impl Proof {
    fn consume(&mut self, id: Id) {
        *self.uses.entry(id).or_default() += 1;
    }

    fn project(&mut self, b: &Block, pred: usize, id: Id) -> Option<Id> {
        let value = joined::incoming(b, id, pred)?;
        if value != id {
            self.private.insert(id);
            self.consume(value);
        }
        Some(value)
    }

    fn incoming(&mut self, b: &Block, pred: usize, p: Path) -> Option<Path> {
        Some(Path {
            target: self.project(b, pred, p.target)?,
            info: match p.info {
                Hidden::Value(v) => Hidden::Value(self.project(b, pred, v)?),
                Hidden::Field(v, d) => Hidden::Field(self.project(b, pred, v)?, d),
            },
            receiver: joined::incoming(b, p.receiver, pred)?,
            memory: joined::incoming(b, p.memory, pred)?,
        })
    }

    // Only LDR Xn or non-updating LDP Xn,Xm with the precise displacement.
    // In particular an LDP consumes its class pointer once, not twice.
    fn load(&mut self, g: &Graph, b: &Block, id: Id, mem: Id) -> Option<(Id, i64)> {
        for i in b.ops.clone().rev().take(32) {
            let s = &g.steps[i];
            let w = s.ins.word;
            let base = ((w >> 5) & 31) as u8;
            let dest = (w & 31) as u8;
            if base == 31 || s.read(MEM) != Some(mem) {
                continue;
            }
            let delta = match w & 0xffc0_0000 {
                0xf940_0000 if s.written(dest) == Some(id) => i64::from(w >> 10 & 4095) * 8,
                0xa940_0000 => {
                    let other = ((w >> 10) & 31) as u8;
                    if dest == other || dest == 31 || other == 31 {
                        continue;
                    }
                    let off = i64::from((w << 10) as i32 >> 25) * 8;
                    if s.written(dest) == Some(id) {
                        off
                    } else if s.written(other) == Some(id) {
                        off + 8
                    } else {
                        continue;
                    }
                }
                _ => continue,
            };
            let root = s.read(base)?;
            self.private.insert(id);
            if self.words.insert(i) {
                self.consume(root)
            }
            return Some((root, delta));
        }
        None
    }

    fn exclusive(&self, g: &Graph) -> bool {
        self.private
            .iter()
            .all(|v| self.uses.get(v) == g.uses.get(*v as usize))
            && self.words.iter().all(|&i| {
                g.steps[i]
                    .outputs
                    .iter()
                    .all(|(_, v)| self.private.contains(v))
            })
    }
}

struct Site<'a, 'b> {
    g: &'a Graph,
    a: &'a Analysis,
    m: &'a Model<'b>,
    ty: i32,
}

impl Site<'_, '_> {
    fn method(&self, off: i64) -> Option<usize> {
        let delta = u32::try_from(off.checked_sub(layout(self.m.md.version)?.vtable)?).ok()?;
        if !delta.is_multiple_of(16) {
            return None;
        }
        let mid = Analysis::virtual_at_offset(self.m, self.ty, off)
            .or_else(|| abstract_slots::declaration(self.m, self.ty, delta / 16))?;
        let f = &self.m.md.methods[mid];
        let owner = self.m.md.types.get(f.declaring_type as usize)?;
        if f.flags & 0x57 != 0x46
            || f.generic_container != -1
            || u32::from(f.slot) != delta / 16
            || owner.flags & 0x27 != 1
            || owner.generic_container != -1
            || owner.declaring_type != -1
            || !register_call(self.m, f)
        {
            return None;
        }
        Some(mid)
    }

    fn leaf(&self, proof: &mut Proof, index: usize, p: Path, inner: bool) -> Option<usize> {
        let b = &self.g.blocks[index];
        let (class, offset) = proof.load(self.g, b, p.target, p.memory)?;
        let Hidden::Field(hidden, info) = p.info else {
            return None;
        };
        if class != hidden || offset + 8 != info {
            return None;
        }
        let rx = self.a.root(p.receiver);
        let actual = self.m.info(self.a.ty(rx)? as u32)?;
        if actual.by_ref
            || actual.kind != 0x12
            || actual.definition != self.m.info(self.ty as u32)?.definition
        {
            return None;
        }
        let mut owner = index;
        let (object, zero) = if let Some(addr) = proof.load(self.g, b, class, p.memory) {
            addr
        } else {
            // Both arms may read different pairs from a single header
            // evaluated immediately before the fork.
            let [parent] = b.preds[..] else { return None };
            owner = parent;
            proof.load(self.g, &self.g.blocks[parent], class, p.memory)?
        };
        if zero != 0 || self.a.root(object) != rx {
            return None;
        }
        if !self.a.checked_receiver(self.g, owner, rx) {
            // Without a proven null check the header read can throw. Do
            // not remove it ahead of another observable memory access.
            let start = proof
                .words
                .iter()
                .copied()
                .find(|&n| self.g.steps[n].outputs.iter().any(|(_, v)| *v == class))?;
            let block = &self.g.blocks[owner];
            if inner
                || owner != index
                || (start + 1..block.ops.end).any(|j| {
                    let s = &self.g.steps[j];
                    !proof.words.contains(&j) && (s.read(MEM).is_some() || s.written(MEM).is_some())
                })
            {
                return None;
            }
        }
        self.method(offset)
    }

    fn walk(&self, proof: &mut Proof, index: usize, mut p: Path, inner: bool) -> Option<usize> {
        if proof.blocks.len() >= 16 || !proof.blocks.insert(index) {
            return None;
        }
        let b = &self.g.blocks[index];
        if let Hidden::Value(id) = p.info
            && let Some((base, off)) = proof.load(self.g, b, id, p.memory)
        {
            p.info = Hidden::Field(base, off);
        }
        if !b.phis.iter().any(|phi| phi.id == p.target) {
            return self.leaf(proof, index, p, inner);
        }
        // A second level must agree on a single slot. Only the outer
        // join is allowed to choose between two distinct methods.
        if !(2..=4).contains(&b.preds.len()) {
            return None;
        }
        let mut common = None;
        for &pred in &b.preds {
            if self.g.blocks[pred].edges != [b.start] {
                return None;
            }
            let next = proof.incoming(b, pred, p)?;
            let mid = self.walk(proof, pred, next, true)?;
            if *common.get_or_insert(mid) != mid {
                return None;
            }
        }
        common
    }
}

fn supported(m: &Model<'_>, id: usize) -> bool {
    let f = &m.md.methods[id];
    if !m
        .info(f.return_type as u32)
        .is_some_and(|t| !t.by_ref && matches!(t.kind, 1 | 12 | 13))
    {
        return false;
    }
    if f.flags & 0x800 != 0 {
        let owner = m.typedef(f.declaring_type);
        let Some(name) = f.name.strip_prefix("set_") else {
            return false;
        };
        let start = owner.property_start as usize;
        if f.parameters.len() != 1
            || m.return_mask(id) != 0
            || name.is_empty()
            || !m
                .md
                .properties
                .get(start..start + owner.property_count as usize)
                .is_some_and(|props| {
                    props.iter().any(|p| {
                        p.name == name
                            && p.set >= 0
                            && owner.method_start as usize + p.set as usize == id
                    })
                })
        {
            return false;
        }
    }
    f.parameters.iter().all(|p| {
        m.info(p.type_index as u32).is_some_and(|t| {
            !t.by_ref
                && (matches!(t.kind, 2 | 8 | 12 | 13)
                    || enum_storage(m, p.type_index)
                        .and_then(|n| m.info(n as u32))
                        .is_some_and(|v| v.kind == 8)
                    || t.kind == 0x11 && m.writable_hfa_members(p.type_index, true).is_some()
                    || reference(m, t) && crate::layout::closed_element(m, t))
        })
    })
}

// A shared integer temporary is not by itself proof of a boolean.
fn canonical_bool(block: &[Step], r: u8, id: Id) -> bool {
    block
        .iter()
        .rev()
        .take(32)
        .any(|s| s.ins.word & 0xffff_fc00 == 0x1200_0000 && s.written(r) == Some(id))
}

// Accept scalar FP loads and non-updating pairs of the exact
// element size. A stale or differently sized lane cannot form an HFA.
fn fp_load(steps: &[Step], reg: u8, id: Id, width: u8) -> bool {
    steps.iter().rev().take(32).any(|s| {
        s.written(reg) == Some(id)
            && matches!(
                (width, s.ins.word & 0xffc0_0000),
                (32, 0xbd40_0000 | 0x2d40_0000) | (64, 0xfd40_0000 | 0x6d40_0000)
            )
    })
}

impl Analysis {
    // Before refine_arguments every indirect call may read all argument
    // registers. A dead clobber may therefore appear live through a loop
    // phi. Tolerate only speculative inputs of an already resolved call.
    fn no_live_clobber(&self, g: &Graph, m: &Model<'_>, s: &Step, returns: u128) -> bool {
        let mut clobbered = s
            .outputs
            .iter()
            .filter_map(|&(r, id)| {
                (r != MEM && returns & bit(r) == 0 && g.uses[id as usize] != 0).then_some(id)
            })
            .collect::<HashSet<_>>();
        if clobbered.is_empty() {
            return true;
        }
        // Cap both the walk and the size of its frontier.
        for _ in 0..4 {
            let before = clobbered.len();
            for p in g.blocks.iter().flat_map(|b| &b.phis) {
                if p.args.iter().any(|(_, id)| clobbered.contains(id)) {
                    clobbered.insert(p.id);
                    if clobbered.len() > 128 {
                        return false;
                    }
                }
            }
            if before == clobbered.len() {
                return g.steps.iter().all(|op| {
                    op.inputs.iter().all(|&(r, id)| {
                        !clobbered.contains(&id)
                            || op.ins.flow == Flow::CallIndirect
                                && op_id(op, 0) != Some(id)
                                && !self.specialized.contains_key(&op.ins.pc)
                                && self.calls.get(&op.ins.pc).is_some_and(|&known| {
                                    m.param_mask(&m.md.methods[known]) & bit(r) == 0
                                })
                    })
                });
            }
        }
        false
    }

    pub(super) fn branch_dispatch(
        &self,
        g: &Graph,
        m: &Model<'_>,
        b: &Block,
        s: &Step,
        missing: &HashSet<Id>,
    ) -> Option<VirtualJoin> {
        let [a, c] = b.preds[..] else { return None };
        let target = op_id(s, 0)?;
        let receiver = self.root(s.read(0)?);
        let ty = self.ty(receiver)?;
        let actual = m.info(ty as u32)?;
        if actual.kind != 0x12 || actual.by_ref || actual.definition.is_none() {
            return None;
        }
        let site = Site { g, a: self, m, ty };
        let mut v = target;
        let mut index = *g.index.get(&b.start)?;
        for _ in 0..4 {
            let block = &g.blocks[index];
            let first = *block.preds.first()?;
            let next = joined::incoming(block, v, first)?;
            if next == v {
                return None;
            }
            v = next;
            if self.loads.contains_key(&v) {
                break;
            }
            index = first;
        }
        let mid = site.method(self.loads.get(&v)?.offset)?;
        let hidden = Self::hidden(m, mid)?;
        if !generic::private_target(s, hidden) {
            return None;
        }
        let info = s.read(hidden)?;
        let mut proof = Proof::default();
        proof.consume(target);
        proof.consume(info);
        let memory = s.read(MEM)?;
        // The compiler may sink only the hidden argument load below the
        // class merge. Validate that sole non-restore LDR before consuming it.
        let late = proof.load(g, b, info, memory);
        let p = Path {
            target,
            receiver,
            memory,
            info: late.map_or(Hidden::Value(info), |(root, offset)| {
                Hidden::Field(root, offset)
            }),
        };
        let mut methods = [mid; 2];
        for (n, pred) in [a, c].into_iter().enumerate() {
            if g.blocks[pred].edges != [b.start] {
                return None;
            }
            let next = proof.incoming(b, pred, p)?;
            let id = site.walk(&mut proof, pred, next, false)?;
            let method = &m.md.methods[id];
            let mask = m.param_mask(method);
            if !supported(m, id)
                || Self::hidden(m, id) != Some(hidden)
                || mask != m.param_mask(&m.md.methods[mid])
                || m.return_mask(id) != m.return_mask(mid)
                || m.info(method.return_type as u32)?.kind
                    != m.info(m.md.methods[mid].return_type as u32)?.kind
                || mask & !s.inputs.iter().fold(0, |acc, &(r, _)| acc | bit(r)) != 0
                || s.inputs
                    .iter()
                    .any(|&(r, x)| mask & bit(r) != 0 && missing.contains(&self.root(x)))
            {
                return None;
            }
            let first = &m.md.methods[mid];
            if first.parameters.len() != method.parameters.len() {
                return None;
            }
            for ((r, _, arg), (other, _, ty)) in m
                .abi_inputs(method)
                .skip(1)
                .zip(m.abi_inputs(first).skip(1))
            {
                let t = m.info(arg as u32)?;
                let q = m.info(ty as u32)?;
                if r != other
                    || ((t.kind, t.data) != (q.kind, q.data)
                        && !matches!((t.kind, q.kind), (2, 8) | (8, 2)))
                {
                    return None;
                }
                if let Some((width, lanes)) = m.hfa(arg)
                    && !(0..lanes).all(|n| {
                        let reg = r + n;
                        let Some(id) = s.read(reg).and_then(|v| joined::incoming(b, v, pred))
                        else {
                            return false;
                        };
                        fp_load(&g.steps[g.blocks[pred].ops.clone()], reg, id, width)
                    })
                {
                    return None;
                }
                if t.kind == 2 {
                    let value = joined::incoming(b, s.read(r)?, pred)?;
                    if !canonical_bool(&g.steps[g.blocks[pred].ops.clone()], r, value) {
                        return None;
                    }
                }
            }
            methods[n] = id;
        }
        if !proof.exclusive(g) || !self.no_live_clobber(g, m, s, m.return_mask(mid)) {
            return None;
        }
        Some(VirtualJoin {
            target,
            methods,
            first: g.blocks[a].start,
            private: proof.private,
        })
    }

    pub(super) fn bind_branch_calls(&mut self, g: &Graph, m: &Model<'_>, caller: usize) {
        let unknown = std::cell::OnceCell::new();
        for b in &g.blocks {
            if b.preds.len() != 2 {
                continue;
            }
            for i in b.ops.clone().take(8) {
                let s = &g.steps[i];
                if s.ins.flow != Flow::CallIndirect
                    || self.calls.contains_key(&s.ins.pc)
                    || g.steps[b.ops.start..i]
                        .iter()
                        .any(|x| x.ins.word & 0xffff_ffe0 != 0xaa1f_03e0)
                    || !b.phis.iter().any(|p| Some(p.id) == op_id(s, 0))
                {
                    continue;
                }
                if let Some(join) = self.branch_dispatch(
                    g,
                    m,
                    b,
                    s,
                    unknown.get_or_init(|| self.unavailable(g, m, caller)),
                ) {
                    self.virtual_joins.insert(s.ins.pc, join);
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn graph(words: &[u32]) -> Graph {
        let code = words
            .iter()
            .flat_map(|x| x.to_le_bytes())
            .collect::<Vec<_>>();
        Graph::build(0x1000, &code, |_| 0, 1).unwrap()
    }

    #[test]
    fn paired_load_requires_exact_memory_and_exclusive_uses() {
        let mut g = graph(&[0xa9578509, 0xd63f0120, 0xd65f03c0]);
        let s = &g.steps[0];
        let ptr = s.written(9).unwrap();
        let info = s.written(1).unwrap();
        let mem = s.read(MEM).unwrap();
        let mut p = Proof::default();
        assert_eq!(p.load(&g, &g.blocks[0], ptr, mem + 1), None);
        assert_eq!(
            p.load(&g, &g.blocks[0], ptr, mem),
            Some((s.read(8).unwrap(), 376))
        );
        assert_eq!(
            p.load(&g, &g.blocks[0], info, mem),
            Some((s.read(8).unwrap(), 384))
        );
        assert_eq!(p.uses[&s.read(8).unwrap()], 1);
        p.consume(ptr);
        p.consume(info);
        assert!(p.exclusive(&g));
        g.uses[ptr as usize] += 1;
        assert!(!p.exclusive(&g));
    }

    #[test]
    fn merged_header_and_target_follow_each_edge_without_reordering_arguments() {
        let g = graph(&[
            0xb4000082, 0xaa0303e0, 0xf9400008, 0x14000003, 0xaa0403e0, 0xf9400008, 0xca080000,
            0xd65f03c0,
        ]);
        let mut b = g.blocks[3].clone();
        let receiver = b.phis.iter().find(|p| p.reg == 0).unwrap().id;
        let target = b.phis.iter_mut().find(|p| p.reg == 8).unwrap();
        target.args.reverse();
        let path = Path {
            receiver,
            target: target.id,
            info: Hidden::Field(receiver, 384),
            memory: 65,
        };
        let mut proof = Proof::default();
        for (pred, step) in [(1, 2), (2, 5)] {
            let edge = proof.incoming(&b, pred, path).unwrap();
            assert_eq!(edge.target, g.steps[step].written(8).unwrap());
            assert_eq!(edge.receiver, g.steps[step].read(0).unwrap());
            assert!(matches!(edge.info,Hidden::Field(v,384) if v==edge.receiver));
        }
        let target = b.phis.iter_mut().find(|p| p.reg == 8).unwrap();
        target.args[0].0 = target.args[1].0;
        assert!(proof.incoming(&b, 1, path).is_none());
    }

    #[test]
    fn aggregate_lanes_must_have_the_same_width_source_and_register() {
        use crate::graph::V0;
        for (word, width, valid) in [
            (0x2d450d02, 32, true),
            (0x2d450d02, 64, false),
            (0x6d450d02, 32, false),
            (0x6d450d02, 64, true),
            (0x2dc50d02, 32, false),
        ] {
            let g = graph(&[word, 0xd65f03c0]);
            let id = g.steps[0].written(V0 + 2).unwrap();
            assert_eq!(fp_load(&g.steps, V0 + 2, id, width), valid);
            assert!(!fp_load(&g.steps, V0 + 3, id, width));
            assert!(!fp_load(&[], V0 + 2, id, width));
        }
    }

    #[test]
    fn reject_narrow_pair_writeback_and_wrong_boolean_width() {
        for w in [0x29578509, 0xa9d78509, 0xa8d78509] {
            let g = graph(&[w, 0xd65f03c0]);
            let s = &g.steps[0];
            assert!(
                Proof::default()
                    .load(
                        &g,
                        &g.blocks[0],
                        s.written(9).unwrap(),
                        s.read(MEM).unwrap()
                    )
                    .is_none()
            );
        }
        for (w, yes) in [(0x12000281, true), (0x12000681, false), (0x2a1403e1, false)] {
            let g = graph(&[w, 0xd65f03c0]);
            assert_eq!(
                canonical_bool(&g.steps, 1, g.steps[0].written(1).unwrap()),
                yes
            );
        }
    }
}
