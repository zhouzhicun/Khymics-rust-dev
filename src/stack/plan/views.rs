//! A full-width spill needs a matching SSA view at both ends. S, D and Q
//! share a physical register. A slot accessed only as S can still truncate
//! a D at the store or need a zeroed upper lane on a later Q consumer.
use super::{Graph, Slot, layout, reg};
use crate::arm64::Flow;
use crate::graph::{FLAGS, Id, V0};
use crate::{metadata::MethodDef, model::Model};

#[derive(Clone, Copy, Default)]
struct View {
    produced: u8,
    consumed: u8,
    scalar: bool,
    copied: bool,
}

pub(super) struct Views(Vec<View>);

fn view(op: &str) -> u8 {
    match op.as_bytes().first() {
        Some(&width @ (b's' | b'd' | b'q')) => width,
        Some(b'v')
            if op
                .split_once('.')
                .is_some_and(|(_, lanes)| matches!(lanes, "16b" | "8h" | "4s" | "2d")) =>
        {
            b'q'
        }
        _ => b'?',
    }
}

fn fp_type(m: &Model<'_>, ty: i32) -> Option<(u8, u8)> {
    let info = m.info(ty as u32)?;
    if info.by_ref {
        return None;
    }
    match info.kind {
        12 => Some((b's', 1)),
        13 => Some((b'd', 1)),
        _ => {
            let (bits, n) = m.hfa(ty)?;
            Some((if bits == 32 { b's' } else { b'd' }, n))
        }
    }
}

fn result(m: &Model<'_>, f: &MethodDef<'_>) -> [u8; 8] {
    let mut output = [0; 8];
    if f.generic_container < 0
        && m.typedef(f.declaring_type).generic_container < 0
        && !matches!(f.name.as_ref(), ".ctor" | ".cctor")
        && let Some((width, count)) = fp_type(m, f.return_type)
    {
        output[..usize::from(count)].fill(width);
    }
    output
}

// Seed only real AAPCS64 argument registers. An unknown earlier
// aggregate might consume any of the remaining vector registers.
fn arguments(m: &Model<'_>, f: &MethodDef<'_>) -> [u8; 8] {
    let mut inputs = [0; 8];
    if f.generic_container >= 0 || m.typedef(f.declaring_type).generic_container >= 0 {
        return inputs;
    }
    for (r, receiver, ty) in m.abi_inputs(f) {
        if receiver {
            continue;
        }
        let Some(t) = m.info(ty as u32) else { break };
        if t.by_ref
            || crate::infer::reference(m, t)
            || matches!(t.kind, 2..=11 | 0xf | 0x18 | 0x19 | 0x1b)
        {
            continue;
        }
        if r == u8::MAX {
            break;
        }
        let Some((width, count)) = fp_type(m, ty) else {
            if crate::infer::enum_storage(m, ty).is_some() {
                continue;
            }
            break;
        };
        if !(V0..V0 + 8).contains(&r) || count > V0 + 8 - r {
            break;
        }
        let start = usize::from(r - V0);
        inputs[start..start + usize::from(count)].fill(width);
    }
    inputs
}

// BL clobbers the complete volatile SIMD bank even when the callee
// returns void. Only the declared return registers are value producers.
fn call(m: &Model<'_>, target: u64) -> Option<([u8; 8], [u8; 8])> {
    if let Some(h) = m.helpers.get(&target) {
        let math = h.math?;
        let width = if math.single { b's' } else { b'd' };
        let mut inputs = [0; 8];
        inputs[..usize::from(math.op.inputs())].fill(width);
        let mut output = [0; 8];
        if h.returns {
            output[0] = width;
        }
        return Some((inputs, output));
    }
    let method = m.md.methods.get(m.unique(target)?)?;
    Some((arguments(m, method), result(m, method)))
}

// Connect scalar phi results to their incoming values, including shared
// sources and loop backedges. A reload can use its scalar view only if
// *every* concrete source and consumer in the component agrees. Keep
// the existing forward store proof independent of this stricter check.
fn join_uses(g: &Graph, views: &mut [View], copies: &[CopyEdge]) {
    #[derive(Clone, Copy)]
    struct Group {
        parent: usize,
        input: u8,
        used: u8,
    }
    fn merge(a: u8, b: u8) -> u8 {
        match (a, b) {
            (0, x) | (x, 0) => x,
            _ if a == b => a,
            _ => b'?',
        }
    }
    fn root(groups: &mut [Group], mut n: usize) -> usize {
        while groups[n].parent != n {
            let next = groups[groups[n].parent].parent;
            groups[n].parent = next;
            n = next;
        }
        n
    }
    let phis = || {
        g.blocks
            .iter()
            .flat_map(|b| &b.phis)
            .filter(|p| (V0..FLAGS).contains(&p.reg))
            .map(|p| (p.id, p.args.as_slice()))
            .chain(
                copies
                    .iter()
                    .map(|c| (c.output, std::slice::from_ref(&c.input))),
            )
    };
    let mut membership = std::collections::HashMap::<Id, usize>::new();
    let mut groups = Vec::new();
    for (id, _) in phis() {
        let index = groups.len();
        membership.insert(id, index);
        groups.push(Group {
            parent: index,
            input: 0,
            used: views[id as usize].consumed,
        });
    }
    for (index, (_, args)) in phis().enumerate() {
        let mut group = root(&mut groups, index);
        for &(_, id) in args {
            let other = membership.entry(id).or_insert_with(|| {
                let v = views[id as usize];
                let defined = match v.produced {
                    w @ (b's' | b'd') => w,
                    _ => b'?',
                };
                groups[group].input = merge(groups[group].input, defined);
                groups[group].used = merge(groups[group].used, v.consumed);
                group
            });
            let peer = root(&mut groups, *other);
            if group != peer {
                let (left, right) = (group.min(peer), group.max(peer));
                groups[right].parent = left;
                groups[left].input = merge(groups[left].input, groups[right].input);
                groups[left].used = merge(groups[left].used, groups[right].used);
                group = left;
            }
        }
    }
    for (id, n) in membership {
        let group = root(&mut groups, n);
        let proof = groups[group];
        views[id as usize].consumed = if proof.input == proof.used && proof.used != 0 {
            proof.input
        } else {
            b'?'
        };
    }
}

// A full-register MOV preserves an already established low S/D value.
// Track it as a single-input edge for the same all-uses proof as phis.
// A MOV .8b, ORR of different sources or unknown vector fails closed.
struct CopyEdge {
    output: Id,
    input: (Option<usize>, Id),
}

fn scalar_copy(step: &crate::graph::Step, views: &[View]) -> Option<CopyEdge> {
    let w = step.ins.word;
    if w & 0xffe0_fc00 != 0x4ea0_1c00 || (w >> 5) & 31 != (w >> 16) & 31 {
        return None;
    }
    let src = step.read(V0 + ((w >> 5) & 31) as u8)?;
    let output = step.written(V0 + (w & 31) as u8)?;
    matches!(views[src as usize].produced, b's' | b'd').then_some(CopyEdge {
        output,
        input: (None, src),
    })
}

impl Views {
    pub(super) fn collect(g: &Graph, m: Option<&Model<'_>>, id: Option<usize>) -> Self {
        Self::with_formals(g, m, id, |_| false)
    }
    pub(super) fn with_formals(
        g: &Graph,
        m: Option<&Model<'_>>,
        id: Option<usize>,
        formal: impl Fn(Id) -> bool,
    ) -> Self {
        let mut views = vec![View::default(); g.uses.len()];
        let mut copies = Vec::new();
        if let Some(m) = m
            && let Some(f) = id.and_then(|id| m.md.methods.get(id))
        {
            for (slot, width) in views[V0 as usize..].iter_mut().zip(arguments(m, f)) {
                slot.produced = width;
                slot.scalar = matches!(width, b's' | b'd');
            }
        }
        for step in &g.steps {
            if let Some(edge) = scalar_copy(step, &views) {
                let source = views[edge.input.1 as usize];
                views[edge.output as usize] = View {
                    produced: source.produced,
                    scalar: source.scalar,
                    copied: true,
                    consumed: 0,
                };
                copies.push(edge);
                continue;
            }
            let ins = &step.ins;
            let op = ins.mnemonic.as_str();
            let mut implicit = [0; 8];
            if let Some(m) = m {
                match ins.flow {
                    Flow::Call(target)
                        if step.inputs.iter().any(|&(r, _)| (V0..V0 + 8).contains(&r))
                            || step.outputs.iter().any(|&(r, v)| {
                                (V0..V0 + 4).contains(&r) && g.uses[v as usize] != 0
                            }) =>
                    {
                        if let Some((inputs, output)) = call(m, target) {
                            implicit = inputs;
                            for &(r, id) in &step.outputs {
                                if (V0..V0 + 8).contains(&r) {
                                    let width = output[usize::from(r - V0)];
                                    views[id as usize].produced = width;
                                    views[id as usize].scalar = matches!(width, b's' | b'd');
                                }
                            }
                        }
                    }
                    Flow::Return => {
                        if let Some(f) = id.and_then(|i| m.md.methods.get(i)) {
                            implicit = result(m, f);
                        }
                    }
                    _ => (),
                }
            }
            if matches!(
                op,
                "mov"
                    | "movz"
                    | "movn"
                    | "add"
                    | "sub"
                    | "mul"
                    | "lsl"
                    | "lsr"
                    | "asr"
                    | "neg"
                    | "sdiv"
                    | "udiv"
            ) && (op != "mov" || ins.operands.get(1).is_some_and(|x| x.starts_with('#')))
                && let Some(dst) = ins.operands.first().filter(|x| x.starts_with('w'))
                && let Some(id) = reg(dst).and_then(|r| step.written(r))
            {
                views[id as usize].produced = b'w';
            }
            // Only operations whose complete output view is explicit.
            // Partial lane writes do not define a complete scalar.
            let defs = match op {
                "ldr" | "ldur" | "ldp" | "ldnp" => layout(ins).map_or(0, |(_, n)| n),
                "fadd" | "fsub" | "fmul" | "fdiv" | "fcsel" | "fmov" | "fcvt" | "ucvtf"
                | "scvtf" | "fabs" | "fneg" | "fsqrt" | "fmax" | "fmin" | "fmadd" | "fmsub"
                | "movi" => 1,
                _ => 0,
            };
            for dst in ins.operands.iter().take(defs) {
                if let Some(r) = reg(dst).filter(|r| (V0..FLAGS).contains(r))
                    && let Some(id) = step.written(r)
                {
                    let width = view(dst);
                    views[id as usize].produced = width;
                    views[id as usize].scalar = matches!(width, b's' | b'd')
                        && (crate::graph::scalar::float_inputs(op) || formal(id));
                }
            }
            for &(r, id) in &step.inputs {
                if !(V0..FLAGS).contains(&r) {
                    continue;
                }
                let used = &mut views[id as usize].consumed;
                let mut found = false;
                for operand in ins.operands.iter().filter(|o| reg(o) == Some(r)) {
                    let width = view(operand);
                    *used = if *used == 0 || *used == width {
                        width
                    } else {
                        b'?'
                    };
                    found = true;
                }
                if !found {
                    let width = implicit.get(usize::from(r - V0)).copied().unwrap_or(0);
                    *used = if width != 0 && (*used == 0 || *used == width) {
                        width
                    } else {
                        b'?'
                    };
                }
            }
        }
        for phi in g.blocks.iter().flat_map(|b| &b.phis) {
            // A joined scalar can be stored only when every incoming
            // definition already proves that same full width. Unresolved
            // cycles stay unknown for this forward store proof.
            if (V0..FLAGS).contains(&phi.reg)
                && let Some(&(_, first)) = phi.args.first()
                && let width @ (b's' | b'd') = views[first as usize].produced
                && phi
                    .args
                    .iter()
                    .all(|&(_, v)| views[v as usize].produced == width)
            {
                views[phi.id as usize].produced = width;
            }
        }
        join_uses(g, &mut views, &copies);
        Self(views)
    }

    // Propagate the already proven local's scalar type to a subsequent
    // outgoing spill. Only read back typed locals and exact full copies.
    pub(super) fn forwarded_scalars(&mut self, g: &Graph, p: &super::Plan) {
        for s in &g.steps {
            if let Some(edge) = scalar_copy(s, &self.0) {
                self.0[edge.output as usize].scalar = self.0[edge.input.1 as usize].scalar;
                continue;
            }
            if s.ins.op != crate::arm64::Op::Load {
                continue;
            }
            for (n, name) in s.ins.operands.iter().take(2).enumerate() {
                if let super::Action::Load(k) = p.action(s.ins.pc, n)
                    && let Some(ty) = p.scalar_slots.get(&k)
                    && let Some(id) = reg(name).and_then(|r| s.written(r))
                    && matches!(
                        (self.0[id as usize].produced, *ty),
                        (b's', "float") | (b'd', "double")
                    )
                {
                    self.0[id as usize].scalar = true;
                }
            }
        }
    }

    // Width alone does not prove a numeric FP representation. A reload
    // from an opaque bit buffer must keep its original representation.
    pub(super) fn scalar(&self, g: &Graph, slot: &Slot) -> Option<&'static str> {
        let ty = match slot.view {
            b's' => "float",
            b'd' => "double",
            _ => return None,
        };
        for &site in &slot.sites {
            if !site.load(g) {
                let v = self.0[g.steps[site.i].read(site.reg(g)?)? as usize];
                if !v.scalar || v.produced != slot.view {
                    return None;
                }
            }
        }
        Some(ty)
    }

    pub(super) fn matches(&self, g: &Graph, slot: &Slot) -> bool {
        slot.sites.iter().all(|&site| {
            if slot.view == b'w' && (site.load(g) || g.steps[site.i].ins.operands[site.n] == "wzr")
            {
                return true;
            }
            let Some(r) = site.reg(g) else { return false };
            // Graph models V8..V15 as callee-saved. AAPCS64 preserves only
            // their low D lane, so an unbroken Q SSA ID is insufficient.
            if slot.view == b'q' && (V0 + 8..V0 + 16).contains(&r) {
                return false;
            }
            let step = &g.steps[site.i];
            if site.load(g) {
                step.written(r)
                    .is_some_and(|id| self.0[id as usize].consumed == slot.view)
            } else {
                step.read(r).is_some_and(|id| {
                    let v = self.0[id as usize];
                    v.produced == slot.view && (!v.copied || v.consumed == slot.view)
                })
            }
        })
    }
}
