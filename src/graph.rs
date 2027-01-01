//! Reachable ARM64 instructions, explicit external exits and register SSA.
//! No recursive function discovery. Direct calls ask the metadata index for ABI facts.
mod arity;
mod decoded;
use decoded::Decoded;
pub mod exception;
pub(crate) mod scalar;
mod switch;
use crate::arm64::{Flow, Instruction, decode};
use anyhow::{Result, ensure};
use std::collections::{HashMap, HashSet, VecDeque};
use std::fmt::Write;
pub use switch::Switch;

pub type Reg = u8;
pub type Id = u32;
pub const SP: Reg = 31;
pub const V0: Reg = 32;
pub const FLAGS: Reg = 64;
pub const MEM: Reg = 65;
const N: usize = 66;
const NONE: Id = u32::MAX;
#[inline]
pub fn reg(text: &str) -> Option<Reg> {
    let bytes = text.as_bytes();
    let t = if bytes.first().is_some_and(u8::is_ascii_graphic)
        && bytes.last().is_some_and(u8::is_ascii_graphic)
    {
        text
    } else {
        text.trim()
    };
    if let Some((_, slot, suffix)) = crate::arm64::numbered(t) {
        return (suffix.is_empty() || suffix.starts_with(['.', '['])).then_some(slot);
    }
    match t {
        "sp" | "wsp" => Some(SP),
        "nzcv" => Some(FLAGS),
        "lr" => Some(30),
        "fp" => Some(29),
        _ => None,
    }
}

pub(crate) fn label(r: Reg) -> &'static str {
    match r {
        SP => "sp",
        FLAGS => "nzcv",
        MEM => "mem",
        0..31 => crate::arm64::X_NAMES[r as usize],
        _ => crate::arm64::V_NAMES[(r - V0) as usize],
    }
}

pub fn name(r: Reg) -> String {
    if r > MEM {
        return format!("v{}", r - V0);
    }
    label(r).to_owned()
}
pub fn bit(r: Reg) -> u128 {
    1u128 << r
}
fn regs(mut set: u128) -> impl Iterator<Item = Reg> {
    std::iter::from_fn(move || {
        if set == 0 {
            None
        } else {
            let r = set.trailing_zeros() as u8;
            set &= set - 1;
            Some(r)
        }
    })
}
// The architectural mask fixes the exact fan-out, including all clobbered
// registers. Avoid repeated growth of the call output vector.
fn slots(mask: u128) -> Vec<(Reg, Id)> {
    let mut result = Vec::with_capacity(mask.count_ones() as usize);
    result.extend(regs(mask).map(|r| (r, NONE)));
    result
}

pub struct Step {
    pub ins: Instruction,
    pub inputs: Vec<(Reg, Id)>,
    pub outputs: Vec<(Reg, Id)>,
}
impl Step {
    pub fn read(&self, r: Reg) -> Option<Id> {
        self.inputs.iter().find(|x| x.0 == r).map(|x| x.1)
    }
    pub fn written(&self, r: Reg) -> Option<Id> {
        self.outputs.iter().find(|x| x.0 == r).map(|x| x.1)
    }
}
#[derive(Clone)]
pub struct Block {
    pub switch: Option<Switch>,
    pub start: u64,
    pub ops: std::ops::Range<usize>,
    pub edges: Vec<u64>,
    pub preds: Vec<usize>,
    pub phis: Vec<Phi>,
}
#[derive(Clone)]
pub struct Phi {
    pub reg: Reg,
    pub id: Id,
    pub args: Vec<(Option<usize>, Id)>,
}
pub struct Graph {
    pub blocks: Vec<Block>,
    pub steps: Vec<Step>,
    pub index: HashMap<u64, usize>,
    pub uses: Vec<u32>,
    pub words: usize,
}
/// An exact clobber set is available only for verified leaf bodies
/// and their register-transparent thunks. BL still writes LR and each
/// call keeps a new memory version, including a zero-argument fence.
pub(crate) struct CallEffects {
    pub inputs: u128,
    pub clobbers: u128,
}

impl From<u128> for CallEffects {
    fn from(inputs: u128) -> Self {
        Self {
            inputs,
            clobbers: ((1u128 << 19) - 1) | bit(FLAGS) | (0xff << V0) | (0xffff << 48),
        }
    }
}

fn effects<A: Into<CallEffects>>(
    ins: &Instruction,
    args: &impl Fn(u64) -> A,
    returns: u128,
) -> (u128, u128) {
    let (mut read, mut write) = ins.register_masks();
    let m = &ins.mnemonic;
    if m == ".word" {
        return (0, (1 << N) - 1);
    }
    // Atomic operations such as LDSET are both reads and writes even
    // though the mnemonic starts with "ld".
    let store = matches!(ins.op, crate::arm64::Op::Store | crate::arm64::Op::Atomic);
    if store || ins.op == crate::arm64::Op::Load || ins.memory.is_some() {
        read |= bit(MEM);
    }
    if store {
        write |= bit(MEM);
    }
    match ins.flow {
        Flow::Call(_) | Flow::CallIndirect => {
            let effect = if let Flow::Call(address) = ins.flow {
                args(address).into()
            } else {
                CallEffects::from(0xff | (0xff << V0))
            };
            read |= bit(MEM) | effect.inputs;
            write |= bit(30) | bit(MEM) | effect.clobbers;
        }
        Flow::Return => read |= returns,
        _ => {}
    }
    if m.starts_with("b.")
        || matches!(
            m.as_str(),
            "csel"
                | "cset"
                | "csetm"
                | "csinc"
                | "csinv"
                | "csneg"
                | "cinc"
                | "cneg"
                | "ccmp"
                | "ccmn"
        )
    {
        read |= bit(FLAGS)
    }
    if matches!(
        m.as_str(),
        "cmp" | "cmn" | "tst" | "subs" | "adds" | "ands" | "ccmp" | "ccmn" | "fcmp" | "fcmpe"
    ) {
        write |= bit(FLAGS)
    }
    (read, write)
}

// A bad speculative arm must be removed along with the blocks it made
// reachable. Rebuild once without rejected sites, then use the existing
// local-only and table-free fallbacks. Never retry once per table.
enum TableScope {
    All,
    Excluding(HashSet<u64>),
    Local,
}

impl Graph {
    pub fn build(
        entry: u64,
        bytes: &[u8],
        args: impl Fn(u64) -> u128,
        returns: u128,
    ) -> Result<Self> {
        Self::build_with_islands(entry, bytes, args, returns, |_| false, |_| None)
    }

    /// An out-of-range jump can be a linker island that rejoins this
    /// method. Never follow calls or import another method as a block.
    pub(crate) fn build_with_islands<A: Into<CallEffects>>(
        entry: u64,
        bytes: &[u8],
        args: impl Fn(u64) -> A,
        returns: u128,
        stops: impl Fn(u64) -> bool,
        code: impl Fn(u64) -> Option<u32>,
    ) -> Result<Self> {
        Self::build_with_tables(entry, bytes, args, returns, stops, code, |_, _| None)
    }

    pub(crate) fn build_with_tables<'a, A: Into<CallEffects>>(
        entry: u64,
        bytes: &[u8],
        args: impl Fn(u64) -> A,
        returns: u128,
        stops: impl Fn(u64) -> bool,
        code: impl Fn(u64) -> Option<u32>,
        table: impl Fn(u64, usize) -> Option<&'a [u8]>,
    ) -> Result<Self> {
        Self::build_cfg(
            entry,
            bytes,
            args,
            returns,
            stops,
            code,
            (table, TableScope::All, &|_, _| false),
        )
    }

    pub(crate) fn build_with_spill_facts<'a, A: Into<CallEffects>>(
        entry: u64,
        bytes: &[u8],
        args: impl Fn(u64) -> A,
        returns: u128,
        stops: impl Fn(u64) -> bool,
        code: impl Fn(u64) -> Option<u32>,
        (table, calls): (
            impl Fn(u64, usize) -> Option<&'a [u8]>,
            impl Fn(u64, Option<Reg>) -> bool,
        ),
    ) -> Result<Self> {
        Self::build_cfg(
            entry,
            bytes,
            args,
            returns,
            stops,
            code,
            (table, TableScope::All, &calls),
        )
    }

    fn build_cfg<'a, A: Into<CallEffects>>(
        entry: u64,
        bytes: &[u8],
        args: impl Fn(u64) -> A,
        returns: u128,
        stops: impl Fn(u64) -> bool,
        code: impl Fn(u64) -> Option<u32>,
        (table, scope, calls): (
            impl Fn(u64, usize) -> Option<&'a [u8]>,
            TableScope,
            &dyn Fn(u64, Option<Reg>) -> bool,
        ),
    ) -> Result<Self> {
        ensure!(
            entry & 3 == 0 && !bytes.is_empty() && bytes.len().is_multiple_of(4),
            "invalid AArch64 method range"
        );
        let limit = entry
            .checked_add(bytes.len() as u64)
            .ok_or_else(|| anyhow::anyhow!("address overflow"))?;
        let local = |p: u64| p >= entry && p < limit && p.is_multiple_of(4);
        let count = bytes.len() / 4;
        // Bound aggregate table expansion even when many sites reference
        // the same large table. Exhausting the budget keeps ordinary BRs.
        let mut case_budget = bytes.len().clamp(4096, 262144);
        let mut tables = HashMap::new();
        // Keep the incoming conditional for dispatches on either branch.
        let mut todo = vec![(entry, None)];
        let mut decoded = Decoded::new(count);
        let mut leaders = vec![false; count];
        let mut islands = HashSet::new();
        let mut occupied = HashSet::new();
        while let Some((mut pc, guard)) = todo.pop() {
            if !local(pc) {
                if pc.is_multiple_of(4) && !islands.contains(&pc) && islands.len() < 1024 {
                    let mut body = vec![];
                    for n in 0..8 {
                        let Some(address) = pc.checked_add(n * 4) else {
                            break;
                        };
                        if local(address) || occupied.contains(&address) {
                            break;
                        }
                        let Some(word) = code(address) else { break };
                        let ins = decode(word, address);
                        let flow = ins.flow;
                        if ins.mnemonic == ".word" {
                            break;
                        }
                        body.push(ins);
                        match flow {
                            Flow::Next => continue,
                            Flow::Jump(back) if local(back) => {
                                islands.insert(pc);
                                for ins in body {
                                    occupied.insert(ins.pc);
                                    leaders.push(ins.pc == pc);
                                    decoded.append(ins);
                                }
                                todo.push((back, None));
                            }
                            _ => {}
                        }
                        break;
                    }
                }
                continue;
            }
            let begin = ((pc - entry) / 4) as usize;
            leaders[begin] = true;
            while local(pc) {
                let i = ((pc - entry) / 4) as usize;
                if decoded.get(i).is_some() {
                    break;
                }
                let inst = decode(u32::from_le_bytes(bytes[4 * i..4 * i + 4].try_into()?), pc);
                let flow = inst.flow;
                decoded.insert(i, inst);
                pc += 4;
                match flow {
                    Flow::Call(t) if stops(t) => break,
                    Flow::Next | Flow::Call(_) | Flow::CallIndirect => continue,
                    Flow::Jump(t) => todo.push((t, None)),
                    Flow::JumpIndirect => {
                        if !matches!(&scope, TableScope::Excluding(sites) if sites.contains(&(pc - 4)))
                            && let Some(dispatch) = switch::recognize(
                                &decoded,
                                (guard, begin..i),
                                entry,
                                limit,
                                &table,
                                &mut case_budget,
                                !matches!(scope, TableScope::Local),
                            )
                        {
                            todo.extend(dispatch.targets().map(|pc| (pc, None)));
                            tables.insert(pc - 4, dispatch);
                        }
                    }
                    Flow::Conditional(t) => {
                        todo.push((pc, Some(i)));
                        todo.push((t, Some(i)));
                    }
                    _ => {}
                }
                break;
            }
        }
        let mut steps = decoded.finish(&mut leaders);
        if islands.len() == 1 && occupied.len() == 2 && tables.is_empty() {
            decoded::inline_load(&mut steps, &mut leaders);
        }
        // finish compacts only the reachable prefix of the leader bitmap.
        let n = leaders[..steps.len()].iter().map(|&b| usize::from(b)).sum();
        let mut blocks: Vec<Block> = Vec::with_capacity(n);
        let mut index = HashMap::with_capacity(n);
        let mut reads = Vec::with_capacity(n);
        let mut writes = Vec::with_capacity(n);
        for (i, step) in steps.iter_mut().enumerate() {
            let ins = &step.ins;
            if leaders[i] {
                index.insert(ins.pc, blocks.len());
                blocks.push(Block {
                    switch: None,
                    start: ins.pc,
                    ops: i..i,
                    edges: vec![],
                    preds: vec![],
                    phis: vec![],
                });
                reads.push(0u128);
                writes.push(0u128);
            }
            let b = blocks.len() - 1;
            let (mut r, w) = effects(ins, &args, returns);
            if let Flow::Jump(t) | Flow::Conditional(t) = ins.flow
                && !local(t)
                && !islands.contains(&t)
            {
                r |= args(t).into().inputs;
            }
            // A terminal BR may forward the argument banks to a managed
            // method. Table dispatches never have this ABI. The speculative
            // inputs are pruned once the target and frame are checked.
            if ins.flow == Flow::JumpIndirect
                && ins.mnemonic == "br"
                && !tables.contains_key(&ins.pc)
            {
                r |= 0xff | (0xff << V0) | bit(MEM) | bit(30) | bit(SP);
            }
            reads[b] |= r & !writes[b];
            writes[b] |= w;
            step.inputs = slots(r);
            step.outputs = slots(w);
            blocks[b].ops.end = i + 1;
        }
        drop(leaders);
        for b in 0..blocks.len() {
            let last = &steps[blocks[b].ops.end - 1].ins;
            let edges = match last.flow {
                Flow::Call(t) if stops(t) => vec![],
                Flow::JumpIndirect => tables
                    .get(&last.pc)
                    .map(|sw| sw.targets().collect())
                    .unwrap_or_default(),
                Flow::Return | Flow::Trap => vec![],
                Flow::Jump(t) => vec![t],
                Flow::Conditional(t) => vec![t, last.pc + 4],
                _ => vec![last.pc + 4],
            };
            for t in &edges {
                if let Some(&succ) = index.get(t)
                    && blocks[succ].preds.last() != Some(&b)
                {
                    blocks[succ].preds.push(b)
                }
            }
            blocks[b].edges = edges;
        }
        if !tables.is_empty() {
            // Bind every site against the same final predecessor graph before
            // deciding which to exclude. Hash iteration order must not affect
            // recovery. Every retained site is proved again after rebuilding.
            let retry_local = tables.values().any(|t| t.cross_block());
            let proposed = tables.len();
            let mut rejected = HashSet::new();
            for (branch, dispatch) in tables {
                if let Some((i, sw)) = dispatch.bind(&blocks, &steps, &index, calls) {
                    blocks[i].switch = Some(sw);
                } else {
                    rejected.insert(branch);
                }
            }
            if !rejected.is_empty() {
                drop((blocks, steps, index, reads, writes));
                let next = if rejected.len() < proposed && matches!(scope, TableScope::All) {
                    TableScope::Excluding(rejected)
                } else if retry_local {
                    TableScope::Local
                } else {
                    return Self::build_with_islands(entry, bytes, args, returns, stops, code);
                };
                return Self::build_cfg(
                    entry,
                    bytes,
                    args,
                    returns,
                    stops,
                    code,
                    (table, next, calls),
                );
            }
        }
        // Pruned SSA. Solve liveness by a backwards work queue, then rename in
        // forward order. A late predecessor gets a placeholder only for live-ins.
        let mut queued = vec![true; n];
        let mut q: VecDeque<_> = (0..n).rev().collect();
        while let Some(b) = q.pop_front() {
            queued[b] = false;
            for &pred in &blocks[b].preds {
                let new = reads[b] & !writes[pred] & !reads[pred];
                if new != 0 {
                    reads[pred] |= new;
                    if !queued[pred] {
                        q.push_back(pred);
                        queued[pred] = true
                    }
                }
            }
        }
        drop((writes, queued, q));
        let mut next = N as Id;
        let mut new_id = || {
            let id = next;
            next += 1;
            id
        };
        let mut ends = Vec::<[Id; N]>::with_capacity(n);
        let mut deferred_join = false;
        for (b, block) in blocks.iter_mut().enumerate() {
            let mut state = [NONE; N];
            for r in regs(reads[b]) {
                let mut value = if b == 0 { Some(r as Id) } else { None };
                let mut join = false;
                for &p in &block.preds {
                    if p >= b {
                        deferred_join = true;
                        join = true;
                        break;
                    }
                    let incoming = ends[p][r as usize];
                    if value.is_some_and(|v| v != incoming) {
                        join = true;
                        break;
                    }
                    value = Some(incoming);
                }
                state[r as usize] = if join {
                    let id = new_id();
                    block.phis.push(Phi {
                        reg: r,
                        id,
                        args: Vec::with_capacity(block.preds.len() + usize::from(b == 0)),
                    });
                    id
                } else {
                    value.unwrap_or(r as Id)
                };
            }
            for op in &mut steps[block.ops.clone()] {
                for (r, id) in &mut op.inputs {
                    *id = state[*r as usize];
                    debug_assert_ne!(*id, NONE)
                }
                for (r, id) in &mut op.outputs {
                    *id = new_id();
                    state[*r as usize] = *id
                }
            }
            ends.push(state);
        }

        drop(reads);
        for (b, block) in blocks.iter_mut().enumerate() {
            for phi in &mut block.phis {
                if b == 0 {
                    phi.args.push((None, phi.reg as Id));
                }
                for &p in &block.preds {
                    phi.args.push((Some(p), ends[p][phi.reg as usize]));
                }
            }
        }
        drop(ends);
        let uses = simplify(&mut blocks, &mut steps, next, deferred_join);
        for block in &mut blocks {
            if let Some(sw) = &mut block.switch {
                sw.prune(&steps, &uses);
            }
        }
        Ok(Self {
            blocks,
            steps,
            index,
            uses,
            words: count + occupied.len(),
        })
    }
    // An unknown signature starts with the complete argument bank. Retain a
    // speculative input only if some path actually supplied that register.
    // Explicit reads (including a BLR target) and known signatures are exact.
    pub(crate) fn refine_arguments(
        &mut self,
        incoming: u128,
        signature: impl Fn(&Step) -> Option<(u128, u128)>,
    ) -> Vec<usize> {
        // Resolve each call once, before pruning any of its operands.
        // A fully bound method needs no definition bitmap, no scan over
        // call clobbers and no worklist for speculative argument phis.
        let mut returns = Vec::new();
        let mut unresolved = Vec::new();
        let mut changed = false;
        for (i, step) in self.steps.iter_mut().enumerate() {
            let mask = match step.ins.flow {
                Flow::Call(_) | Flow::CallIndirect => {
                    let sig = signature(step);
                    returns.push(sig.map_or(bit(0) | bit(V0), |x| x.1));
                    let Some((args, _)) = sig else {
                        unresolved.push(i);
                        continue;
                    };
                    args | bit(MEM)
                }
                Flow::JumpIndirect => signature(step).map_or(0, |x| x.0),
                _ => continue,
            } | step.ins.register_masks().0;
            let original = step.inputs.len();
            step.inputs.retain(|&(r, _)| mask & bit(r) != 0);
            changed |= original != step.inputs.len();
        }
        if !unresolved.is_empty() {
            let defined = self.argument_definitions(incoming, &returns);
            for &i in &unresolved {
                let step = &mut self.steps[i];
                let required = step.ins.register_masks().0 | bit(MEM);
                let original = step.inputs.len();
                step.inputs
                    .retain(|&(r, id)| required & bit(r) != 0 || defined[id as usize]);
                changed |= original != step.inputs.len();
            }
        }
        if changed {
            self.uses = retain_live(&mut self.blocks, &self.steps, self.uses.len());
        }
        unresolved
    }

    fn argument_definitions(&self, incoming: u128, returns: &[u128]) -> Vec<bool> {
        let mut defined = vec![false; self.uses.len()];
        for r in regs(incoming) {
            defined[r as usize] = true
        }
        let mut returns = returns.iter();
        for step in &self.steps {
            let call = matches!(step.ins.flow, Flow::Call(_) | Flow::CallIndirect);
            let results = if call {
                *returns.next().expect("one output mask per call")
            } else {
                u128::MAX
            };
            for &(r, id) in &step.outputs {
                if results & bit(r) != 0 {
                    defined[id as usize] = true;
                }
            }
        }
        let mut users = HashMap::<Id, Vec<Id>>::new();
        let mut pending = Vec::new();
        for phi in self.blocks.iter().flat_map(|b| &b.phis) {
            if phi.reg >= 8 && !(V0..V0 + 8).contains(&phi.reg) {
                continue;
            }
            if phi.args.iter().any(|&(_, id)| defined[id as usize]) {
                defined[phi.id as usize] = true;
                pending.push(phi.id);
            } else {
                for &(_, id) in &phi.args {
                    users.entry(id).or_default().push(phi.id)
                }
            }
        }
        while let Some(id) = pending.pop() {
            if let Some(next) = users.remove(&id) {
                for v in next {
                    if !defined[v as usize] {
                        defined[v as usize] = true;
                        pending.push(v)
                    }
                }
            }
        }
        defined
    }

    pub fn dump(&self) -> String {
        let mut out = String::new();
        for (b, block) in self.blocks.iter().enumerate() {
            let _ = writeln!(out, "B{b} 0x{:X} -> {:X?}", block.start, block.edges);
            for p in &block.phis {
                let _ = writeln!(out, "  {}.{} = phi {:?}", name(p.reg), p.id, p.args);
            }
            for op in &self.steps[block.ops.clone()] {
                let fmt = |items: &[(Reg, Id)]| {
                    items
                        .iter()
                        .map(|(r, id)| format!("{}.{id}", name(*r)))
                        .collect::<Vec<_>>()
                        .join(", ")
                };
                let _ = writeln!(
                    out,
                    "  {:08X} {:08X} {:35} [{}] <- [{}]",
                    op.ins.pc,
                    op.ins.word,
                    op.ins.asm(),
                    fmt(&op.outputs),
                    fmt(&op.inputs)
                );
            }
        }
        out
    }
}
// Resolve a loop invariant even when its backedge contains other phis.
// The three states are bottom (not reached yet), a single definition,
// and top (conflicting definitions, keep this phi). No recursive walks.
fn phi_representatives(phis: &[&Phi], next: Id) -> Vec<Id> {
    // Temporarily index only phi definitions. Each queue entry and
    // dependency needs just a phi ordinal, bounded by the SSA value count.
    let mut rep = vec![NONE; next as usize];
    for (i, phi) in phis.iter().enumerate() {
        rep[phi.id as usize] = i as Id;
    }
    let mut offsets = vec![0usize; phis.len() + 1];
    for phi in phis {
        for &(_, id) in &phi.args {
            let def = rep[id as usize];
            if def != NONE {
                offsets[def as usize] += 1;
            }
        }
    }
    // Each end offset becomes the start of its slice as we fill it
    // backwards. Preserve the original edge order and multiplicity.
    let mut end = 0;
    for count in &mut offsets {
        end += *count;
        *count = end;
    }
    let mut users = vec![0; end];
    for (i, phi) in phis.iter().enumerate().rev() {
        for &(_, id) in &phi.args {
            let def = rep[id as usize];
            if def != NONE {
                let pos = &mut offsets[def as usize];
                *pos -= 1;
                users[*pos] = i as Id;
            }
        }
    }
    for (id, v) in rep.iter_mut().enumerate() {
        *v = if *v == NONE { id as Id } else { NONE };
    }
    let mut q: VecDeque<_> = (0..phis.len() as Id).collect();
    while let Some(index) = q.pop_front() {
        let i = index as usize;
        let phi = phis[i];
        let old = rep[phi.id as usize];
        if old == phi.id {
            continue;
        }
        let mut value = NONE;
        for &(_, id) in &phi.args {
            if id == phi.id {
                continue;
            }
            let arg = rep[id as usize];
            if arg == NONE {
                continue;
            }
            if value == NONE {
                value = arg
            } else if value != arg {
                value = phi.id;
                break;
            }
        }
        if value != old {
            rep[phi.id as usize] = value;
            q.extend(&users[offsets[i]..offsets[i + 1]]);
        }
    }
    rep
}

fn simplify(blocks: &mut [Block], steps: &mut [Step], next: Id, deferred_join: bool) -> Vec<u32> {
    // Without a deferred input the forward builder creates a phi only
    // after two *different* incoming definitions. By induction neither
    // can collapse to the other, so only dead joins need pruning.
    if !deferred_join {
        return retain_live(blocks, steps, next as usize);
    }
    let count: usize = blocks.iter().map(|b| b.phis.len()).sum();
    let mut phis = Vec::with_capacity(count);
    phis.extend(blocks.iter().flat_map(|b| &b.phis));
    let rep = phi_representatives(&phis, next);
    drop(phis);
    // Later definitions need an explicit name at the start of earlier blocks.
    let resolve = |id: Id| rep[id as usize].min(id);
    // Count ordinary uses while redirecting them. A second full walk
    // would have to fetch every instruction and operand list again.
    let mut uses = vec![0u32; next as usize];
    for step in steps.iter_mut() {
        for (_, id) in &mut step.inputs {
            *id = resolve(*id);
            uses[*id as usize] += 1;
        }
    }
    for block in blocks.iter_mut() {
        for phi in &mut block.phis {
            for (_, arg) in &mut phi.args {
                *arg = resolve(*arg)
            }
        }
    }
    drop(rep);
    retain_used_joins(blocks, uses)
}

fn retain_live(blocks: &mut [Block], steps: &[Step], len: usize) -> Vec<u32> {
    let mut uses = vec![0u32; len];
    // Count ordinary inputs directly. Only phis can introduce additional
    // uses. Seed the worklist with directly referenced phis and keep a
    // sparse index of those that can only be reached via other phis.
    for step in steps {
        for &(_, id) in &step.inputs {
            uses[id as usize] += 1;
        }
    }
    retain_used_joins(blocks, uses)
}

fn retain_used_joins(blocks: &mut [Block], mut uses: Vec<u32>) -> Vec<u32> {
    let mut work = Vec::new();
    // Only phis with zero ordinary uses need an index. Temporarily
    // store their inverted ordinal in that otherwise unused count,
    // keeping one optional pointer per pending join (no per-value map).
    let mut pending = Vec::new();
    for p in blocks.iter().flat_map(|b| &b.phis) {
        if uses[p.id as usize] != 0 {
            work.push(p);
        } else {
            uses[p.id as usize] = !(pending.len() as u32);
            pending.push(Some(p));
        }
    }
    while let Some(phi) = work.pop() {
        for &(_, arg) in &phi.args {
            let n = &mut uses[arg as usize];
            // A large legitimate count can resemble a pending ordinal.
            // Check the SSA identity and consume the slot exactly once.
            if let Some(slot) = pending.get_mut(!*n as usize)
                && let Some(p) = *slot
                && p.id == arg
            {
                *slot = None;
                *n = 0;
                work.push(p);
            }
            *n += 1;
        }
    }
    for p in pending.into_iter().flatten() {
        uses[p.id as usize] = 0;
    }
    for block in blocks {
        block.phis.retain(|p| uses[p.id as usize] > 0)
    }
    uses
}

#[cfg(test)]
mod tests {
    use super::*;
    fn graph(words: &[u32]) -> Graph {
        Graph::build(
            0x1000,
            &words
                .iter()
                .flat_map(|w| w.to_le_bytes())
                .collect::<Vec<_>>(),
            |_| 0,
            bit(0),
        )
        .unwrap()
    }
    #[test]
    fn sparse_phi_users_propagate_late_conflicts_and_loop_invariants() {
        let phi = |id, args: &[Id]| Phi {
            id,
            reg: 0,
            args: args.iter().map(|&arg| (None, arg)).collect(),
        };
        // A forward reference and a repeated edge. The second join first
        // sees 3, then sees 4 and must notify both earlier and later users.
        let nodes = [
            phi(66, &[110, 110]),
            phi(110, &[3, 540]),
            phi(218, &[110, 218]),
            phi(219, &[250, 7]),
            phi(250, &[219]),
            phi(321, &[400]),
            phi(400, &[321]),
            phi(540, &[4]),
        ];
        let rep = phi_representatives(&nodes.iter().collect::<Vec<_>>(), 541);
        assert_eq!((rep[66], rep[110], rep[218]), (110, 110, 110));
        assert_eq!((rep[219], rep[250]), (7, 7));
        assert_eq!((rep[321], rep[400]), (NONE, NONE));
        assert_eq!((rep[539], rep[540]), (539, 4));
    }

    #[test]
    fn phi_liveness_counts_edges_but_only_expands_each_live_join_once() {
        let mut g = graph(&[0xd65f03c0]);
        let phi = |id: Id, a, b| Phi {
            reg: 0,
            id,
            args: vec![(Some(0), a), (Some(0), b)],
        };
        // Cycle with a second root, a duplicated use and a dead cycle.
        g.blocks[0].phis = vec![
            phi(66, 67, 68),
            phi(67, 66, 68),
            phi(68, 1, 1),
            phi(69, 70, 1),
            phi(70, 69, 2),
        ];
        g.steps[0].inputs = vec![(0, 66), (1, 67), (2, 66)];
        let counts = retain_live(&mut g.blocks, &g.steps, 71);
        assert_eq!(&counts[66..], &[3, 2, 2, 0, 0]);
        assert_eq!((counts[1], counts[2]), (2, 0));
        assert_eq!(g.blocks[0].phis.len(), 3);
        g.steps[0].inputs.truncate(1);
        assert_eq!(
            &retain_live(&mut g.blocks, &g.steps, 71)[66..],
            &[2, 1, 2, 0, 0]
        );
        g.steps[0].inputs.clear();
        assert_eq!(retain_live(&mut g.blocks, &g.steps, 71), vec![0; 71]);
        assert!(g.blocks[0].phis.is_empty());
    }

    #[test]
    fn indirect_phi_use_counts_are_disjoint_from_ordinary_counts() {
        let mut g = graph(&[0xd65f03c0]);
        let phi = |id: Id, a, b| Phi {
            reg: 0,
            id,
            args: vec![(Some(0), a), (Some(0), b)],
        };
        // A plain use can have any count, even a value matching the
        // complement of a pending ordinal. A duplicate edge activates a
        // deferred definition once but contributes two distinct uses.
        g.blocks[0].phis = vec![
            phi(66, 1, 1),
            phi(67, 3, 4),
            phi(68, 69, 69),
            phi(69, 66, 2),
        ];
        let mut counts = vec![0; 70];
        counts[2] = u32::MAX - 1;
        counts[68] = 1;
        let uses = retain_used_joins(&mut g.blocks, counts);
        assert_eq!(&uses[66..], &[1, 0, 1, 2]);
        assert_eq!(&uses[1..5], &[2, u32::MAX, 0, 0]);
        assert_eq!(
            g.blocks[0].phis.iter().map(|p| p.id).collect::<Vec<_>>(),
            [66, 68, 69]
        );
    }

    #[test]
    fn atomic_read_modify_write_advances_memory() {
        // ldset w1,w2,[x0]; ldr w3,[x0]; ret
        for opcode in 0..=7 {
            let g = graph(&[0xb8210002 | (opcode << 12), 0xb9400003, 0xd65f03c0]);
            let s = &g.steps[0];
            assert_eq!(s.ins.op, crate::arm64::Op::Atomic);
            let version = s.written(MEM).unwrap();
            assert_ne!(s.read(MEM), Some(version));
            assert_eq!(g.steps[1].read(MEM), Some(version));
        }
    }
    #[test]
    fn diamond() {
        let g = graph(&[0x34000061, 0x52800020, 0x14000002, 0x52800040, 0xd65f03c0]);
        assert_eq!(g.blocks.len(), 4);
        let p = g.blocks[3].phis.iter().find(|p| p.reg == 0).unwrap();
        assert_eq!(p.args.len(), 2);
        assert_eq!(Some(p.id), g.steps[4].read(0));
    }
    #[test]
    fn loop_and_unreachable() {
        let g = graph(&[0x91000400, 0xb5ffffe0, 0xd65f03c0, 0]);
        assert_eq!(g.steps.len(), 3);
        let p = g.blocks[0].phis.iter().find(|p| p.reg == 0).unwrap();
        assert_eq!(p.args.len(), 2);
    }
    #[test]
    fn no_stale_caller_value() {
        let g = graph(&[0xd2800020, 0x94000002, 0xd65f03c0]);
        assert_ne!(g.steps[0].written(0), g.steps[2].read(0));
        assert_eq!(g.steps[1].written(0), g.steps[2].read(0));
    }

    #[test]
    fn loop_invariant_and_carried_state() {
        // add x0, x0, x1 ; cbnz x0, entry ; ret
        let g = graph(&[0x8b010000, 0xb5ffffe0, 0xd65f03c0]);
        assert_eq!(g.steps[0].read(1), Some(1));
        assert_eq!(g.blocks[0].phis.len(), 1);
        assert_eq!(g.blocks[0].phis[0].reg, 0);
    }
    #[test]
    fn invalid_word_does_not_propagate_old_result() {
        let g = graph(&[0xd2800020, 0xffffffff, 0xd65f03c0]);
        assert_eq!(g.steps[1].ins.mnemonic, ".word");
        assert_eq!(g.steps[2].read(0), g.steps[1].written(0));
    }

    #[test]
    fn resolve_each_signature_once_and_keep_only_possible_unknown_arguments() {
        let words = [0xd63f0020, 0xd63f0040, 0xd65f03c0];
        for known in [true, false] {
            let mut g = graph(&words);
            let calls = std::cell::Cell::new(0);
            let unknown = g.refine_arguments(0, |s| {
                calls.set(calls.get() + 1);
                if s.ins.word == words[0] {
                    Some((bit(0), bit(3)))
                } else if known {
                    Some((bit(4), 0))
                } else {
                    None
                }
            });
            assert_eq!(calls.get(), 2);
            assert_eq!(unknown, if known { vec![] } else { vec![1] });
            assert!(g.steps[0].read(0).is_some() && g.steps[0].read(1).is_some());
            assert_eq!(g.steps[1].read(2), g.steps[0].written(2));
            assert_eq!(g.steps[1].read(3).is_some(), !known);
            assert_eq!(g.steps[1].read(4).is_some(), known);
            assert_eq!(g.steps[1].read(MEM), g.steps[0].written(MEM));
            assert!(g.steps[1].read(0).is_none());
            for r in 0..8 {
                let id = g.steps[0].written(r).unwrap();
                assert_eq!(
                    g.uses[id as usize],
                    u32::from(g.steps[1].read(r) == Some(id))
                );
            }
        }
    }

    #[test]
    fn signature_refinement_preserves_the_indirect_target() {
        let words = [0xd63f0020u32, 0xd63f0040, 0xd65f03c0];
        let mut g = graph(&words);
        g.refine_arguments(bit(0), |_| None);
        assert_eq!(g.steps[0].read(1), Some(1));
        assert_eq!(g.steps[1].read(2), g.steps[0].written(2));
        assert_eq!(g.steps[1].read(1), None);
    }

    #[test]
    fn a_private_outlined_load_executes_before_its_only_successor() {
        let build = |entry: u32, back: u32| {
            // Optional edge into the continuation. Never inline along a
            // path that bypasses the load.
            let words = [entry, 0x1400003f, 0x91000400, 0xd65f03c0];
            Graph::build_with_islands(
                0x1000,
                &words
                    .into_iter()
                    .flat_map(u32::to_le_bytes)
                    .collect::<Vec<_>>(),
                |_| 0,
                bit(0),
                |_| false,
                |pc| match pc {
                    0x1100 => Some(0xf9400020),
                    0x1104 => Some(back),
                    _ => None,
                },
            )
            .unwrap()
        };
        let g = build(0xd503201f, 0x17ffffc1);
        assert_eq!(g.blocks.len(), 1);
        assert_eq!(g.steps.len(), 6);
        assert_eq!(g.steps[2].ins.pc, 0x1100);
        assert_eq!(g.steps[2].read(MEM), Some(Id::from(MEM)));
        assert_eq!(g.steps[4].read(0), g.steps[2].written(0));
        assert!(build(0xb4000042, 0x17ffffc1).index.contains_key(&0x1100));
        assert!(build(0xd503201f, 0x17ffffc2).index.contains_key(&0x1100));
    }

    #[test]
    fn island_must_branch_back_and_never_call() {
        // b 0x1100 ; ret. The island moves an immediate and branches to ret.
        let words = [0x14000040u32, 0xd65f03c0];
        let build = |op| {
            Graph::build_with_islands(
                0x1000,
                &words
                    .iter()
                    .flat_map(|v| v.to_le_bytes())
                    .collect::<Vec<_>>(),
                |_| 0,
                bit(0),
                |_| false,
                |addr| match addr {
                    0x1100 => Some(op),
                    0x1104 => Some(0x17ffffc0),
                    _ => None,
                },
            )
            .unwrap()
        };
        let g = build(0x52800020);
        assert_eq!(g.blocks.len(), 3);
        assert_eq!(g.steps.len(), 4);
        assert!(g.index.contains_key(&0x1100));
        assert_eq!(build(0x94000001).steps.len(), 1);
        assert_eq!(build(0xd65f03c0).steps.len(), 1);
    }

    #[test]
    fn only_trusted_noreturn_calls_stop_reachability() {
        let bytes = [0x94000040u32, 0xd65f03c0]
            .iter()
            .flat_map(|x| x.to_le_bytes())
            .collect::<Vec<_>>();
        let g = Graph::build_with_islands(0, &bytes, |_| 0, 0, |a| a == 0x100, |_| None).unwrap();
        assert_eq!(g.steps.len(), 1);
        assert!(g.blocks[0].edges.is_empty());
        assert_eq!(Graph::build(0, &bytes, |_| 0, 0).unwrap().steps.len(), 2);
    }
}

#[cfg(test)]
mod join_tests {
    use super::*;

    #[test]
    fn folding_an_invariant_preserves_multiplicity_and_discards_unreachable_joins() {
        let mut g = Graph::build(0, &0xd65f03c0_u32.to_le_bytes(), |_| 0, bit(0)).unwrap();
        let phi = |id, x, y| Phi {
            reg: 0,
            id,
            args: vec![(None, x), (Some(0), y)],
        };
        g.blocks[0].phis = vec![
            phi(66, 0, 66),
            phi(67, 66, 1),
            phi(68, 67, 67),
            phi(69, 1, 2),
        ];
        g.steps[0].inputs = vec![(1, 68), (2, 68), (3, 66)];
        let uses = simplify(&mut g.blocks, &mut g.steps, 70, true);
        assert_eq!(g.steps[0].inputs, [(1, 67), (2, 67), (3, 0)]);
        assert_eq!(g.blocks[0].phis.len(), 1);
        assert_eq!(g.blocks[0].phis[0].id, 67);
        assert_eq!(g.blocks[0].phis[0].args, [(None, 0), (Some(0), 1)]);
        assert_eq!(&uses[66..], &[0, 2, 0, 0]);
        assert_eq!(&uses[..3], &[2, 1, 0]);
        assert_eq!(uses, simplify(&mut g.blocks, &mut g.steps, 70, false));
    }
}
