//! Propagate exact scalar constraints through copies, joins and loop-carried
//! arithmetic. This pass only chooses local declaration types. It never
//! substitutes an expression into a reader or reschedules an effect.
use super::*;
use crate::{
    graph::SP,
    infer::{Access, Analysis},
};

mod words;

const CONFLICT: u8 = 1;
const INT: u8 = 8;
const SINGLE: u8 = 12;
const DOUBLE: u8 = 13;

fn meet(x: u8, y: u8) -> u8 {
    match (x, y) {
        (0, y) => y,
        (x, 0) => x,
        (x, y) if x == y => x,
        _ => CONFLICT,
    }
}

#[derive(Default, Clone, Copy)]
struct Node {
    parent: Id,
    rank: u8,
    kind: u8,
    anchor: bool,
    defined: bool,
    word: words::Word,
}

struct Classes(Vec<Node>, words::Edges);
impl Classes {
    fn new(len: usize) -> Self {
        Self(
            (0..len as Id)
                .map(|parent| Node {
                    parent,
                    ..Default::default()
                })
                .collect(),
            words::Edges::default(),
        )
    }
    fn root(&mut self, mut id: Id) -> usize {
        loop {
            let i = id as usize;
            let p = self.0[i].parent;
            if p == id {
                return i;
            }
            id = self.0[p as usize].parent;
            self.0[i].parent = id;
        }
    }
    fn constrain(&mut self, id: Id, kind: u8, anchor: bool) {
        self.0[id as usize].word.read(kind);
        self.propose(id, kind, anchor);
    }
    fn propose(&mut self, id: Id, kind: u8, anchor: bool) {
        let i = self.root(id);
        let x = &mut self.0[i];
        x.kind = meet(x.kind, kind);
        x.anchor |= anchor;
    }
    fn define(&mut self, id: Id, kind: u8, anchor: bool) {
        self.0[id as usize].defined = true;
        self.0[id as usize].word.define(kind, anchor);
        self.propose(id, kind, anchor);
    }
    fn link(&mut self, x: Id, y: Id) {
        self.1.add(&mut self.0[y as usize].word, x);
        let (mut i, mut j) = (self.root(x), self.root(y));
        if i == j {
            return;
        }
        if self.0[i].rank < self.0[j].rank {
            std::mem::swap(&mut i, &mut j)
        }
        let other = self.0[j];
        self.0[i].rank += u8::from(self.0[i].rank == other.rank);
        self.0[i].kind = meet(self.0[i].kind, other.kind);
        self.0[i].anchor |= other.anchor;
        self.0[j].parent = i as Id;
    }
    fn finish(mut self) -> Types {
        // A missing definition (e.g. an ABI clobber or an unsupported load)
        // poisons every linked path, including a backedge visited earlier.
        for i in 0..self.0.len() {
            if !self.0[i].defined {
                let p = self.root(i as Id);
                self.0[p].kind = CONFLICT;
            }
        }
        let mut kinds = (0..self.0.len())
            .map(|i| {
                let p = self.root(i as Id);
                let n = self.0[p];
                if n.anchor { n.kind } else { 0 }
            })
            .collect::<Vec<_>>();
        self.1.recover(&mut self.0, &mut kinds);
        Types(kinds)
    }
}

#[derive(Default)]
pub(super) struct Types(Vec<u8>);
impl Types {
    pub(super) fn name(&self, id: Id) -> Option<&'static str> {
        match *self.0.get(id as usize)? {
            INT => Some("int"),
            SINGLE => Some("float"),
            DOUBLE => Some("double"),
            _ => None,
        }
    }
}

fn channel(operand: &str) -> u8 {
    match operand.as_bytes().first() {
        Some(b'w') => INT,
        Some(b's') => SINGLE,
        Some(b'd') => DOUBLE,
        _ => CONFLICT,
    }
}

// Only instructions whose operands and result have the same C# type. A
// W-register add by itself proves neither signedness nor a managed type.
fn scalar_expression(step: &Step) -> Option<(Id, u8)> {
    let a = &step.ins.operands;
    let dest = a.first()?;
    let kind = channel(dest);
    let mut operands = &a[1..];
    match (step.ins.mnemonic.as_str(), kind, a.len()) {
        ("fmov", SINGLE, 2) if a[1] == "wzr" => operands = &[],
        ("fmov", DOUBLE, 2) if a[1] == "xzr" => operands = &[],
        ("fcsel", SINGLE | DOUBLE, 4) if step.ins.condition.is_some() => operands = &a[1..3],
        ("fmin" | "fmax" | "fminnm" | "fmaxnm", SINGLE | DOUBLE, 3)
        | ("fmadd" | "fmsub" | "fnmadd" | "fnmsub", SINGLE | DOUBLE, 4) => {}
        ("mov" | "movz" | "neg", INT, 2)
        | ("add" | "sub" | "mul", INT, 3)
        | ("fmov" | "fneg" | "fabs" | "fsqrt", SINGLE | DOUBLE, 2)
        | ("fadd" | "fsub" | "fmul" | "fdiv", SINGLE | DOUBLE, 3) => {}
        _ => return None,
    }
    for v in operands {
        if reg(v).is_some() {
            if channel(v) != kind {
                return None;
            }
        } else if !(kind == INT && (v == "wzr" || imm(v).is_some_and(|n| i32::try_from(n).is_ok())))
            && !(kind != INT && step.ins.mnemonic == "fmov" && v.starts_with('#'))
        {
            return None;
        }
    }
    Some((step.written(reg(dest)?)?, kind))
}

// An HFA uses consecutive scalar registers. Keep the components
// independent: a use of S1 as D1 cannot change an unrelated S0 result.
// Restrict evidence to layouts with the same named scalar projections
// that the renderer is able to expose.
fn shape(m: &Model<'_>, ty: i32) -> (u8, u8) {
    let scalar = m.info(ty as u32).filter(|t| !t.by_ref).map(|t| t.kind);
    if let Some(k @ (INT | SINGLE | DOUBLE)) = scalar {
        return (k, 1);
    }
    if matches!(scalar, Some(0x11 | 0x15))
        && let Some((bits @ (32 | 64), n @ 1..=4)) = m.hfa(ty)
        && m.hfa_members(ty).is_some()
    {
        return (if bits == 32 { SINGLE } else { DOUBLE }, n);
    }
    (CONFLICT, 1)
}

fn parameters(m: &Model<'_>, f: &crate::metadata::MethodDef<'_>, mut visit: impl FnMut(Reg, u8)) {
    for (base, receiver, ty) in m.abi_inputs(f) {
        if receiver || base >= FLAGS {
            continue;
        }
        let (k, n) = shape(m, ty);
        for r in base..base + n {
            visit(r, k);
        }
    }
}

fn results(m: &Model<'_>, f: &crate::metadata::MethodDef<'_>) -> (u128, u8) {
    let mask = m.result_mask(f);
    let (k, n) = shape(m, f.return_type);
    let expected = if matches!(k, SINGLE | DOUBLE) {
        (bit(n) - 1) << V0
    } else {
        bit(0)
    };
    (mask, if mask == expected { k } else { CONFLICT })
}

// A literal loaded from read-only data or reconstructed by FMOV is an
// independent FP definition, never an equivalence with its integer bits.
// Use only values the emitter can actually represent as scalar literals.
fn float_seed(
    s: &Step,
    facts: &crate::usage::Facts,
    constants: &mut crate::fold::Constants,
) -> Option<(Id, u8)> {
    let op = s.ins.mnemonic.as_str();
    let a = &s.ins.operands;
    let dest = a.first()?;
    if matches!(op, "movz" | "movk" | "movn" | "mov") && dest.starts_with(['x', 'w']) {
        constants.fold(s, reg(dest)?);
        return None;
    }
    let k = channel(dest);
    if !matches!(k, SINGLE | DOUBLE) {
        return None;
    }
    let r = reg(dest)?;
    let id = s.written(r)?;
    match op {
        "ldr" | "ldur" if facts.literals.bits(id).is_some() && facts.derefs.contains_key(&id) => {}
        "fmov" if a.len() == 2 && a[1].starts_with(['x', 'w']) => {
            constants.fold(s, r)?;
        }
        "scvtf" | "ucvtf" if a.len() == 2 && a[1].starts_with(['x', 'w']) => {}
        "fcvt" if a.len() == 2 && matches!(channel(&a[1]), SINGLE | DOUBLE) => {}
        _ => return None,
    }
    Some((id, k))
}

// Read the exact member already resolved for this memory operation. A
// load pair describes two independent field identities and byte offsets.
// An unknown address, overlapping layout or raw word view supplies no type.
struct MemoryTypes<'a, 'm> {
    model: &'a Model<'m>,
    analysis: &'a Analysis,
    caller: u32,
    facts: &'a crate::usage::Facts,
}
impl MemoryTypes<'_, '_> {
    fn element(&self, s: &Step, n: usize, bytes: i64) -> Option<(Reg, u8)> {
        let operand = s.ins.operands.get(n)?;
        let r = reg(operand)?;
        let m = self.model;
        let a = self.analysis;
        let t = if let Some(read) = a.static_reads.get(&s.ins.pc) {
            if read.transfer.is_some() {
                return None;
            }
            let f = if n == 0 { read.first } else { read.second? };
            m.info(f.ty as u32)?
        } else {
            match a.access(m, s, n, bytes) {
                Some(
                    Access::Selected { first: f, .. }
                    | Access::Member(_, f)
                    | Access::Static(_, f)
                    | Access::Nested(_, _, f),
                ) => m.info(f.ty as u32)?,
                // Array.Length is Int32 and has no field TypeIndex.
                Some(Access::Length(_))
                    if s.ins.op == Op::Load && bytes == 4 && operand.starts_with('w') =>
                {
                    return Some((r, INT));
                }
                Some(Access::Index {
                    member: Some(_),
                    element: Some(ty),
                    ..
                }) => m.info(ty as u32)?,
                Some(Access::Index { base, .. }) => {
                    m.native.type_at(a.array_element_address(m, base)?)?
                }
                None => {
                    // A validated array projection constrains both the loaded
                    // lane and a producer written back through that lane.
                    if operand.starts_with(['s', 'd'])
                        && let Some(crate::infer::ScalarPath::Array { field, .. }) =
                            a.scalar_path(m, s, n, bytes, None)
                    {
                        m.info(field.ty as u32)?
                    } else {
                        m.info(a.static_leaf(m, s, n, bytes, self.caller, self.facts)?.2.ty as u32)?
                    }
                }
                _ => return None,
            }
        };
        if t.by_ref || !matches!(t.kind, INT | SINGLE | DOUBLE) {
            return None;
        }
        scalar::snapshot(t.kind, r, Some((operand, bytes)))?;
        Some((r, t.kind))
    }

    fn visit(&self, s: &Step, classes: &mut Classes) -> [Option<(Reg, u8)>; 2] {
        let mut stores = [None; 2];
        if matches!(s.ins.op, Op::Load | Op::Store)
            && let Some((bytes, count @ 1..=2)) = crate::stack::layout(&s.ins)
        {
            for (n, store) in stores.iter_mut().enumerate().take(count) {
                let Some((r, k)) = self.element(s, n, bytes) else {
                    continue;
                };
                if s.ins.op == Op::Load {
                    if let Some(id) = s.written(r) {
                        classes.define(id, k, true);
                    }
                } else if s.ins.memory.as_ref().is_some_and(|mem| {
                    reg(&mem.base) != Some(r) && mem.index.as_deref().and_then(reg) != Some(r)
                }) {
                    *store = Some((r, k));
                }
            }
        }
        stores
    }
}

pub(super) fn plan(
    g: &Graph,
    m: &Model<'_>,
    method: usize,
    analysis: &Analysis,
    facts: &crate::usage::Facts,
) -> Types {
    // Bound temporary storage even for graphs with many call-clobbered ids.
    if g.uses.len() > 262_144
        || !g
            .blocks
            .iter()
            .any(|b| b.phis.iter().any(|p| p.reg < FLAGS))
            && !(g.steps.len() <= 1024
                && g.steps
                    .iter()
                    .any(|s| matches!(s.ins.op, Op::Float | Op::Load)))
    {
        return Types::default();
    }
    let mut classes = Classes::new(g.uses.len());
    let current = &m.md.methods[method];
    let (result_mask, result_kind) = results(m, current);
    parameters(m, current, |r, k| classes.define(r.into(), k, true));
    for b in &g.blocks {
        for p in &b.phis {
            if p.reg >= FLAGS || p.reg == SP {
                continue;
            }
            classes.define(p.id, 0, false);
            for &(_, id) in &p.args {
                classes.link(p.id, id)
            }
        }
    }
    let memory = MemoryTypes {
        model: m,
        analysis,
        caller: current.declaring_type,
        facts,
    };
    let mut constants = crate::fold::Constants::default();
    for s in &g.steps {
        if let Some((dst, k)) = float_seed(s, facts, &mut constants) {
            classes.define(dst, k, true);
        }
        let inputs = s.inputs.iter().copied().filter(|(r, _)| *r < FLAGS);
        // MOV Vd.16B,Vn.16B copies every lane. It supplies no type on
        // its own, so a conflicting D/S use or a missing producer still
        // invalidates the entire equivalence class.
        if let Some((dst, src)) = crate::semantic::vector_copy(s) {
            classes.define(dst, 0, false);
            classes.link(dst, src);
            continue;
        }
        if let Some((dest, k)) = scalar_expression(s) {
            classes.define(dest, k, k != INT);
            for (_, id) in inputs {
                classes.link(dest, id)
            }
            continue;
        }
        // A proven libm import has an independent FP argument bank.
        // GP arguments (pointers, exponents) must never join that class.
        if let Flow::Call(pc) | Flow::Jump(pc) = s.ins.flow
            && !g.index.contains_key(&pc)
            && let Some(helper) = m.helpers.get(&pc)
            && let Some(fp) = helper.math
        {
            let lane = if fp.single { SINGLE } else { DOUBLE };
            for (r, id) in inputs {
                let k = if (V0..V0 + fp.op.inputs()).contains(&r) {
                    lane
                } else {
                    CONFLICT
                };
                classes.constrain(id, k, true);
            }
            if helper.returns
                && matches!(s.ins.flow, Flow::Call(_))
                && let Some(id) = s.written(V0)
            {
                classes.define(id, lane, true);
            }
            continue;
        }
        let call = match s.ins.flow {
            Flow::Call(pc) | Flow::Jump(pc)
                if !g.index.contains_key(&pc) && !m.helpers.contains_key(&pc) =>
            {
                m.unique(pc)
            }
            Flow::CallIndirect => analysis.calls.get(&s.ins.pc).copied(),
            _ => None,
        };
        if let Some(f) = call {
            let target = analysis
                .specialized
                .get(&s.ins.pc)
                .map_or(&m.md.methods[f], |v| &v.0);
            let mut args = [CONFLICT; FLAGS as usize];
            parameters(m, target, |r, k| args[usize::from(r)] = k);
            for (r, id) in inputs {
                classes.constrain(id, args[usize::from(r)], true);
            }
            if matches!(s.ins.flow, Flow::Call(_) | Flow::CallIndirect) {
                let (mask, k) = results(m, target);
                for &(r, id) in &s.outputs {
                    if mask & bit(r) != 0 {
                        classes.define(id, k, true);
                    }
                }
            }
            continue;
        }
        let a = &s.ins.operands;
        let op = s.ins.mnemonic.as_str();
        let fields = memory.visit(s, &mut classes);
        for (r, id) in inputs {
            let constraint = if s.ins.flow == Flow::Return && result_mask & bit(r) != 0 {
                Some(result_kind)
            } else {
                fields
                    .iter()
                    .flatten()
                    .filter(|(src, _)| *src == r)
                    .map(|(_, k)| *k)
                    .reduce(meet)
            };
            if let Some(k) = constraint {
                classes.constrain(id, k, true);
            } else {
                let k = match op {
                    "cmp" | "cmn" | "cbz" | "cbnz" if a.len() == 2 && a[0].starts_with('w') => INT,
                    "sxtw" | "scvtf" if a.len() == 2 && a[1].starts_with('w') => INT,
                    "lsl"
                        if a.len() == 3
                            && a[0].starts_with('w')
                            && a[2].starts_with('w')
                            && reg(&a[2]) == Some(r) =>
                    {
                        INT
                    }
                    "fcmp" | "fcmpe" if a.len() == 2 => channel(&a[0]),
                    "fcvt" | "fcvtzs" | "fcvtzu"
                        if a.len() == 2 && matches!(channel(&a[1]), SINGLE | DOUBLE) =>
                    {
                        channel(&a[1])
                    }
                    _ => CONFLICT,
                };
                classes.constrain(id, k, false);
            }
        }
    }
    classes.finish()
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn late_conflict_invalidates_both_arms_and_backedge() {
        let mut classes = Classes::new(5);
        classes.define(0, INT, true);
        classes.define(1, 0, false);
        classes.link(1, 0);
        classes.link(1, 2);
        classes.define(2, INT, false);
        classes.link(2, 1);
        classes.define(3, DOUBLE, true);
        classes.define(4, 0, false);
        classes.link(4, 3);
        classes.constrain(2, SINGLE, true);
        let types = classes.finish();
        for i in 0..3 {
            assert_eq!(types.name(i), None)
        }
        assert_eq!(types.name(4), Some("double"));
    }
    #[test]
    fn loop_needs_anchor_and_every_definition() {
        for (anchor, definition) in [(false, true), (true, false), (true, true)] {
            let mut c = Classes::new(3);
            c.define(0, INT, anchor);
            c.define(1, 0, false);
            if definition {
                c.define(2, INT, false)
            }
            c.link(1, 2);
            c.link(2, 0);
            c.link(0, 1);
            let t = c.finish();
            assert_eq!(t.name(1), (anchor && definition).then_some("int"));
        }
    }
}

#[cfg(test)]
mod abi_tests;
