//! Propagate exact scalar constraints through copies, joins and loop-carried
//! arithmetic. This pass only chooses local declaration types. It never
//! substitutes an expression into a reader or reschedules an effect.
use super::*;
use crate::{
    graph::SP,
    infer::{Access, Analysis},
};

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
}

struct Classes(Vec<Node>);
impl Classes {
    fn new(len: usize) -> Self {
        Self(
            (0..len as Id)
                .map(|parent| Node {
                    parent,
                    ..Default::default()
                })
                .collect(),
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
        let i = self.root(id);
        let x = &mut self.0[i];
        x.kind = meet(x.kind, kind);
        x.anchor |= anchor;
    }
    fn define(&mut self, id: Id, kind: u8, anchor: bool) {
        self.0[id as usize].defined = true;
        self.constrain(id, kind, anchor);
    }
    fn link(&mut self, x: Id, y: Id) {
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
        Types(
            (0..self.0.len())
                .map(|i| {
                    let p = self.root(i as Id);
                    let n = self.0[p];
                    if n.anchor { n.kind } else { 0 }
                })
                .collect(),
        )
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

fn vector_copy(s: &Step) -> Option<(Id, Id)> {
    let word = s.ins.word;
    let src = ((word >> 5) & 31) as Reg;
    if word & 0xffe0fc00 != 0x4ea01c00 || (word >> 16) & 31 != u32::from(src) {
        return None;
    }
    Some((s.written(V0 + (word & 31) as Reg)?, s.read(V0 + src)?))
}

pub(super) fn plan(g: &Graph, m: &Model<'_>, method: usize, analysis: &Analysis) -> Types {
    // Bound temporary storage even for graphs with many call-clobbered ids.
    if g.uses.len() > 262_144
        || !g
            .blocks
            .iter()
            .any(|b| b.phis.iter().any(|p| p.reg < FLAGS))
            && !(g.steps.len() <= 1024 && g.steps.iter().any(|s| s.ins.op == Op::Float))
    {
        return Types::default();
    }
    let mut classes = Classes::new(g.uses.len());
    let kind = |ty: i32| {
        m.info(ty as u32)
            .filter(|t| !t.by_ref && matches!(t.kind, INT | SINGLE | DOUBLE))
            .map_or(CONFLICT, |t| t.kind)
    };
    for (r, receiver, ty) in m.abi_inputs(&m.md.methods[method]) {
        if r < FLAGS && !receiver {
            classes.define(r.into(), kind(ty), true)
        }
    }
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
    for s in &g.steps {
        let inputs = s.inputs.iter().copied().filter(|(r, _)| *r < FLAGS);
        // MOV Vd.16B,Vn.16B copies every lane. It supplies no type on
        // its own, so a conflicting D/S use or a missing producer still
        // invalidates the entire equivalence class.
        if let Some((dst, src)) = vector_copy(s) {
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
            Flow::Call(pc) | Flow::Jump(pc) if !g.index.contains_key(&pc) => m.unique(pc),
            _ => None,
        };
        if let Some(f) = call {
            let target = &m.md.methods[f];
            for (r, id) in inputs {
                let k = m
                    .abi_inputs(target)
                    .find(|&(arg, _, _)| arg == r)
                    .filter(|&(_, recv, _)| !recv)
                    .map_or(CONFLICT, |(_, _, ty)| kind(ty));
                classes.constrain(id, k, true);
            }
            if matches!(s.ins.flow, Flow::Call(_))
                && let Some(r) = m.return_reg(f)
                && let Some(id) = s.written(r)
                && m.return_mask(f) == bit(r)
            {
                classes.define(id, kind(target.return_type), true)
            }
            continue;
        }
        let a = &s.ins.operands;
        let op = s.ins.mnemonic.as_str();
        let field = if matches!(s.ins.op, Op::Load | Op::Store) {
            crate::stack::layout(&s.ins).and_then(|(bytes, count)| {
                if count != 1 {
                    return None;
                }
                let Access::Member(_, f) = analysis.access(m, s, 0, bytes)? else {
                    return None;
                };
                let r = reg(a.first()?)?;
                let k = kind(f.ty);
                scalar::snapshot(k, r, Some((&a[0], bytes)))?;
                Some((r, k))
            })
        } else {
            None
        };
        if let Some((r, k)) = field
            && s.ins.op == Op::Load
            && let Some(id) = s.written(r)
        {
            classes.define(id, k, true);
        }
        for (r, id) in inputs {
            let constraint = if s.ins.flow == Flow::Return && m.return_reg(method) == Some(r) {
                Some(kind(m.md.methods[method].return_type))
            } else if let Some((src, k)) = field
                && s.ins.op == Op::Store
                && r == src
                && s.ins.memory.as_ref().is_some_and(|mem| {
                    reg(&mem.base) != Some(r) && mem.index.as_deref().and_then(reg) != Some(r)
                })
            {
                Some(k)
            } else {
                None
            };
            if let Some(k) = constraint {
                classes.constrain(id, k, true);
            } else {
                let k = match op {
                    "cmp" | "cmn" | "cbz" | "cbnz" if a.len() == 2 && a[0].starts_with('w') => INT,
                    "fcmp" | "fcmpe" if a.len() == 2 => channel(&a[0]),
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
