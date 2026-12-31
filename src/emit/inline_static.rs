//! Match inlined generic static getters against their exact registered body.
//! The repeated branches are compiler guards, not independent user decisions.
//! Compare SSA inputs, join edges and all helper destinations, ignoring only
//! callee frame maintenance, register allocation and independent metadata loads.
use super::*;
use crate::usage::Facts;
use std::collections::{HashMap, HashSet};

#[derive(Default)]
pub(super) struct Plan {
    pub heads: Vec<usize>,
    pub phis: Vec<Id>,
    pub metadata: Vec<Id>,
    pub removed: HashSet<u64>,
    pub calls: HashMap<usize, (usize, Reg, String)>,
}

// Compare operation, width, immediates and polarity. Branch destinations
// are checked separately against the complete sequence of diamonds.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Shape {
    Instruction(u32),
    Call(u64),
}
fn shape(s: &Step) -> Option<Shape> {
    let w = s.ins.word;
    let key = if matches!(
        w & 0xffc00000,
        0xf9400000 | 0xb9400000 | 0x79400000 | 0x91000000
    ) && w & 31 != 31
        && w >> 5 & 31 != 31
    {
        w & !1023
    } else if w & 0xffe0ffe0 == 0xaa0003e0 && w & 31 != 31 && w >> 16 & 31 != 31 {
        w & !0x1f001f
    } else if matches!(w >> 24, 0x35 | 0xb5) {
        w & 0xff000000
    } else if w & 0x7f000000 == 0x37000000 {
        w & 0xfff80000
    } else if let Flow::Call(target) = s.ins.flow
        && w >> 26 == 0x25
    {
        return Some(Shape::Call(target));
    } else {
        return None;
    };
    Some(Shape::Instruction(key))
}

fn diamond(g: &Graph, i: usize) -> bool {
    let Some([head, arm, join]) = g.blocks.get(i..i + 3) else {
        return false;
    };
    head.edges == [join.start, arm.start]
        && arm.edges == [join.start]
        && arm.preds == [i]
        && arm.phis.is_empty()
        && join.preds.len() == 2
        && !head.ops.is_empty()
        && !arm.ops.is_empty()
        && g.steps[head.ops.end - 1].ins.flow == Flow::Conditional(join.start)
        && [head, arm, join].iter().all(|b| b.switch.is_none())
}

fn input(s: &Step) -> Option<Id> {
    let mut it = s.inputs.iter().filter(|(r, _)| *r != MEM);
    let id = it.next()?.1;
    it.next().is_none().then_some(id)
}

fn result(s: &Step) -> Option<(Reg, Id)> {
    if matches!(s.ins.flow, Flow::Call(_)) {
        return Some((0, s.written(0)?));
    }
    let [(r, id)] = *s.outputs.as_slice() else {
        return None;
    };
    Some((r, id))
}

struct Region {
    steps: Vec<usize>,
    phis: Vec<Id>,
    out: usize,
    reg: Reg,
}

// Build an injective mapping from callee SSA values to caller SSA values.
// All non-result uses must be internal. This includes the implicit call
// clobbers, so a live secondary return cannot disappear.
fn compare(
    g: &Graph,
    block: usize,
    meta: Id,
    body: &Graph,
    independent: impl Fn(&Step, bool) -> bool,
) -> Option<Region> {
    let n = body.blocks.len();
    if !(3..=17).contains(&n) || n.is_multiple_of(2) || block + n > g.blocks.len() {
        return None;
    }
    let steps = &body.steps;
    let first = body.blocks.first()?;
    let last = body.blocks.last()?;
    if first.ops.len() != 4 || last.ops.len() < 3 || !last.edges.is_empty() {
        return None;
    }
    let saved = (steps[0].ins.word >> 10) & 31;
    let end = steps.len() - 2;
    // STP LR,Xn,[SP,#-16]! ; ... ; MOV Xn,X0 ; ... ; LDP LR,Xn,[SP],#16 ; RET.
    if !(19..=28).contains(&saved)
        || steps[0].ins.word != 0xa9bf03fe | (saved << 10)
        || steps[2].ins.word != 0xaa0003e0 | saved
        || steps[end].ins.word != 0xa8c103fe | (saved << 10)
        || steps[end + 1].ins.word != 0xd65f03c0
    {
        return None;
    }
    let alias = steps[2].written(saved as Reg)?;
    if g.uses[meta as usize] != body.uses[0] + body.uses[alias as usize] - 1 {
        return None;
    }
    let mut ids = HashMap::from([(0, meta), (alias, meta)]);
    let mut phis = Vec::new();
    let mut covered = Vec::new();
    let mut output = None;
    for k in 0..n {
        let src = &body.blocks[k];
        let dst = &g.blocks[block + k];
        if k % 2 == 0 && k + 1 < n && (!diamond(body, k) || !diamond(g, block + k)) {
            return None;
        }
        if k > 0 {
            let mut here = dst.phis.iter().filter(|p| p.reg != MEM);
            for p in src.phis.iter().filter(|p| p.reg != MEM) {
                let q = here.next()?;
                if p.args.len() != 2
                    || q.args.len() != 2
                    || body.uses[p.id as usize] != g.uses[q.id as usize]
                {
                    return None;
                }
                for &(pred, v) in &p.args {
                    if !q.args.contains(&(Some(block + pred?), *ids.get(&v)?)) {
                        return None;
                    }
                }
                ids.insert(p.id, q.id);
                phis.push(q.id);
            }
            if here.next().is_some() {
                return None;
            }
        }
        let mut pos = if k == 0 {
            dst.ops.end.checked_sub(2)?.max(dst.ops.start)
        } else {
            dst.ops.start
        };
        for a in src.ops.clone() {
            if a == 0 || a == 2 || a >= end {
                continue;
            }
            let from = &steps[a];
            let key = shape(from)?;
            let wanted = *ids.get(&input(from)?)?;
            loop {
                if pos >= dst.ops.end {
                    return None;
                }
                let to = &g.steps[pos];
                if shape(to) == Some(key) && input(to) == Some(wanted) {
                    break;
                }
                // Scheduled address calculations can only occur on the
                // common path. Slow-edge code must match in its entirety.
                if k % 2 != 0 || !independent(to, k + 1 == n) || pos - dst.ops.start > 24 {
                    return None;
                }
                pos += 1;
            }
            let to = &g.steps[pos];
            covered.push(pos);
            if let Some((r, id)) = result(from) {
                let (reg, v) = result(to)?;
                if matches!(to.ins.flow, Flow::Call(_))
                    && to
                        .outputs
                        .iter()
                        .any(|&(r, o)| r != 0 && r != MEM && g.uses[o as usize] != 0)
                {
                    return None;
                }
                if a == end - 1 {
                    if r != 0
                        || steps[end + 1].read(0) != Some(id)
                        || to.ins.op != Op::Load
                        || to.ins.word & 0xffc00000 != 0xf9400000
                    {
                        return None;
                    }
                    output = Some((pos, reg));
                } else if body.uses[id as usize] != g.uses[v as usize] {
                    return None;
                }
                ids.insert(id, v);
            } else if !matches!(from.ins.flow, Flow::Conditional(_)) {
                return None;
            }
            pos += 1;
        }
        if k + 1 < n && pos != dst.ops.end {
            return None;
        }
    }
    let (out, reg) = output?;
    Some(Region {
        steps: covered,
        phis,
        out,
        reg,
    })
}

fn registered(m: &Model<'_>, spec: u32, mid: usize, addr: u64) -> Option<(Graph, String)> {
    if m.unique(addr) != Some(mid) {
        return None;
    }
    let range = m.native.function_range(addr)?;
    let size = usize::try_from(range.end.checked_sub(addr)?).ok()?;
    if range.start != addr || !(32..=256).contains(&size) || !size.is_multiple_of(4) {
        return None;
    }
    let (id, sig, suffix) = crate::specialize::resolve_with(m, spec, true)?;
    let d = m.typedef(sig.declaring_type);
    if id != mid
        || d.generic_container != -1
        || m.param_mask(&sig) != 0
        || m.result_mask(&sig) != 1
        || !m
            .info(sig.return_type as u32)
            .is_some_and(|t| !t.by_ref && crate::infer::reference(m, t))
    {
        return None;
    }
    let body = Graph::build(addr, m.native.bytes_at(addr, size)?, |_| 1, 1).ok()?;
    if body.steps.len() != size / 4
        || body
            .steps
            .iter()
            .enumerate()
            .any(|(i, s)| s.ins.pc != addr + 4 * i as u64)
        || !body
            .steps
            .iter()
            .any(|s| matches!(s.ins.flow, Flow::Call(_)))
    {
        return None;
    }
    for s in &body.steps {
        if let Flow::Call(t) = s.ins.flow {
            let h = m.helpers.get(&t)?;
            if h.args != 1
                || h.noreturn()
                || !matches!(
                    h.name,
                    "il2cpp_codegen_initialize_method_context"
                        | "il2cpp_codegen_init_class"
                        | "il2cpp_runtime_class_init"
                )
            {
                return None;
            }
        }
    }
    Some((
        body,
        format!("{}.{}{suffix}()", m.ty(d.byval_type), ident(&sig.name)),
    ))
}

pub(super) fn find(g: &Graph, m: &Model<'_>, facts: &Facts, consumed: &HashSet<Id>) -> Plan {
    let mut plan = Plan::default();
    if facts.fixed_specs.is_empty() || g.blocks.len() < 3 {
        return plan;
    }
    let mut cache = HashMap::new();
    for (index, b) in g.blocks.iter().enumerate() {
        if b.ops.len() < 2 || b.edges.len() != 2 {
            continue;
        }
        let start = b.ops.end - 2;
        let first = &g.steps[start];
        if first.ins.word & 0xffc00000 != 0xf9400000 || g.steps[start + 1].ins.word >> 24 != 0xb5 {
            continue;
        }
        let Some(meta) = input(first) else { continue };
        if !facts.fixed_specs.contains(&meta) || consumed.contains(&meta) {
            continue;
        }
        let (Some(&spec), Some(&mid)) = (facts.specs.get(&meta), facts.methods.get(&meta)) else {
            continue;
        };
        // Reject incompatible callers before looking up the FDE or
        // constructing an SSA graph for the registered method.
        if !diamond(g, index) {
            continue;
        }
        let Some(addr) = m.registered_static(spec) else {
            continue;
        };
        let Some((body, text)) = m
            .getter_cache
            .lookup(&mut cache, (spec, mid), || registered(m, spec, mid, addr))
        else {
            continue;
        };
        let Some(region) = compare(g, index, meta, body, |s, after_helpers| {
            if s.ins.word & 0x9f000000 == 0x90000000 {
                return true;
            }
            if let Some((id, _, _)) = crate::guard::class::pointer(s) {
                // An intervening immutable address load does not observe the
                // helper. Only the final block may read a runtime class or
                // its constructor flag, after the last helper has run.
                return facts.fixed_slot_addresses.contains(&id)
                    || after_helpers && facts.class_slots.contains_key(&id);
            }
            after_helpers
                && s.ins.word & 0xffc00000 == 0xb9400000
                && input(s).is_some_and(|v| facts.class_slots.contains_key(&v))
                && s.ins
                    .memory
                    .as_ref()
                    .is_some_and(|mem| Some(mem.offset) == m.class_init_offset)
        }) else {
            continue;
        };
        if g.steps[region.out]
            .written(region.reg)
            .is_none_or(|v| consumed.contains(&v))
            || region
                .steps
                .iter()
                .any(|&i| plan.removed.contains(&g.steps[i].ins.pc))
        {
            continue;
        }
        plan.heads
            .extend((index..index + body.blocks.len() - 1).step_by(2));
        plan.phis.extend(region.phis);
        plan.removed
            .extend(region.steps.iter().map(|&i| g.steps[i].ins.pc));
        plan.metadata.push(meta);
        plan.calls
            .insert(start, (region.out, region.reg, text.clone()));
    }
    plan
}

#[cfg(test)]
mod tests {
    use super::*;
    fn graph(words: &[u32]) -> Graph {
        let bytes: Vec<_> = words.iter().copied().flat_map(u32::to_le_bytes).collect();
        Graph::build(0x1000, &bytes, |_| 1, 1).unwrap()
    }
    fn getter() -> Graph {
        graph(&[
            0xa9bf4ffe, 0xf9401c08, 0xaa0003f3, 0xb5000088, // save, load, move, cbnz
            0xaa1303e0, 0x94000100, 0xf9401e68, // helper, reload
            0xf9400900, 0xa8c14ffe, 0xd65f03c0,
        ])
    }
    fn caller() -> [u32; 11] {
        [
            0xf9400095, 0xf9401eaa, 0xb500008a, // input in X21, context in X10
            0xaa1503e0, 0x94000101, 0xf9401eaa, // same absolute BL after inlining
            0x9000000d, 0xf940094b, 0xaa0b03e0, // ADRP, result in X11
            0xaa1603fe, 0xd65f03c0,
        ]
    }
    fn region(g: &Graph, body: &Graph) -> Option<Region> {
        compare(g, 0, g.steps[0].written(21)?, body, |s, _| {
            s.ins.word == 0x9000000d
        })
    }
    #[test]
    fn inline_graph_checks_operands_control_flow_and_call_target() {
        let body = getter();
        let proof = region(&graph(&caller()), &body).unwrap();
        assert_eq!(proof.steps, [1, 2, 3, 4, 5, 7]);
        assert_eq!(proof.phis.len(), 1);
        assert_eq!((proof.out, proof.reg), (7, 11));
        for (index, word) in [
            (1, 0xf9401aaa), // different offset
            (2, 0xb400008a), // opposite polarity
            (2, 0xb50000aa), // wrong join
            (3, 0xaa1403e0), // different MethodInfo
            (4, 0x94000100), // identical encoding, different destination
            (5, 0xf9401e8a), // different reload base
            (6, 0xf900000d), // unexpected store on shared path
            (7, 0xb940094b), // narrowed return
            (7, 0xf9400d4b), // changed result field
        ] {
            let mut code = caller();
            code[index] = word;
            assert!(region(&graph(&code), &body).is_none(), "{index} {word:x}");
        }
    }
    #[test]
    fn inline_graph_requires_private_ssa_and_exact_frame() {
        let mut body = getter();
        let g = graph(&caller());
        body.steps[0].ins.word ^= 0x400;
        assert!(region(&g, &body).is_none());
        let body = getter();
        for (step, reg) in [(0, 21), (1, 10), (3, 0), (4, 1), (5, 10)] {
            let mut g = graph(&caller());
            let v = g.steps[step].written(reg).unwrap();
            g.uses[v as usize] += 1;
            assert!(region(&g, &body).is_none());
        }
        let mut g = graph(&caller());
        let p = g.blocks[2].phis.iter_mut().find(|p| p.reg == 10).unwrap();
        let fast = p.args[0].1;
        p.args[0].1 = p.args[1].1;
        p.args[1].1 = fast;
        assert!(region(&g, &body).is_none());
    }
}
