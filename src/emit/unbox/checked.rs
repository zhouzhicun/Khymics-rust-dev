//! Convert a family of checked unbox edges atomically. IL2CPP may route
//! several unrelated values to one invalid-cast helper, using phis for
//! the object and class. Those phis are private only when *every* edge
//! proves the same kind of failure and the handler has no other effects.
use super::*;
use std::collections::HashMap;

fn scalar_use(g: &Graph, at: usize, kind: u8) -> Option<usize> {
    let word = match kind {
        12 => 0xbd400000,
        13 => 0xfd400000,
        _ => return None,
    };
    first_use(g, at, 1, word)
}
fn first_use(g: &Graph, at: usize, uses: u32, word: u32) -> Option<usize> {
    let call = g.steps.get(at)?;
    let ptr = call.written(0)?;
    if g.uses[ptr as usize] != uses {
        return None;
    }
    let mem = call.written(MEM)?;
    let mut b = g.blocks.partition_point(|b| b.ops.end <= at);
    for (i, s) in g.steps.iter().enumerate().skip(at + 1).take(12) {
        if i == g.blocks[b].ops.end {
            let next = g.blocks.get(b + 1)?;
            if next.preds.as_slice() != [b]
                || !next.phis.is_empty()
                || !g.blocks[b].edges.contains(&next.start)
            {
                return None;
            }
            b += 1;
        }
        if s.read(0) == Some(ptr) {
            return (s.ins.word & !31 == word && s.read(MEM) == Some(mem)).then_some(i);
        }
        if s.written(MEM).is_some() || !matches!(s.ins.flow, Flow::Next | Flow::Conditional(_)) {
            return None;
        }
    }
    None
}

struct Transfer {
    load: usize,
    store: usize,
    array: Id,
    offset: i64,
}
fn transfer(g: &Graph, at: usize, size: i64) -> Option<Transfer> {
    let (word, uses, width) = match size {
        8 => (0xfd400000, 1, 8),
        12 => (0xfd400000, 2, 8),
        16 => (0x3dc00000, 1, 16),
        _ => return None,
    };
    let load = first_use(g, at, uses, word)?;
    let pair = &g.steps[load];
    let r = V0 + (pair.ins.word & 31) as u8;
    let id = pair.written(r)?;
    let store = load + uses as usize;
    let write = g.steps.get(store)?;
    let b = g.blocks.partition_point(|b| b.ops.end <= load);
    if !g.blocks[b].ops.contains(&store)
        || g.uses[id as usize] != 1
        || write.read(r) != Some(id)
        || !matches!(write.ins.mnemonic.as_str(), "str" | "stur")
        || crate::stack::layout(&write.ins)? != (width, 1)
        || write.read(MEM) != pair.read(MEM)
    {
        return None;
    }
    if size == 12 {
        let tail = &g.steps[load + 1];
        if tail.ins.word & !31 != 0xbd400800
            || tail.read(0) != pair.read(0)
            || tail.read(MEM) != pair.read(MEM)
        {
            return None;
        }
    }
    let mem = write.ins.memory.as_ref()?;
    let array = write.read(reg(&mem.base)?)?;
    if mem.index.is_some() || mem.writeback || mem.post_index {
        return None;
    }
    Some(Transfer {
        load,
        store,
        array,
        offset: mem.offset,
    })
}

struct Target {
    array: Id,
    index: i64,
    at: usize,
    name: String,
    fields: Vec<String>,
}
fn record(w: &Writer<'_>, call: usize, ty: i32) -> Option<(usize, Target)> {
    let m = w.model;
    let t = m.info(ty as u32)?;
    if t.kind != 0x11 || t.by_ref {
        return None;
    }
    let size = crate::layout::width(m, t)?;
    let (bits, count) = m.hfa(ty)?;
    if i64::from(bits) * i64::from(count) != size * 8 || !crate::layout::complete_value(m, t, size)
    {
        return None;
    }
    let Transfer {
        array,
        load,
        store,
        offset,
    } = transfer(w.g, call, size)?;
    let elem = m
        .native
        .type_at(w.analysis.array_element_address(m, array)?)?;
    let bytes = offset.checked_sub(32)?;
    if elem.kind != t.kind || elem.by_ref || elem.data != t.data || bytes < 0 || bytes % size != 0 {
        return None;
    }
    let fields = if size == 12 {
        let names = m.writable_hfa_members(ty, true)?;
        if names.len() != 3 {
            return None;
        }
        names
    } else {
        vec![]
    };
    Some((
        store,
        Target {
            array,
            index: bytes / size,
            at: load,
            name: m.closed_type(ty)?,
            fields,
        },
    ))
}

enum Action {
    Capture(Id, String),
    Last(usize, String),
    Write(Target),
    Skip,
    Test(Id, String),
    Fail,
    Read(Id, String),
}
#[derive(Default)]
pub(in crate::emit) struct Plan(HashMap<usize, Action>);

struct Check {
    branch: usize,
    object: Id,
    name: String,
    scalar: Option<(usize, usize)>,
    record: Option<(usize, usize, Target)>,
}

fn arm(w: &Writer<'_>, fail: usize, head: usize) -> Option<Check> {
    let g = w.g;
    let bad = &g.blocks[fail];
    let raise = &g.steps[bad.ops.start];
    let pre = &g.blocks[head];
    let [error, next] = pre.edges[..] else {
        return None;
    };
    if error != bad.start || next == error || pre.ops.len() < 6 {
        return None;
    }
    let idx = *g.index.get(&next)?;
    let good = &g.blocks[idx];
    if good.preds.as_slice() != [head] || idx == 0 || !good.phis.is_empty() {
        return None;
    }
    let call = &g.steps[good.ops.start];
    let Flow::Call(target) = call.ins.flow else {
        return None;
    };
    let h = w.model.helpers.get(&target)?;
    if h.name != "il2cpp_object_unbox" || h.args != 1 || !h.returns {
        return None;
    }
    let obj = call.read(0)?;
    let ops = &g.steps[pre.ops.clone()];
    let ty = crate::infer::unbox_guard(ops, obj, call.read(MEM)?)?;
    let edge = |r| -> Option<Id> {
        let id = raise.read(r)?;
        if let Some(phi) = bad.phis.iter().find(|p| p.id == id) {
            return Some(phi.args.iter().find(|p| p.0 == Some(head))?.1);
        }
        Some(id)
    };
    if edge(0)? != obj || edge(1)? != ty {
        return None;
    }
    // Never turn a null dereference into InvalidCastException.
    let [entry] = pre.preds[..] else { return None };
    let entry = &g.blocks[entry];
    let cbz = &g.steps[entry.ops.end - 1];
    if cbz.ins.word & 0xff00001f != 0xb4000000
        || cbz.read(0)? != obj
        || entry.edges.len() != 2
        || entry.edges[1] != pre.start
        || entry.edges[0] == pre.start
        || pre
            .ops
            .clone()
            .take(pre.ops.len() - 6)
            .any(|i| g.steps[i].written(MEM).is_some())
    {
        return None;
    }
    let start = pre.ops.end - 6;
    for (n, count) in [1, 2, 1, 1, 1].into_iter().enumerate() {
        let [(_, id)] = g.steps[start + n].outputs[..] else {
            return None;
        };
        if g.uses[id as usize] != count {
            return None;
        }
    }
    let t = w.fixed_class(ty)?;
    let info = w.model.info(t as u32)?;
    // Enum and integer element classes may coincide. Only accept
    // non-generic, non-enum records and floating point primitives.
    match info.kind {
        12 | 13 => (),
        0x11 => {
            let d = w.model.md.types.get(info.definition? as usize)?;
            if d.bitfield & 3 != 1 || d.generic_container >= 0 || d.flags & 0x10 != 0 {
                return None;
            }
        }
        _ => return None,
    }
    Some(Check {
        branch: pre.ops.end - 1,
        object: obj,
        name: w.model.closed_type(t)?,
        record: record(w, good.ops.start, t).map(|(store, dst)| (good.ops.start, store, dst)),
        scalar: scalar_use(g, good.ops.start, info.kind).map(|i| (good.ops.start, i)),
    })
}

impl Plan {
    pub(in crate::emit) fn build(w: &mut Writer<'_>, protected: bool) -> Self {
        let mut actions = HashMap::new();
        if protected
            || w.model.keep_fallthrough
            || !matches!(w.model.md.version, 24 | 27 | 29 | 31 | 39)
        {
            return Self(actions);
        }
        let g = w.g;
        for (i, b) in g.blocks.iter().enumerate() {
            if i == 0
                || b.ops.len() != 1
                || !b.edges.is_empty()
                || b.preds.is_empty()
                || b.preds.len() > 64
            {
                continue;
            }
            let s = &g.steps[b.ops.start];
            let Flow::Call(pc) = s.ins.flow else { continue };
            if !w.model.helpers.get(&pc).is_some_and(|h| {
                h.name == "il2cpp_codegen_raise_invalid_cast_exception"
                    && h.noreturn()
                    && h.args == 2
            }) || b.phis.iter().any(|p| {
                p.reg != MEM
                    && (p.reg > 1 || s.read(p.reg) != Some(p.id) || g.uses[p.id as usize] != 1)
            }) {
                continue;
            }
            let Some(checks) = b
                .preds
                .iter()
                .map(|&pred| arm(w, i, pred))
                .collect::<Option<Vec<_>>>()
            else {
                continue;
            };
            for p in &b.phis {
                if p.reg != MEM {
                    w.values[p.id as usize].clear();
                }
            }
            actions.insert(b.ops.start, Action::Fail);
            for c in checks {
                for j in c.branch - 5..c.branch {
                    actions.insert(j, Action::Skip);
                }
                if let Some((call, store, target)) = c.record {
                    actions.insert(call, Action::Skip);
                    actions.insert(target.at, Action::Capture(c.object, c.name.clone()));
                    if let Some(tail) = target.fields.get(2) {
                        actions.insert(target.at + 1, Action::Last(target.at, tail.clone()));
                    }
                    actions.insert(store, Action::Write(target));
                }
                if let Some((call, load)) = c.scalar {
                    actions.insert(call, Action::Skip);
                    actions.insert(load, Action::Read(c.object, c.name.clone()));
                }
                actions.insert(c.branch, Action::Test(c.object, c.name));
            }
        }
        if !actions.is_empty() {
            // Only propagate a single precision lane when every incoming
            // SSA definition is itself a proven typed read.
            let scalars = actions
                .iter()
                .filter_map(|(&i, action)| {
                    if matches!(action, Action::Last(..))
                        || matches!(action,Action::Read(_,ty) if ty=="float")
                    {
                        let op = &g.steps[i];
                        op.written(V0 + (op.ins.word & 31) as Reg)
                    } else {
                        None
                    }
                })
                .collect::<std::collections::HashSet<_>>();
            for p in g.blocks.iter().flat_map(|b| &b.phis) {
                if !p.args.is_empty()
                    && p.args
                        .iter()
                        .all(|(from, id)| from.is_some() && scalars.contains(id))
                {
                    w.place_types.insert(p.id, "float".into());
                }
            }
        }
        Self(actions)
    }
    pub(in crate::emit) fn emit(&self, w: &mut Writer<'_>, i: usize, c: &mut Code) -> bool {
        let Some(a) = self.0.get(&i) else {
            return false;
        };
        match a {
            Action::Capture(id, ty) => {
                let _ = writeln!(w.decls, "    {ty} __unboxed{i};");
                c.body.push(format!(
                    "__unboxed{i} = ({ty})(object)({});",
                    w.values[*id as usize]
                ));
            }
            Action::Last(load, field) => {
                let s = &w.g.steps[i];
                let r = V0 + (s.ins.word & 31) as Reg;
                w.assign_value(s, r, format!("__unboxed{load}.{field}"), Some("float"), c);
            }
            Action::Write(t) => {
                let slot = format!(
                    "(({}[])(object)({}))[{}]",
                    t.name, w.values[t.array as usize], t.index
                );
                if t.fields.is_empty() {
                    c.body.push(format!("{slot} = __unboxed{};", t.at));
                } else {
                    for field in &t.fields[..2] {
                        c.body
                            .push(format!("{slot}.{field} = __unboxed{}.{field};", t.at));
                    }
                }
            }
            Action::Skip => (),
            Action::Fail => c.exit = Some("throw new System.InvalidCastException();".into()),
            Action::Test(id, ty) => {
                c.condition = Some(format!("(object)({}) is not {ty}", w.values[*id as usize]))
            }
            Action::Read(id, ty) => {
                let s = &w.g.steps[i];
                let r = V0 + (s.ins.word & 31) as Reg;
                w.assign_value(
                    s,
                    r,
                    format!("({ty})(object)({})", w.values[*id as usize]),
                    Some(ty),
                    c,
                );
            }
        }
        true
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn a_box_pointer_is_not_a_value_and_must_not_escape() {
        let read = |extra: u32, load: u32| {
            let bytes = [0x94000040, extra, load, 0xd65f03c0]
                .into_iter()
                .flat_map(u32::to_le_bytes)
                .collect::<Vec<_>>();
            let g = Graph::build(0x1000, &bytes, |_| 1, 1 << 32).unwrap();
            scalar_use(&g, 0, 12)
        };
        let nop = 0xd503201f;
        assert_eq!(read(nop, 0xbd400000), Some(2));
        assert_eq!(read(0xaa0003e1, 0xbd400000), None);
        assert_eq!(read(0xb9000022, 0xbd400000), None);
        assert_eq!(read(nop, 0xbd400400), None);
        assert_eq!(read(nop, 0xb9400000), None);
        assert_eq!(read(nop, 0xfd400000), None);
    }
}

#[cfg(test)]
mod record_tests {
    use super::*;
    #[test]
    fn whole_register_transfer_has_to_reach_one_same_width_write() {
        let check = |write, extra| {
            let bytes = [0x94000040u32, 0x3dc00000, write, extra, 0xd65f03c0]
                .into_iter()
                .flat_map(u32::to_le_bytes)
                .collect::<Vec<_>>();
            let g = Graph::build(0x1000, &bytes, |_| 1, 0).unwrap();
            transfer(&g, 0, 16).is_some()
        };
        let nop = 0xd503201f;
        assert!(check(0x3d800aa0, nop));
        assert!(!check(0x3d800aa1, nop)); // different Q register
        assert!(!check(0xfd0012a0, nop)); // only half
        assert!(!check(0x3d800aa0, 0x3d800ac0)); // second consumer
        assert!(!check(0x3d800aa0, 0xf9400001)); // escaped pointer
    }
}
