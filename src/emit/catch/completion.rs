//! A protected region with two distinct returns. Suspension restores the
//! frame immediately. Both completion paths write the same state and call
//! a method on the same embedded value, outside the protected region.
mod guarded;
use super::{PAIR, RET, saved};
use crate::{
    arm64::Flow,
    emit::Writer,
    graph::{
        Graph, SP, Step,
        exception::{Detached, ExceptionGraph, Wrapper},
    },
    helpers::destination,
    model::{Model, ident},
    structure::{Code, EdgeValues, cleanup},
};

#[derive(Clone, Copy)]
struct Clear {
    offset: i64,
    barrier: u64,
}

struct Completion {
    clear: Option<Clear>,
    carrier: u32,
    offset: i64,
    value: i32,
}

impl Completion {
    // MOVN Wt, #n; STR Wt,[Xr],#field; MOV X0,Xr. The post-index
    // changes Xr, so both the state store and the call must be terminal.
    fn parse([value, store, copy]: [u32; 3]) -> Option<Self> {
        let source = value & 31;
        let carrier = store >> 5 & 31;
        let offset = i64::from(store >> 12 & 511);
        if value & 0xffe00000 != 0x12800000
            || source > 17
            || store & 0xffe00c1f != 0xb8000400 | source
            || !(19..=28).contains(&carrier)
            || !(4..256).contains(&offset)
            || copy != 0xaa0003e0 | carrier << 16
        {
            return None;
        }
        Some(Self {
            clear: None,
            carrier,
            offset,
            value: !((value >> 5 & 65535) as i32),
        })
    }
}

// Match paired restores and an optional singleton. Local storage below
// the saved registers is fine. Overlapping save slots are not.
#[derive(Debug, PartialEq)]
struct Frame {
    bytes: i64,
    saved: u32,
    slots: u64,
}

impl Frame {
    fn local(&self, offset: i64, len: i64) -> bool {
        let Some(end) = offset.checked_add(len) else {
            return false;
        };
        offset >= 0
            && len > 0
            && end <= self.bytes
            && (offset / 8..=(end - 1) / 8).all(|i| self.slots & (1 << i) == 0)
    }
}

fn frame(start: &[u32], end: &[u32]) -> Option<Frame> {
    if start.len() + 1 != end.len() || end.last() != Some(&RET) {
        return None;
    }
    let (&first, rest) = start.split_first()?;
    let (bytes, mut mask, mut top, pop) = if first & 0xffc003ff == 0xd10003ff {
        ((first >> 10) & 4095, 0, 0, first ^ 0x40000000)
    } else if first & 0xffe00fff == 0xf8000ffe {
        let n = 512 - (first >> 12 & 511);
        if n >= 256 {
            return None;
        }
        (n, 1 << 30, 8, 0xf84007fe | n << 12)
    } else if first & !PAIR & !(127 << 15) == 0xa98003e0 {
        let n = 128 - (first >> 15 & 127);
        if n >= 64 {
            return None;
        }
        (
            n * 8,
            saved(first)?,
            16,
            0xa8c003e0 | n << 15 | (first & PAIR),
        )
    } else {
        return None;
    };
    if end[rest.len()] != pop || bytes == 0 || bytes > 512 || bytes % 16 != 0 {
        return None;
    }
    let mut slots = (1u64 << (top / 8)) - 1;
    // ABI low lanes of V8..V15 are saved separately from X8..X15.
    let mut fp = 0u8;
    for (&w, &r) in rest.iter().zip(end[..rest.len()].iter().rev()) {
        if r != w | 0x400000 {
            return None;
        }
        let (offset, len, bits) = if w & 0xffc003ff == 0xf90003fe {
            ((w >> 10 & 4095) * 8, 8, 1 << 30)
        } else if w & 0xffc003f8 == 0xfd0003e8 {
            let bit = 1u8 << (w & 7);
            if fp & bit != 0 {
                return None;
            }
            fp |= bit;
            ((w >> 10 & 4095) * 8, 8, 0)
        } else if w & 0xffe003e0 == 0xa90003e0 {
            ((w >> 15 & 63) * 8, 16, saved(w)?)
        } else {
            return None;
        };
        if offset < top || offset + len > bytes || mask & bits != 0 {
            return None;
        }
        slots |= ((1u64 << (len / 8)) - 1) << (offset / 8);
        top = offset + len;
        mask |= bits;
    }
    (mask & (1 << 30) != 0).then_some(Frame {
        bytes: bytes.into(),
        saved: mask,
        slots,
    })
}

fn method(m: &Model<'_>, target: u64, owner: u32, exception: bool) -> Option<String> {
    let f = m.md.methods.get(m.unique(target)?)?;
    let ret = m.info(f.return_type as u32)?;
    if f.declaring_type != owner
        || f.flags & 0x457 != 6
        || f.generic_container != -1
        || f.parameters.len() != usize::from(exception)
        || ret.kind != 1
        || ret.by_ref
        || f.name.starts_with('.')
    {
        return None;
    }
    let name = ident(&f.name);
    (name == f.name).then_some(name)
}

struct Actions {
    clear: Option<String>,
    state: String,
    success: String,
    failure: String,
    original_call: String,
}

impl Actions {
    // In a shared block the protected prefix has already been emitted.
    // Remove only the two independently verified completion statements.
    fn prefix(&self, code: &Code) -> Option<Code> {
        let [before @ .., state, call] = code.body.as_slice() else {
            return None;
        };
        if state != &self.state
            || call != &self.original_call
            || code.condition.is_some()
            || code.switch.is_some()
            || code.exit.is_some()
            || code.class_guard
            || code.metadata_guard
            || !code.external.is_empty()
        {
            return None;
        }
        Some(Code {
            body: before.to_vec(),
            ..Code::default()
        })
    }
}

fn actions(
    m: &Model<'_>,
    id: usize,
    slot: &Completion,
    success: u64,
    failure: u64,
    wrapper: &Wrapper<'_>,
) -> Option<Actions> {
    let f = m.md.methods.get(id)?;
    let ret = m.info(f.return_type as u32)?;
    let ty = m.typedef(f.declaring_type);
    if !f.parameters.is_empty()
        || f.flags & 16 != 0
        || f.generic_container != -1
        || ret.by_ref
        || ret.kind != 1
        || f.name.starts_with('.')
        || ty.generic_container != -1
        || ty.bitfield & 3 != 1
        || ty.flags & 0x18 == 0x10
        || ty.field_count > 512
    {
        return None;
    }
    let fields = crate::layout::fields(m, ty.byval_type)?;
    let field = |offset: i64| {
        let mut candidates = fields
            .iter()
            .filter(|a| !a.is_static && a.offset == 16 + offset);
        let a = candidates.next()?;
        let info = m.info(a.ty as u32)?;
        if candidates.next().is_some() || info.by_ref || info.attributes & 0x70 != 0 {
            return None;
        }
        let name = ident(&m.md.fields.get(a.number)?.name);
        if fields
            .iter()
            .any(|other| other.number != a.number && ident(&m.md.fields[other.number].name) == name)
        {
            return None;
        }
        Some((name, info))
    };
    let (state, int) = field(0)?;
    let (member, receiver) = field(slot.offset)?;
    if int.kind != 8 || receiver.kind != 0x11 {
        return None;
    }
    let owner = receiver.definition?;
    let d = m.md.types.get(owner as usize)?;
    if d.bitfield & 3 != 1 || d.generic_container != -1 {
        return None;
    }
    let ok = method(m, success, owner, false)?;
    let err = method(m, failure, owner, true)?;
    let p = &m.md.methods[m.unique(failure)?].parameters[0];
    wrapper.system_exception(p.type_index as u32)?;
    let clear = if let Some(c) = slot.clear {
        let (name, info) = field(c.offset)?;
        let builder_end = slot
            .offset
            .checked_add(crate::layout::width(m, receiver)?)?;
        if !crate::infer::reference(m, info)
            || c.offset < builder_end
            || crate::layout::width(m, info)? != 8
        {
            return None;
        }
        Some(format!("this.{name} = null;"))
    } else {
        None
    };
    Some(Actions {
        clear,
        state: format!("this.{state} = {};", slot.value),
        success: format!("this.{member}.{ok}();"),
        failure: format!("this.{member}.{err}(__caught);"),
        original_call: format!("(this +{}).{ok}();", slot.offset),
    })
}

// The successful completion can jump over any number of suspension
// paths. Find it by its edge to the proven restore, never by proximity.
// The store index marks the writeback that consumes the receiver;
// either the state store or the optional reference clear.
struct Normal {
    block: usize,
    store: usize,
    call: usize,
    target: u64,
    split: bool,
}

fn normal(g: &Graph, ep: usize, common: [u32; 3]) -> Option<Normal> {
    let exit = &g.blocks[ep];
    let mut found = None;
    for &block in &exit.preds {
        let b = &g.blocks[block];
        if block <= 2 || block >= ep || b.edges != [exit.start] {
            continue;
        }
        let ops = &g.steps[b.ops.clone()];
        let (ops, jump) = match ops.split_last()? {
            (s, rest) if s.ins.flow == Flow::Jump(exit.start) => (rest, true),
            (s, _) if s.ins.pc.checked_add(4) == Some(exit.start) => (ops, false),
            _ => continue,
        };
        let [prefix @ .., store, copy, null, call] = ops else {
            continue;
        };
        let Flow::Call(target) = call.ins.flow else {
            continue;
        };
        if store.ins.word != common[1] || copy.ins.word != common[2] || null.ins.word != 0xaa1f03e1
        {
            continue;
        }
        // A scheduler may interleave effects with the pure MOVN.
        // Match its SSA definition and leave those effects in the try.
        let reg = (common[0] & 31) as u8;
        let source = store.read(reg)?;
        if !prefix
            .iter()
            .any(|s| s.ins.word == common[0] && s.written(reg) == Some(source))
        {
            continue;
        }
        if found.is_some() {
            return None;
        }
        found = Some(Normal {
            block,
            store: b.ops.start + prefix.len(),
            call: b.ops.start + prefix.len() + 3,
            target,
            split: jump || prefix.len() != 1,
        });
    }
    found
}

fn checked_region(
    g: &Graph,
    stack: &crate::stack::Plan,
    eh: &ExceptionGraph,
    slot: &Completion,
    normal: &Normal,
    ep: usize,
) -> Option<u32> {
    let end = &g.blocks[ep];
    let k = end.ops.len().checked_sub(1)?;
    if !(2..=9).contains(&k) || g.blocks[0].ops.len() <= k {
        return None;
    }
    let words = |ops: &[Step]| ops.iter().map(|s| s.ins.word).collect::<Vec<_>>();
    let frame = frame(&words(&g.steps[..k]), &words(&g.steps[end.ops.clone()]))?;
    let mask = frame.saved;
    let car = slot.carrier as u8;
    if mask & (1 << car) == 0 {
        return None;
    }
    if slot.clear.is_some() {
        let copy = &g.steps[normal.call.checked_sub(2)?];
        if mask & (1 << ((copy.ins.word >> 16) & 31)) == 0 {
            return None;
        }
    }
    let mut held = None;
    let mut edges = eh.edges().iter();
    for (i, b) in g.blocks.iter().enumerate() {
        for n in b.ops.clone() {
            let s = &g.steps[n];
            if n < k || i == ep {
                continue;
            }
            if s.written(SP).is_some() {
                return None;
            }
            if let Some(mem) = &s.ins.memory {
                let direct = mem.base == "sp";
                if direct && (mem.index.is_some() || mem.writeback || mem.post_index) {
                    return None;
                }
                let offset = if direct {
                    Some(mem.offset)
                } else {
                    stack
                        .get(&s.ins.pc)
                        .and_then(|x| x.checked_add(frame.bytes))
                };
                if let Some(offset) = offset {
                    let (width, count) = crate::stack::layout(&s.ins)?;
                    if !frame.local(offset, width * count as i64) {
                        return None;
                    }
                }
            }
            if s.written(car).is_some() && n != normal.store {
                if i != 0
                    || held.is_some()
                    || s.ins.word != 0xaa0003e0 | slot.carrier
                    || s.read(0) != Some(0)
                {
                    return None;
                }
                held = s.written(car);
            }
            if i < 2 || (normal.store..=normal.call).contains(&n) {
                continue;
            }
            match s.ins.flow {
                Flow::Call(_) | Flow::CallIndirect if edges.next()?.call == s.ins.pc => {}
                Flow::JumpIndirect if b.switch.is_some() => {}
                Flow::Next | Flow::Conditional(_) | Flow::Jump(_) => {}
                _ => return None,
            }
        }
    }
    if edges.next().is_some() || g.steps[normal.store].read(car) != Some(held?) {
        return None;
    }
    Some(mask)
}

impl Writer<'_> {
    pub(in crate::emit) fn completion_catch(
        &self,
        bytes: &[u8],
        eh: &ExceptionGraph,
        codes: &[Code],
        overrides: &EdgeValues,
    ) -> Option<String> {
        let g = self.g;
        let d = eh.shared_dispatch()?;
        let ExceptionGraph::Decoded { edges, sites, .. } = eh else {
            return None;
        };
        let code = Detached::new(g.steps.first()?.ins.pc, bytes, g);
        let w = Wrapper {
            model: self.model,
            code: &code,
            sites,
        };
        let a = w.accepted(&d, &sites[edges.first()?.site].actions, |_| None)?;
        let pc = a.pc;
        let word = |i: u64| code.word(pc + i * 4);
        if a.object
            || word(0)? != 0xf9400000 | (a.saved << 5) | a.saved
            || w.site(pc + 4)?.landing_pad.is_some()
        {
            return None;
        }
        w.call(pc + 4, "__cxa_end_catch")?;
        // Some builders require a runtime class-initialization guard on
        // both exits. The accepted path and the normal path must identify
        // the same concrete class and the same embedded receiver.
        let clear = if word(3)? & 0xffe0_ffff == 0xaa00_03e0 {
            Some(guarded::clear(&w, pc + 12)?)
        } else {
            None
        };
        let extra = if clear.is_some() { 4 } else { 0 };
        let (guard, delta) = if word(4 + extra)? & 0x9f00_001f == 0x9000_0000 {
            let start = pc + 16 + extra * 4;
            let ty = w.initialized_type(start)?;
            super::whole::initializer(&w, start, ty, start + 36)?;
            (Some(ty), 6 + extra)
        } else if clear.is_none() {
            (None, 0)
        } else {
            return None;
        };
        let common = [
            word(2)?,
            word(3 + u64::from(clear.is_some()))?,
            word(4 + delta)?,
        ];
        let mut slot = Completion::parse(common)?;
        slot.clear = clear;
        if clear.is_some() && word(3)? != common[2] {
            return None;
        }
        if d.writes & (1 << slot.carrier) != 0
            || slot.carrier == a.saved
            || word(5 + delta)? != 0xaa0003e1 | (a.saved << 16)
            || word(6 + delta)? != 0xaa1f03e2
        {
            return None;
        }
        let tail = pc + delta * 4;
        let failure = destination(tail + 28, word(7 + delta)?, true)?;
        if w.site(tail + 28)?.landing_pad.is_some() {
            return None;
        }
        let join = destination(tail + 32, word(8 + delta)?, false)?;
        let ep = *g.index.get(&join)?;
        if !g.blocks[ep].edges.is_empty() {
            return None;
        }
        let normal = if guard.is_some() {
            let n = guarded::normal(g, ep, common, self.model.class_init_offset?, clear)?;
            if clear.is_some() && w.site(g.steps[n.store + 3].ins.pc)?.landing_pad.is_some() {
                return None;
            }
            n
        } else {
            normal(g, ep, common)?
        };
        if w.site(g.steps[normal.call].ins.pc)?.landing_pad.is_some() {
            return None;
        }
        let mask = checked_region(g, &self.stack, eh, &slot, &normal, ep)?;
        if mask & (1 << a.saved) == 0 || d.writes & !(mask | 0x3ffff) != 0 {
            return None;
        }
        let actions = actions(self.model, self.id, &slot, normal.target, failure, &w)?;
        let done = normal.block;
        let restore = &codes[ep].body;
        let mut initializer = None;
        let mut kept = if let Some(ty) = guard {
            let (body, invoke) = guarded::prefix(self, &normal, &w, &actions, codes, ty)?;
            initializer = Some(invoke);
            body
        } else if normal.split || !restore.is_empty() {
            actions.prefix(&codes[done])?
        } else {
            Code::default()
        };
        if !restore.is_empty() {
            if self.decls.contains("__completed") {
                return None;
            }
            kept.body.push("__completed = true;".into());
        }
        let tail = if guard.is_some() { done + 2 } else { done };
        let (prefix, body) = cleanup::completion(
            g,
            codes,
            &self.values,
            overrides,
            &self.lookup,
            done..=tail,
            &kept,
        )?;
        let setup = |indent: &str| {
            let mut out = String::new();
            for stmt in actions.clear.iter().chain(&initializer) {
                out.push_str(stmt);
                out.push('\n');
                out.push_str(indent);
            }
            out
        };
        let init = setup("        ");
        let Actions {
            state,
            success,
            failure,
            ..
        } = actions;
        let mut out = prefix;
        if !out.is_empty() && !out.ends_with('\n') {
            out.push('\n');
        }
        if !restore.is_empty() {
            out.push_str("    bool __completed = false;\n");
        }
        out.push_str("    try\n    {\n");
        for line in body.lines() {
            out.push_str("    ");
            out.push_str(line);
            out.push('\n');
        }
        out.push_str(&format!("    }}\n    catch (global::System.Exception __caught)\n    {{\n        {state}\n        {init}{failure}\n"));
        if restore.is_empty() {
            let plain = setup("    ");
            out.push_str(&format!(
                "        return;\n    }}\n    {state}\n    {plain}{success}\n"
            ));
        } else {
            // Keep even an explicit ABI reload once, after suspension,
            // ordinary completion or handled failure, outside the try.
            out.push_str(&format!(
                "    }}\n    if (__completed)\n    {{\n        {state}\n        {init}{success}\n    }}\n"
            ));
            for line in restore {
                out.push_str(&format!("    {line}\n"));
            }
        }
        out.push_str("    return;");
        Some(out)
    }
}
#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn completion_receiver_is_advanced_by_exactly_the_field_displacement() {
        let words = [0x12800028, 0xb8008668, 0xaa1303e0];
        let slot = Completion::parse(words).unwrap();
        assert_eq!((slot.carrier, slot.offset, slot.value), (19, 8, -2));
        for (i, w) in [
            (0, 0x12800029),
            (0, 0x92800028),
            (1, 0xb9000668),
            (1, 0xb81f8668),
            (1, 0xf8008668),
            (1, 0xb8008673),
            (2, 0xaa1403e0),
            (2, 0x2a1303e0),
        ] {
            let mut bad = words;
            bad[i] = w;
            assert!(Completion::parse(bad).is_none(), "{i} {w:x}");
        }
        assert!(Completion::parse([0x12800033, 0xb8008673, 0xaa1303e0]).is_none());
    }

    #[test]
    fn return_frame_restores_only_the_saved_nonvolatiles() {
        let start = [0xd10103ff, 0xf9000bfe, 0xa90257f6, 0xa9034ff4];
        let end = [0xa9434ff4, 0xa94257f6, 0xf9400bfe, 0x910103ff, RET];
        let want = (1 << 30) | (15 << 19);
        let f = frame(&start, &end).unwrap();
        assert_eq!(f.saved, want);
        assert!(f.local(0, 16) && f.local(24, 8));
        assert!(
            !f.local(12, 8)
                && !f.local(15, 2)
                && !f.local(32, 4)
                && !f.local(-1, 4)
                && !f.local(60, 8)
        );
        let mut negative = start;
        let mut negative_end = end;
        negative[2] ^= 1 << 21;
        negative_end[1] ^= 1 << 21;
        assert!(frame(&negative, &negative_end).is_none());
        for i in 0..end.len() {
            let mut bad = end;
            bad[i] ^= 1;
            assert_eq!(frame(&start, &bad), None);
        }
        assert!(frame(&start[..3], &end).is_none());
        let overlap = [0xd10103ff, 0xf90013fe, 0xa90257f6, 0xa9034ff4];
        let mut bad = end;
        bad[2] = 0xf94013fe;
        assert!(frame(&overlap, &bad).is_none());
        assert!(frame(&[0xf81e0ffe, 0xa9014ff4], &[0xa9414ff4, 0xf84207fe, RET]).is_some());
    }

    #[test]
    fn exceptional_transfers_must_match_the_entire_region() {
        use crate::graph::exception::ExceptionEdge;
        let words = [
            0xf81e0ffe, 0xa9014ff4, 0xaa0003f3, 0xb5000041, 0xd503201f, 0x94000400, 0xb40000c0,
            0x12800028, 0xb8008668, 0xaa1303e0, 0xaa1f03e1, 0x94000400, 0xa9414ff4, 0xf84207fe,
            RET,
        ];
        let run = |init: u32, sites: &[usize], straddle: bool| {
            let mut data = words;
            data[4] = init;
            let bytes = data
                .into_iter()
                .flat_map(u32::to_le_bytes)
                .collect::<Vec<_>>();
            let g = Graph::build(0x1000, &bytes, |_| 0, 0).unwrap();
            let eh = ExceptionGraph::Decoded {
                sites: vec![],
                dispatches: vec![],
                handler: None,
                edges: sites
                    .iter()
                    .map(|i| ExceptionEdge {
                        call: 0x1000 + 4 * (*i as u64),
                        site: 0,
                        landing_pad: 0x1100,
                    })
                    .collect(),
            };
            let slot = Completion::parse([words[7], words[8], words[9]])?;
            assert_eq!(g.blocks.len(), 5);
            let plan = crate::stack::Plan::new(&g, |_| None);
            let normal = normal(&g, 4, [words[7], words[8], words[9]])?;
            checked_region(&g, &plan, &eh, &slot, &normal, 4)?;
            let mut codes = vec![Code::default(); 5];
            codes[0].condition = Some("ready".into());
            codes[1].body.push("Initialize();".into());
            codes[1].metadata_guard = straddle;
            codes[2].body.push("Execute();".into());
            codes[2].condition = Some("suspended".into());
            codes[3].body.push("Complete();".into());
            codes[4].exit = Some("return;".into());
            let values = vec![String::from("v"); g.uses.len()];
            cleanup::completion(
                &g,
                &codes,
                &values,
                &EdgeValues::new(),
                &Default::default(),
                3..=3,
                &Code::default(),
            )
        };
        let (prefix, body) = run(words[4], &[5], false).unwrap();
        assert!(prefix.contains("Initialize();") && !prefix.contains("Execute();"));
        assert!(
            body.contains("Execute();")
                && body.contains("return;")
                && !body.contains("Complete();")
        );
        assert!(run(words[4], &[5], true).is_none());
        for bad in [&[][..], &[5, 11], &[4], &[11]] {
            assert!(run(words[4], bad, false).is_none());
        }
        assert!(run(0xaa0103f3, &[5], false).is_none());
        assert!(run(0xf90003e1, &[5], false).is_none());
        assert!(run(0xf9000be1, &[5], false).is_none());
    }
    #[test]
    fn nonadjacent_completion_keeps_protected_effects_and_suspend_edges() {
        use crate::graph::exception::ExceptionEdge;
        const WORDS: [u32; 20] = [
            0xf81e0ffe, 0xa9014ff4, 0xaa0003f3, 0xb5000041, 0xd503201f, 0x94000400, 0xb4000120,
            0x94000400, 0x12800028, 0x3900927f, 0xb8008668, 0xaa1303e0, 0xaa1f03e1, 0x94000400,
            0x14000003, 0x94000400, 0xd503201f, 0xa9414ff4, 0xf84207fe, RET,
        ];
        let run = |change: Option<(usize, u32)>, sites: &[usize], explicit: bool| {
            let mut words = WORDS;
            if let Some((i, w)) = change {
                words[i] = w;
            }
            let bytes = words
                .into_iter()
                .flat_map(u32::to_le_bytes)
                .collect::<Vec<_>>();
            let g = Graph::build(0x1000, &bytes, |_| 0, 0).ok()?;
            let eh = ExceptionGraph::Decoded {
                sites: vec![],
                dispatches: vec![],
                handler: None,
                edges: sites
                    .iter()
                    .map(|i| ExceptionEdge {
                        call: 0x1000 + 4 * (*i as u64),
                        site: 0,
                        landing_pad: 0x1100,
                    })
                    .collect(),
            };
            let common = [WORDS[8], WORDS[10], WORDS[11]];
            let slot = Completion::parse(common)?;
            let ep = *g.index.get(&0x1044)?;
            let normal = normal(&g, ep, common)?;
            let stack = crate::stack::Plan::new(&g, |_| None);
            checked_region(&g, &stack, &eh, &slot, &normal, ep)?;
            let a = Actions {
                clear: None,
                state: "this.state = -2;".into(),
                success: "this.slot.Ok();".into(),
                failure: "this.slot.Fail(__caught);".into(),
                original_call: "(this +8).Ok();".into(),
            };
            assert!(normal.split && normal.block == 3 && ep == 5);
            let mut codes = vec![Code::default(); 6];
            codes[0].condition = Some("ready".into());
            codes[1].body.push("Initialize();".into());
            codes[2].body.push("Run();".into());
            codes[2].condition = Some("pending".into());
            codes[3].body = vec![
                "Hide();".into(),
                "this.flag = false;".into(),
                a.state.clone(),
                a.original_call.clone(),
            ];
            codes[4].body.push("Suspend();".into());
            codes[5].exit = Some("return;".into());
            let mut kept = a.prefix(&codes[3])?;
            if explicit {
                kept.body.push("__completed = true;".into());
                codes[5].body.push("Restore();".into());
            }
            let values = vec![String::from("v"); g.uses.len()];
            cleanup::completion(
                &g,
                &codes,
                &values,
                &EdgeValues::new(),
                &Default::default(),
                3..=3,
                &kept,
            )
        };
        let calls = [5, 7, 15];
        for explicit in [true, false] {
            let (head, body) = run(None, &calls, explicit).unwrap();
            assert!(head.contains("Initialize();") && !head.contains("Run();"));
            for effect in ["Run();", "Hide();", "this.flag = false;", "Suspend();"] {
                assert_eq!(body.matches(effect).count(), 1, "{body}");
            }
            assert!(!body.contains("Ok();") && !body.contains("Restore();"));
            assert_eq!(body.contains("__completed = true;"), explicit);
            assert_eq!(body.contains("return;"), !explicit);
        }
        for bad in [&[5, 7][..], &[5, 15], &[5, 7, 13, 15], &[4, 5, 7, 15]] {
            assert!(run(None, bad, true).is_none());
        }
        for change in [
            (9, 0x52800008),
            (9, 0xaa0103f3),
            (10, 0xb800c668),
            (11, 0xaa1403e0),
            (12, 0xaa1f03e0),
            (14, 0x14000004),
        ] {
            assert!(run(Some(change), &calls, true).is_none(), "{change:?}");
        }
    }

    #[test]
    fn shared_block_requires_the_exact_emitted_suffix() {
        let a = Actions {
            clear: None,
            state: "this.state = -2;".into(),
            success: "this.slot.Ok();".into(),
            failure: "this.slot.Fail(__caught);".into(),
            original_call: "(this +8).Ok();".into(),
        };
        let mut code = Code {
            body: vec!["Work();".into(), a.state.clone(), a.original_call.clone()],
            ..Code::default()
        };
        assert_eq!(a.prefix(&code).unwrap().body, ["Work();"]);
        code.body.push("More();".into());
        assert!(a.prefix(&code).is_none());
        code.body.pop();
        code.body[1] = "this.state = -1;".into();
        assert!(a.prefix(&code).is_none());
        code.body[1] = a.state.clone();
        code.body[2] = "(this +16).Ok();".into();
        assert!(a.prefix(&code).is_none());
        code.body[2] = a.original_call.clone();
        code.class_guard = true;
        assert!(a.prefix(&code).is_none());
    }
    #[test]
    fn scalar_lane_save_must_be_disjoint_and_restored_exactly() {
        let start = [0xd10103ff, 0xfd000be8, 0xf9000ffe, 0xa9034ff4];
        let end = [0xa9434ff4, 0xf9400ffe, 0xfd400be8, 0x910103ff, RET];
        let f = frame(&start, &end).unwrap();
        assert!(f.local(8, 8) && !f.local(16, 8));
        let mut bad = end;
        bad[2] += 1;
        assert!(frame(&start, &bad).is_none());
        for invalid in [0xfd000be7, 0xfd000bf0, 0xfd000fe8, 0xf9000be8] {
            let mut bad = start;
            let mut pop = end;
            bad[1] = invalid;
            pop[2] = invalid | 0x400000;
            assert!(frame(&bad, &pop).is_none());
        }
    }
}
