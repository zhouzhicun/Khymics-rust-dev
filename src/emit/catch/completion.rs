//! A protected region with two distinct returns. Suspension restores the
//! frame immediately. Both completion paths write the same state and call
//! a method on the same embedded value, outside the protected region.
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

struct Completion {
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
    for (&w, &r) in rest.iter().zip(end[..rest.len()].iter().rev()) {
        if r != w | 0x400000 {
            return None;
        }
        let (offset, len, bits) = if w & 0xffc003ff == 0xf90003fe {
            ((w >> 10 & 4095) * 8, 8, 1 << 30)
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

fn actions(
    m: &Model<'_>,
    id: usize,
    slot: &Completion,
    success: u64,
    failure: u64,
    wrapper: &Wrapper<'_>,
) -> Option<(String, String)> {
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
    let set = format!("this.{state} = {};", slot.value);
    Some((
        format!("{set}\n    this.{member}.{ok}();"),
        format!("{set}\n        this.{member}.{err}(__caught);"),
    ))
}

fn checked_region(
    g: &Graph,
    stack: &crate::stack::Plan,
    eh: &ExceptionGraph,
    slot: &Completion,
    done: usize,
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
            if s.written(car).is_some() && i != done {
                if i != 0
                    || held.is_some()
                    || s.ins.word != 0xaa0003e0 | slot.carrier
                    || s.read(0) != Some(0)
                {
                    return None;
                }
                held = s.written(car);
            }
            if i == done || i < 2 {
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
    if edges.next().is_some() || g.steps[g.blocks[done].ops.start + 1].read(car) != Some(held?) {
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
        let common = [word(2)?, word(3)?, word(4)?];
        let slot = Completion::parse(common)?;
        if d.writes & (1 << slot.carrier) != 0
            || slot.carrier == a.saved
            || word(5)? != 0xaa0003e1 | (a.saved << 16)
            || word(6)? != 0xaa1f03e2
        {
            return None;
        }
        let failure = destination(pc + 28, word(7)?, true)?;
        if w.site(pc + 28)?.landing_pad.is_some() {
            return None;
        }
        let join = destination(pc + 32, word(8)?, false)?;
        let ep = *g.index.get(&join)?;
        let done = ep.checked_sub(1)?;
        if done <= 2 || g.blocks[done].edges != [join] || !g.blocks[ep].edges.is_empty() {
            return None;
        }
        let ops = &g.steps[g.blocks[done].ops.clone()];
        let [value, b, c, null, call] = ops else {
            return None;
        };
        if [value.ins.word, b.ins.word, c.ins.word] != common
            || null.ins.word != 0xaa1f03e1
            || call.ins.pc + 4 != join
        {
            return None;
        }
        let Flow::Call(success) = call.ins.flow else {
            return None;
        };
        let mask = checked_region(g, &self.stack, eh, &slot, done, ep)?;
        if mask & (1 << a.saved) == 0 || d.writes & !(mask | 0x3ffff) != 0 {
            return None;
        }
        let (normal, caught) = actions(self.model, self.id, &slot, success, failure, &w)?;
        let (prefix, body) =
            cleanup::completion(g, codes, &self.values, overrides, &self.lookup, done)?;
        let mut out = prefix;
        if !out.is_empty() && !out.ends_with('\n') {
            out.push('\n');
        }
        out.push_str("    try\n    {\n");
        for line in body.lines() {
            out.push_str("    ");
            out.push_str(line);
            out.push('\n');
        }
        out.push_str(&format!("    }}\n    catch (global::System.Exception __caught)\n    {{\n        {caught}\n        return;\n    }}\n    {normal}\n    return;"));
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
            checked_region(&g, &plan, &eh, &slot, 3, 4)?;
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
                3,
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
}
