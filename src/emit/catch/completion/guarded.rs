//! Match one class-initialization diamond before the completion callback.
//! Both the helper and the callback are outside the user's protected body.
#[cfg(test)]
use super::RET;
use super::{Actions, Clear, Code, Flow, Graph, Normal, Wrapper, Writer};
use crate::graph::{MEM, Step};

// An exceptional exit can clear a lifted reference before publishing
// failure. X0 first receives the old receiver, then a pre-indexed store
// of XZR turns it into the address consumed by the write barrier.
pub(super) fn clear(w: &Wrapper<'_>, pc: u64) -> Option<Clear> {
    let clear = w.code.word(pc + 8)?;
    let offset = i64::from((clear >> 12) & 511);
    let call = pc + 16;
    let barrier = crate::helpers::destination(call, w.code.word(call)?, true)?;
    if clear & 0xffe0_0fff != 0xf800_0c1f
        || !(8..256).contains(&offset)
        || offset % 8 != 0
        || w.code.word(pc + 12)? != 0xaa1f03e1
        || w.site(call)?.landing_pad.is_some()
        || !matches!(
            w.model.helpers.get(&barrier)?.name,
            "il2cpp_codegen_write_barrier" | "il2cpp_codegen_write_barrier_dirty"
        )
    {
        return None;
    }
    Some(Clear { offset, barrier })
}

// On success, a second saved register can carry the post-indexed
// builder address, leaving the original receiver for the null store.
// Return the index that consumes and overwrites the original register.
fn update(prefix: &[Step], copy: &Step, common: [u32; 3], clear: Option<Clear>) -> Option<usize> {
    let owner = (common[1] >> 5) & 31;
    let Some(c) = clear else {
        let [.., value, store] = prefix else {
            return None;
        };
        let r = owner as u8;
        return (value.ins.word == common[0]
            && store.ins.word == common[1]
            && copy.ins.word == common[2]
            && store.written(r)? == copy.read(r)?)
        .then(|| prefix.len() - 1);
    };
    let [.., value, save, state, null, field, zero, call] = prefix else {
        return None;
    };
    let alias = save.ins.word & 31;
    let r = alias as u8;
    if !(19..=28).contains(&alias)
        || alias == owner
        || value.ins.word != common[0]
        || save.ins.word != common[2] | alias
        || state.ins.word != common[1] & !0x3e0 | alias << 5
        || null.ins.word != 0xf8000c1f | u32::try_from(c.offset).ok()? << 12 | owner << 5
        || field.ins.word != common[2]
        || zero.ins.word != 0xaa1f03e1
        || call.ins.flow != Flow::Call(c.barrier)
        || copy.ins.word != 0xaa0003e0 | alias << 16
        || save.read(owner as u8)? != null.read(owner as u8)?
        || state.read(r)? != save.written(r)?
        || state.written(r)? != copy.read(r)?
        || null.written(owner as u8)? != field.read(owner as u8)?
    {
        return None;
    }
    Some(prefix.len() - 4)
}

pub(super) fn normal(
    g: &Graph,
    ep: usize,
    common: [u32; 3],
    offset: i64,
    clear: Option<Clear>,
) -> Option<Normal> {
    let exit = &g.blocks[ep];
    let mut found = None;
    for &end in &exit.preds {
        if end <= 4 || end >= ep {
            continue;
        }
        let block = end - 2;
        let [head, init, tail] = &g.blocks[block..=end] else {
            return None;
        };
        if head.edges != [tail.start, init.start]
            || init.preds != [block]
            || init.edges != [tail.start]
            || init.ops.len() != 1
            || tail.preds != [block, block + 1]
            || tail.edges != [exit.start]
            || init.phis.iter().chain(&tail.phis).any(|p| p.reg != MEM)
            || !matches!(g.steps[init.ops.start].ins.flow, Flow::Call(_))
        {
            continue;
        }
        let ops = &g.steps[tail.ops.clone()];
        let [copy, null, call, ..] = ops else {
            continue;
        };
        let Flow::Call(target) = call.ins.flow else {
            continue;
        };
        if null.ins.word != 0xaa1f03e1
            || !(ops.len() == 3 && call.ins.pc.checked_add(4) == Some(exit.start)
                || ops.len() == 4 && ops[3].ins.flow == Flow::Jump(exit.start))
        {
            continue;
        }
        let [prefix @ .., class, flag, branch] = &g.steps[head.ops.clone()] else {
            continue;
        };
        let tmp = flag.ins.word & 31;
        if class.ins.word & !0x3e0 != 0xf9400000
            || !(1..=17).contains(&tmp)
            || flag.ins.word & 0xffc003e0 != 0xb9400000
            || i64::from(flag.ins.word >> 10 & 4095) * 4 != offset
            || branch.ins.word != 0x35000040 | tmp
        {
            continue;
        }
        // A slot address may be materialized locally or arrive in a
        // live register. Reject any unrelated work inside the guard.
        let prefix = match prefix {
            [other @ .., page, load]
                if page.ins.word & 0x9f00_0000 == 0x9000_0000
                    && load.ins.word & 0xffc0_0000 == 0xf9400000
                    && load.ins.word >> 5 & 31 == page.ins.word & 31
                    && load.ins.word & 31 == class.ins.word >> 5 & 31 =>
            {
                other
            }
            _ => prefix,
        };
        let Some(anchor) = update(prefix, copy, common, clear) else {
            continue;
        };
        if found.is_some() {
            return None;
        }
        found = Some(Normal {
            block,
            store: head.ops.start + anchor,
            call: tail.ops.start + 2,
            target,
            split: true,
        });
    }
    found
}

pub(super) fn prefix(
    writer: &Writer<'_>,
    normal: &Normal,
    w: &Wrapper<'_>,
    actions: &Actions,
    codes: &[Code],
    ty: u32,
) -> Option<(Code, String)> {
    let g = writer.g;
    let done = normal.block;
    let [head, init, callback] = codes.get(done..=done + 2)? else {
        return None;
    };
    let helper = &g.steps[g.blocks[done + 1].ops.start];
    let Flow::Call(t) = helper.ins.flow else {
        return None;
    };
    let m = writer.model;
    let typ = i32::try_from(ty).ok()?;
    if m.helpers.get(&t)?.name != "il2cpp_runtime_class_init"
        || w.site(helper.ins.pc)?.landing_pad.is_some()
        || writer.analysis.class(helper.read(0)?) != Some(typ)
        || m.info(ty)?.definition? != m.md.methods[m.unique(normal.target)?].declaring_type
        || !head.class_guard
        || init.class_guard
        || callback.class_guard
        || [head, init, callback].into_iter().any(|c| {
            c.condition.is_some()
                || c.switch.is_some()
                || c.exit.is_some()
                || c.metadata_guard
                || !c.external.is_empty()
        })
    {
        return None;
    }
    let body = if let Some(clear) = &actions.clear {
        head.body.strip_suffix(std::slice::from_ref(clear))?
    } else {
        head.body.as_slice()
    };
    let [prefix @ .., state] = body else {
        return None;
    };
    let [invoke] = init.body.as_slice() else {
        return None;
    };
    let [call] = callback.body.as_slice() else {
        return None;
    };
    if state != &actions.state
        || call != &actions.original_call
        || *invoke
            != format!(
                "System.Runtime.CompilerServices.RuntimeHelpers.RunClassConstructor(typeof({}).TypeHandle);",
                m.ty(typ)
            )
    {
        return None;
    }
    Some((
        Code {
            body: prefix.to_vec(),
            ..Default::default()
        },
        invoke.clone(),
    ))
}
#[cfg(test)]
mod tests {
    use super::*;
    // Async state update; load a class whose initialization may throw;
    // invoke the instance callback through the new (post-indexed) address.
    #[test]
    fn guarded_completion_validates_both_dispatch_paths() {
        let seq = [
            0xf81e0ffeu32,
            0xa9014ff4,
            0xaa0003f3,
            0xb5000041,
            0xd503201f,
            0x94000400,
            0xb4000140,
            0x12800028,
            0xb8008668,
            0xf9400280,
            0xb940e008,
            0x35000048,
            0x94000400,
            0xaa1303e0,
            0xaa1f03e1,
            0x94000400,
            0xa9414ff4,
            0xf84207fe,
            RET,
        ];
        let run = |change: Option<(usize, u32)>| {
            let mut code = seq;
            if let Some((i, w)) = change {
                code[i] = w
            }
            let b = code
                .into_iter()
                .flat_map(u32::to_le_bytes)
                .collect::<Vec<_>>();
            let g = Graph::build(0x1000, &b, |_| 1, 0).ok()?;
            let ep = *g.index.get(&0x1040)?;
            let x = normal(&g, ep, [seq[7], seq[8], seq[13]], 224, None)?;
            Some((x.block, x.store, x.call))
        };
        assert_eq!(run(None), Some((3, 8, 15)));
        for edit in [
            (6, 0xb40000e0),  // another entry into the callback
            (8, 0xb8004668),  // different builder displacement
            (9, 0xf9400281),  // class never loaded into X0
            (10, 0xb940e408), // wrong class flag
            (11, 0x34000048), // wrong polarity
            (13, 0xaa1403e0), // other receiver
            (14, 0xaa1303e1), // real argument
        ] {
            assert_eq!(run(Some(edit)), None, "{edit:x?}");
        }
    }

    #[test]
    fn equal_catch_types_do_not_establish_a_shared_region() {
        use crate::graph::exception::{Dispatch, ExceptionEdge, ExceptionGraph};
        use crate::native::{CatchType, ExceptionAction, ExceptionSite};
        let d = Dispatch {
            landing_pad: 0x1100,
            branch: 0x1104,
            filter: 1,
            matched: 0x1200,
            unmatched: 0x1300,
            exception_regs: 1,
            writes: 0,
            requires_replay: false,
        };
        let first = ExceptionSite {
            start: 0x1000,
            end: 0x1004,
            landing_pad: Some(d.landing_pad),
            action_offset: 1,
            actions: vec![ExceptionAction::Catch {
                filter: 1,
                target: CatchType::Address(0x9000),
            }],
        };
        let second = Dispatch {
            landing_pad: 0x1110,
            branch: 0x1114,
            ..d
        };
        let shares = |other: Dispatch, cleanup: bool| {
            let mut last = ExceptionSite {
                start: 0x1010,
                end: 0x1014,
                landing_pad: Some(other.landing_pad),
                ..first.clone()
            };
            if cleanup {
                last.actions.push(ExceptionAction::Cleanup);
            }
            ExceptionGraph::Decoded {
                edges: vec![
                    ExceptionEdge {
                        call: first.start,
                        landing_pad: d.landing_pad,
                        site: 0,
                    },
                    ExceptionEdge {
                        call: last.start,
                        landing_pad: other.landing_pad,
                        site: 1,
                    },
                ],
                dispatches: vec![d, other],
                sites: vec![first.clone(), last],
                handler: None,
            }
            .shared_dispatch()
            .is_some()
        };
        assert!(shares(second, false));
        assert!(!shares(
            Dispatch {
                matched: 0x1204,
                ..second
            },
            false
        ));
        assert!(!shares(
            Dispatch {
                unmatched: 0x1304,
                ..second
            },
            false
        ));
        assert!(!shares(
            Dispatch {
                exception_regs: 2,
                ..second
            },
            false
        ));
        assert!(!shares(
            Dispatch {
                requires_replay: true,
                ..second
            },
            false
        ));
        assert!(!shares(second, true));
    }

    #[test]
    fn cleared_receiver_tracks_both_the_builder_and_the_reference_slot() {
        let seq = [
            0xf81e0ffe_u32,
            0xa9014ff4,
            0xaa0003f3,
            0xb5000041,
            0xd503201f,
            0x94000400,
            0xb40001e0,
            // Save this to X20, write state, derive builder in X20. X19
            // becomes the address of the field for the write barrier.
            0x12800028,
            0xaa1303f4,
            0xb8008688,
            0xf8030e7f,
            0xaa1303e0,
            0xaa1f03e1,
            0x94000400,
            0xf94002e0,
            0xb940e008,
            0x35000048,
            0x94000400,
            0xaa1403e0,
            0xaa1f03e1,
            0x94000400,
            0xa9414ff4,
            0xf84207fe,
            RET,
        ];
        let run = |change: Option<(usize, u32)>| {
            let mut code = seq;
            if let Some((i, w)) = change {
                code[i] = w;
            }
            let b = code
                .into_iter()
                .flat_map(u32::to_le_bytes)
                .collect::<Vec<_>>();
            let g = Graph::build(0x1000, &b, |_| 1, 0).ok()?;
            let ep = *g.index.get(&0x1054)?;
            let common = [seq[7], 0xb8008668, seq[11]];
            let n = normal(
                &g,
                ep,
                common,
                224,
                Some(Clear {
                    offset: 48,
                    barrier: 0x2034,
                }),
            )?;
            Some((n.block, n.store, n.call))
        };
        assert_eq!(run(None), Some((3, 10, 20)));
        for change in [
            (8, 0xaa1503f4),  // builder from a different receiver
            (9, 0xb8004688),  // different offset
            (10, 0xf8038e7f), // another field
            (10, 0xf8030e69), // non-null write
            (11, 0xaa1403e0), // barrier sees builder
            (12, 0xaa1303e1), // barrier sees non-null
            (13, 0x94000401), // unrelated call
            (14, 0xf94002f4), // destroys builder address
            (18, 0xaa1303e0), // callback sees field
        ] {
            assert!(run(Some(change)).is_none(), "{change:x?}");
        }
    }
}
