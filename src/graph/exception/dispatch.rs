//! The unwinder replaces X0 and W1 at each landing pad. A selector match
//! does not imply a managed catch: the wrapper may still be rejected or
//! rethrown. Keep both branches and all register copies distinct from SSA.
mod state;
use super::{ExceptionEdge, ExceptionSite, Graph};
use crate::native::{CatchType, ExceptionAction};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Dispatch {
    pub landing_pad: u64,
    pub branch: u64,
    pub filter: u64,
    pub matched: u64,
    pub unmatched: u64,
    /// X registers still carrying the full unwinder exception pointer.
    pub exception_regs: u32,
    /// Registers overwritten before the branch (including W writes).
    pub writes: u32,
    /// The branch is valid after successful execution of the prefix.
    /// Preserve that prefix, including any memory, SIMD and flag effects.
    /// This dispatch must not be folded as a register-only catch.
    pub requires_replay: bool,
}

pub(crate) struct Detached<'a> {
    start: u64,
    words: &'a [[u8; 4]],
    normal: Vec<bool>,
}

impl<'a> Detached<'a> {
    pub(crate) fn new(start: u64, bytes: &'a [u8], g: &Graph) -> Self {
        let words = bytes.as_chunks::<4>().0;
        let mut normal = vec![false; words.len()];
        for s in &g.steps {
            if let Some(i) = index(start, s.ins.pc)
                && let Some(p) = normal.get_mut(i)
            {
                *p = true;
            }
        }
        Self {
            start,
            words,
            normal,
        }
    }

    pub(crate) fn word(&self, pc: u64) -> Option<u32> {
        let i = index(self.start, pc)?;
        (!*self.normal.get(i)?).then(|| u32::from_le_bytes(self.words[i]))
    }

    pub(super) fn analyze(
        &self,
        sites: &[ExceptionSite],
        edges: &[ExceptionEdge],
    ) -> Vec<Dispatch> {
        // Multiple calls and disjoint protected intervals can share a pad.
        // Sort once, then require agreement on the entire action chain.
        let mut entries: Vec<_> = edges.iter().map(|e| (e.landing_pad, e.site)).collect();
        entries.sort_unstable();
        let mut result = Vec::new();
        for group in entries.chunk_by(|a, b| a.0 == b.0) {
            let (pad, first) = group[0];
            let actions = &sites[first].actions;
            if let [
                ExceptionAction::Catch {
                    filter,
                    target: CatchType::Address(1..),
                },
                ExceptionAction::Cleanup,
            ] = actions.as_slice()
                && *filter != 0
                && group.iter().all(|&(_, i)| sites[i].actions == *actions)
                && let Some(d) = self.trace(pad, *filter)
            {
                result.push(d);
            }
        }
        result
    }

    fn trace(&self, landing_pad: u64, filter: u64) -> Option<Dispatch> {
        let mut pc = landing_pad;
        let mut state = state::State::new();
        let filter_word = u32::try_from(filter).ok()?;
        let mut path = [0; 64];
        for i in 0..path.len() {
            if path[..i].contains(&pc) {
                return None;
            }
            path[i] = pc;
            let w = self.word(pc)?;
            let next = pc.checked_add(4)?;
            if let Some(target) = crate::helpers::destination(pc, w, false) {
                pc = target;
                continue;
            }
            if state.compared() && w & 0xff00_001e == 0x5400_0000 {
                // B.EQ/B.NE use the PC of the branch and a signed imm19.
                let delta = ((w << 8) as i32) >> 11;
                let target = pc.checked_add_signed(i64::from(delta))?;
                if target == next || path[..=i].contains(&target) || path[..=i].contains(&next) {
                    return None;
                }
                self.word(target)?;
                self.word(next)?;
                let (matched, unmatched) = if w & 1 == 0 {
                    (target, next)
                } else {
                    (next, target)
                };
                return Some(Dispatch {
                    landing_pad,
                    branch: pc,
                    filter,
                    matched,
                    unmatched,
                    exception_regs: state.exception_regs,
                    writes: state.writes,
                    requires_replay: state.requires_replay,
                });
            }
            state.step(pc, w, filter_word)?;
            pc = next;
        }
        None
    }
}

fn index(start: u64, pc: u64) -> Option<usize> {
    let d = pc.checked_sub(start)?;
    d.is_multiple_of(4).then_some((d / 4) as usize)
}

#[cfg(test)]
mod tests {
    use super::*;
    const CMP: u32 = 0x7100043f;
    const NE: u32 = 0x54000041;
    fn dispatch(ops: &[u32], pad: usize, normal: &[usize]) -> Option<Dispatch> {
        let bytes = ops
            .iter()
            .copied()
            .map(u32::to_le_bytes)
            .collect::<Vec<_>>();
        let mut image = Detached {
            start: 0x1000,
            words: &bytes,
            normal: vec![false; bytes.len()],
        };
        for &i in normal {
            image.normal[i] = true;
        }
        image.trace(0x1000 + pad as u64 * 4, 1)
    }
    #[test]
    fn track_aliases_flags_and_both_polarities() {
        // b; mov x9,x1; mov w1,wzr; cmp w9,1; mov x19,x0; b.ne
        let d = dispatch(
            &[
                0x14000002, 0, 0xaa0103e9, 0x2a1f03e1, 0x7100053f, 0xaa0003f3, NE, 0, 0,
            ],
            0,
            &[1],
        )
        .unwrap();
        assert!(!d.requires_replay);
        assert_eq!(
            (d.matched, d.unmatched, d.exception_regs),
            (0x101c, 0x1020, 1 | (1 << 19))
        );
        // Backward B.EQ to detached code, W writes do not preserve X0.
        let d = dispatch(&[0, 0x2a0103e1, CMP, 0x2a0003e0, 0x54ffff80, 0], 1, &[]).unwrap();
        assert_eq!(
            (d.matched, d.unmatched, d.exception_regs),
            (0x1000, 0x1014, 0)
        );
    }
    #[test]
    fn reject_wrong_selector_side_effects_cycles_and_ordinary_flow() {
        for bad in [
            0x7100083f, 0x7100041f, 0xf100043f, 0xf90003e0, 0x14000000, 0x94000001,
        ] {
            assert!(dispatch(&[bad, NE, 0, 0], 0, &[]).is_none());
        }
        for bad in [0xaa0003e1, 0x2a1f03e1, 0xf94003e1, CMP] {
            assert!(dispatch(&[bad, CMP, NE, 0, 0], 0, &[]).is_none());
        }
        for bad in [0x54000021, 0x54000061, 0x54000042, 0x54ffffe0] {
            assert!(dispatch(&[CMP, bad, 0, 0], 0, &[]).is_none());
        }
        for i in 0..4 {
            assert!(dispatch(&[CMP, NE, 0, 0], 0, &[i]).is_none());
        }
    }

    #[test]
    fn deduplicate_shared_entries_but_reject_ambiguous_actions() {
        let words = [CMP, NE, 0, 0].map(u32::to_le_bytes);
        let code = Detached {
            start: 0x1010,
            words: &words,
            normal: vec![false; 4],
        };
        let site = |start, info| ExceptionSite {
            start,
            end: start + 4,
            landing_pad: Some(0x1010),
            action_offset: 1,
            actions: vec![
                ExceptionAction::Catch {
                    filter: 1,
                    target: CatchType::Address(info),
                },
                ExceptionAction::Cleanup,
            ],
        };
        let edges = [0, 1].map(|site| ExceptionEdge {
            call: 0x1000 + 4 * site as u64,
            landing_pad: 0x1010,
            site,
        });
        let mut sites = [site(0x1000, 0x9000), site(0x1004, 0x9000)];
        assert_eq!(code.analyze(&sites, &edges).len(), 1);
        sites[1] = site(0x1004, 0x8000);
        assert!(code.analyze(&sites, &edges).is_empty());
        sites[0].actions.clear();
        assert!(code.analyze(&sites, &edges[..1]).is_empty());
    }

    fn prefix(words: &[u32]) -> Option<Dispatch> {
        let mut full = words.to_vec();
        full.extend([NE, 0, 0]);
        dispatch(&full, 0, &[])
    }

    #[test]
    fn selector_and_pointer_spills_require_exact_width_and_fresh_bytes() {
        const CMP9: u32 = 0x7100053f;
        // STP X0,X1,[SP]; clobber both; LDP X10,X9,[SP].
        let d = prefix(&[0xa90007e0, 0xaa1f03e0, 0xaa1f03e1, 0xa94027ea, CMP9]).unwrap();
        assert!(d.requires_replay);
        assert_eq!(d.exception_regs, 1 << 10);
        assert_eq!(d.writes, 3 | (1 << 9) | (1 << 10));
        // A W spill only retains the selector, never a pointer.
        let d = prefix(&[0xb90003e0, 0xb94003ea, 0xb9000be1, 0xb9400be9, CMP9]).unwrap();
        assert!(d.requires_replay);
        assert_eq!(d.exception_regs, 1);
        // Overlap by half the slot, overlap by Q0, change SP,
        // store via another base, overwrite through a pair.
        for overwrite in [0xb9000fff, 0x3d8003e0, 0x910043ff, 0xf9000040, 0xa9007fff] {
            assert!(prefix(&[0xf90007e1, overwrite, 0xf94007e9, CMP9]).is_none());
        }
        // A disjoint store keeps the exact slot intact.
        assert!(prefix(&[0xf90007e1, 0xf90003e0, 0xf84083e9, CMP9]).is_some());
        for invalid in [0xb9400be9, 0xf84087e9, 0xa94027e9] {
            assert!(prefix(&[0xf90007e1, invalid, CMP9]).is_none());
        }
    }

    #[test]
    fn independent_operations_never_supply_a_stale_selector() {
        const CMP8: u32 = 0x6b08003f;
        for constant in [0x52800028, 0xd2800028] {
            assert!(prefix(&[constant, CMP8]).unwrap().requires_replay);
        }
        for bad in [0x52800048, 0x12800008, 0x72800008, 0xf94007e8] {
            assert!(prefix(&[0x52800028, bad, CMP8]).is_none());
        }
        assert!(prefix(&[0x52800028, 0x6b08043f]).is_none());
        // CMP W8,#0; CSET W8,NE; CMP W1,#1. The first flags cannot
        // justify branching and a CSET to W1 kills selector identity.
        assert!(
            prefix(&[0x7100011f, 0x1a9f07e8, CMP])
                .unwrap()
                .requires_replay
        );
        assert!(prefix(&[0x7100011f, 0x1a9f07e8]).is_none());
        assert!(prefix(&[0x7100011f, 0x1a9f07e1, CMP]).is_none());
        for clobber in [0x52800021, 0x90000001, 0xf9400021, 0x1e260001] {
            assert!(prefix(&[clobber, CMP]).is_none());
        }
        let d = prefix(&[0xf94007e0, CMP]).unwrap();
        assert!(d.requires_replay);
        assert_eq!((d.exception_regs, d.writes), (0, 1));
    }

    #[test]
    fn selector_facts_with_prefix_effects_never_authorize_handler_folding() {
        use super::super::ExceptionGraph;
        let d = dispatch(&[CMP, NE, 0, 0], 0, &[]).unwrap();
        let site = ExceptionSite {
            start: 0x800,
            end: 0x804,
            landing_pad: Some(d.landing_pad),
            action_offset: 1,
            actions: vec![
                ExceptionAction::Catch {
                    filter: 1,
                    target: CatchType::Address(0x9000),
                },
                ExceptionAction::Cleanup,
            ],
        };
        let graph = |requires_replay| ExceptionGraph::Decoded {
            sites: vec![site.clone()],
            edges: vec![ExceptionEdge {
                call: site.start,
                landing_pad: d.landing_pad,
                site: 0,
            }],
            dispatches: vec![Dispatch {
                requires_replay,
                ..d
            }],
            handler: None,
        };
        assert!(graph(false).shared_dispatch().is_some());
        let effect = graph(true);
        assert!(effect.shared_dispatch().is_none());
        assert!(effect.diagnostic().is_some());
        let mut s = String::new();
        effect.append_to(&mut s);
        assert!(s.contains("requires replay"));
    }
}
