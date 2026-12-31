//! The unwinder replaces X0 and W1 at each landing pad. A selector match
//! does not imply a managed catch: the wrapper may still be rejected or
//! rethrown. Keep both branches and all register copies distinct from SSA.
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
        let (mut exception_regs, mut selectors, mut writes) = (1u32, 2u32, 0u32);
        let mut compared = false;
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
            if w & 0x7fe0_ffe0 == 0x2a00_03e0 && w & 31 != 31 {
                // MOV Xd,Xm or MOV Wd,Wm. A W copy loses pointer identity.
                let src = 1u32 << (w >> 16 & 31);
                let dst = 1u32 << (w & 31);
                writes |= dst;
                let copy = |mask: u32| if mask & src != 0 { dst } else { 0 };
                selectors = (selectors & !dst) | copy(selectors);
                exception_regs = (exception_regs & !dst)
                    | if w >> 31 != 0 {
                        copy(exception_regs)
                    } else {
                        0
                    };
            } else if !compared
                && w & 0xffc0_001f == 0x7100_001f
                && selectors & (1 << (w >> 5 & 31)) != 0
                && u64::from(w >> 10 & 0xfff) == filter
            {
                compared = true;
            } else if compared && w & 0xff00_001e == 0x5400_0000 {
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
                    exception_regs,
                    writes,
                });
            } else {
                return None;
            }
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
}
