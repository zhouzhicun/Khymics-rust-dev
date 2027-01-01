//! Sparse memory SSA over the already refined graph. Calls retain their
//! position and effects. Summaries describe access to a private frame only.
//! An omitted summary is a barrier, never a claim of purity.
use super::*;
use std::collections::{HashMap, HashSet};

#[derive(Default, Clone)]
pub(crate) struct CallMemory {
    // A borrowed input can observe a spill even when it cannot modify it.
    reads: Vec<Place>,
    writes: Vec<Place>,
}
impl CallMemory {
    pub(crate) fn read(mut self, p: Place) -> Self {
        self.reads.push(p);
        self
    }
    pub(crate) fn clobber(mut self, p: Place) -> Self {
        self.writes.push(p);
        self
    }
    fn preserves(&self, p: Place) -> bool {
        p.address.root == Id::from(SP)
            && p.address.index.is_none()
            && self.writes.iter().all(|other| p.disjoint(*other))
    }
    pub(crate) fn accesses(&self) -> impl Iterator<Item = Place> + '_ {
        self.reads.iter().chain(&self.writes).copied()
    }
}

enum Definition<'a> {
    Merge(&'a [(Option<usize>, Id)]),
    Store {
        previous: Id,
        at: usize,
        place: Place,
    },
    Call {
        previous: Id,
        access: CallMemory,
    },
}
pub(crate) struct Versions<'a>(HashMap<Id, Definition<'a>>);

impl<'a> Versions<'a> {
    pub(crate) fn build(
        g: &'a Graph,
        resolve: impl Fn(&Step) -> Option<Address>,
        mut call: impl FnMut(usize, &Step) -> Option<CallMemory>,
    ) -> Self {
        let mut defs = HashMap::new();
        for b in &g.blocks {
            for p in &b.phis {
                if p.reg == MEM
                    && !p.args.is_empty()
                    && p.args.len() == b.preds.len()
                    && p.args.iter().all(|(pred, _)| pred.is_some())
                {
                    defs.insert(p.id, Definition::Merge(&p.args));
                }
            }
            for at in b.ops.clone() {
                let s = &g.steps[at];
                let Some(result) = s.written(MEM) else {
                    continue;
                };
                let Some(previous) = s.read(MEM) else {
                    continue;
                };
                let node = match s.ins.flow {
                    Flow::Call(_) | Flow::CallIndirect => {
                        let Some(access) = call(at, s) else { continue };
                        Definition::Call { previous, access }
                    }
                    Flow::Next if s.ins.op == Op::Store => {
                        let Some(base) = resolve(s) else { continue };
                        let Some((width, n)) = crate::stack::layout(&s.ins) else {
                            continue;
                        };
                        let Some(place) = i64::try_from(n)
                            .ok()
                            .and_then(|n| width.checked_mul(n))
                            .and_then(|w| base.lane(w, 0))
                        else {
                            continue;
                        };
                        Definition::Store {
                            previous,
                            place,
                            at,
                        }
                    }
                    _ => continue,
                };
                defs.insert(result, node);
            }
        }
        Self(defs)
    }

    /// Collect the last complete definitions on all paths. A loop may
    /// preserve an incoming definition, but cannot justify a value on
    /// entry. Every version from the entry, opaque operations and unknown
    /// calls is intentionally absent from the definition table.
    pub(crate) fn definitions(&self, p: Place, version: Id) -> Option<Vec<usize>> {
        let writers = self.reaching(p, version)?;
        writers
            .iter()
            .all(|(_, q)| *q == p)
            .then(|| writers.into_iter().map(|(i, _)| i).collect())
    }

    /// For a small record, identify each whole store in address order.
    /// Query the first byte, then prove that *all* bytes of that store
    /// reach the same use. An intervening overwrite or a path with a
    /// different decomposition requires a separate reconstruction.
    pub(crate) fn pieces(&self, p: Place, version: Id) -> Option<Vec<(usize, Place)>> {
        let mut result = Vec::new();
        let mut start = p.address;
        while start.offset < p.end {
            if result.len() >= 4 {
                return None;
            }
            let [(at, part)] = *self.reaching(start.lane(1, 0)?, version)?.as_slice() else {
                return None;
            };
            if part.address != start
                || part.end > p.end
                || self.definitions(part, version)?.as_slice() != [at]
            {
                return None;
            }
            result.push((at, part));
            start.offset = part.end;
        }
        (!result.is_empty()).then_some(result)
    }
    fn reaching(&self, p: Place, version: Id) -> Option<Vec<(usize, Place)>> {
        let mut work = vec![version];
        let mut seen = HashSet::new();
        let mut writers = Vec::new();
        let mut budget = 512usize;
        while let Some(id) = work.pop() {
            if !seen.insert(id) {
                continue;
            }
            budget = budget.checked_sub(1)?;
            match self.0.get(&id)? {
                Definition::Merge(inputs) => {
                    budget = budget.checked_sub(inputs.len())?;
                    work.extend(inputs.iter().map(|&(_, v)| v));
                }
                Definition::Call { previous, access } if access.preserves(p) => {
                    work.push(*previous)
                }
                Definition::Store { at, place, .. }
                    if place.address == p.address && place.end >= p.end =>
                {
                    writers.push((*at, *place))
                }
                Definition::Store {
                    previous, place, ..
                } if p.disjoint(*place) => work.push(*previous),
                _ => return None,
            }
        }
        writers.sort_unstable_by_key(|(i, _)| *i);
        (!writers.is_empty()).then_some(writers)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    const RETURN: u32 = 0xd65f03c0;
    const LOAD: u32 = 0xb9400be1; // ldr w1,[sp,#8]
    const STORE: u32 = 0xb9000be0;
    const NEXT: u32 = 0xb9000fe0;
    const CALL: u32 = 0x94000100;
    const NOP: u32 = 0xd503201f;

    fn slot(offset: i64, size: i64) -> Place {
        Address::frame(offset).lane(size, 0).unwrap()
    }
    fn defs(words: &[u32], effect: Option<CallMemory>) -> Option<Vec<usize>> {
        let bytes = words
            .iter()
            .copied()
            .chain([LOAD, RETURN])
            .flat_map(u32::to_le_bytes)
            .collect::<Vec<_>>();
        let g = Graph::build(0x1000, &bytes, |_| 1, 2).unwrap();
        let program = Versions::build(
            &g,
            |s| {
                let mem = s.ins.memory.as_ref()?;
                (mem.base == "sp" && mem.index.is_none()).then(|| Address::frame(mem.offset))
            },
            |_, _| effect.clone(),
        );
        let v = g.steps.iter().find(|s| s.ins.word == LOAD)?.read(MEM)?;
        program.definitions(slot(8, 4), v)
    }

    #[test]
    fn merge_only_defined_bytes_and_preserve_the_actual_store_sites() {
        // cbz x2, right ; str w0,[sp,#8] ; b join ; right: ...
        let diamond = |left, right| defs(&[0xb4000062, left, 0x14000002, right], None);
        assert_eq!(diamond(STORE, STORE), Some(vec![1, 3]));
        assert_eq!(diamond(STORE, NOP), None);
        assert_eq!(diamond(STORE, 0x390023e0), None);
        assert_eq!(diamond(STORE, 0xb9000040), None);
        assert_eq!(defs(&[STORE, 0xb4000042, NEXT], None), Some(vec![0]));
        assert_eq!(defs(&[STORE, 0xb4000042, STORE], None), Some(vec![0, 2]));
    }

    #[test]
    fn calls_are_scoped_to_proved_frame_effects() {
        let path = |effect| defs(&[STORE, 0xb4000042, CALL], effect);
        assert_eq!(path(None), None);
        assert_eq!(path(Some(CallMemory::default())), Some(vec![0]));
        assert_eq!(
            path(Some(CallMemory::default().read(slot(8, 4)))),
            Some(vec![0])
        );
        assert_eq!(
            path(Some(CallMemory::default().clobber(slot(12, 4)))),
            Some(vec![0])
        );
        assert_eq!(path(Some(CallMemory::default().clobber(slot(4, 8)))), None);
        assert_eq!(path(Some(CallMemory::default().clobber(slot(11, 1)))), None);
        assert_eq!(
            path(Some(
                CallMemory::default().clobber(Address::plain(0).lane(4, 0).unwrap())
            )),
            None
        );
    }
    #[test]
    fn aggregate_requires_the_same_cover_on_every_edge() {
        let run = |words: &[u32]| {
            let bytes = words
                .iter()
                .copied()
                .chain([LOAD, RETURN])
                .flat_map(u32::to_le_bytes)
                .collect::<Vec<_>>();
            let g = Graph::build(0x1000, &bytes, |_| 1, 2).unwrap();
            let versions = Versions::build(
                &g,
                |s| {
                    let m = s.ins.memory.as_ref()?;
                    (m.base == "sp").then(|| Address::frame(m.offset))
                },
                |_, _| None,
            );
            versions.pieces(slot(8, 8), g.steps[words.len()].read(MEM)?)
        };
        let cover = vec![(0, slot(8, 4)), (1, slot(12, 4))];
        assert_eq!(run(&[STORE, NEXT]), Some(cover.clone()));
        assert_eq!(run(&[STORE, NEXT, 0xb4000042, NOP]), Some(cover));
        assert_eq!(
            run(&[NEXT, STORE]),
            Some(vec![(1, slot(8, 4)), (0, slot(12, 4))])
        );
        assert_eq!(run(&[STORE, 0xb4000042, NEXT]), None);
        assert_eq!(run(&[STORE, NEXT, 0xb4000042, NEXT]), None);
        assert_eq!(run(&[STORE, NEXT, 0x39002fe0]), None); // byte overwrite
        assert_eq!(run(&[STORE, NEXT, CALL]), None);
        assert_eq!(run(&[0xa90083e0]), None); // stp x0,x0,[sp,#8]
    }

    #[test]
    fn loops_require_an_entry_definition() {
        // Store to a different word, then branch back to it.
        assert_eq!(defs(&[STORE, NEXT, 0xb5ffffe2], None), Some(vec![0]));
        assert_eq!(defs(&[NOP, NEXT, 0xb5ffffe2], None), None);
        assert_eq!(defs(&[STORE, CALL, 0xb5ffffe2], None), None);
    }
}
