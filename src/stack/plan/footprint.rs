//! Identify which parts of the current frame any callee can observe.
//! Keep a conservative union over all paths. These ranges exclude slots
//! from local promotion; they never authorize removing any call or borrow.
use super::*;
use crate::arm64::Op;
use crate::graph::Step;

pub(super) struct Footprint {
    sp: i64,
    ranges: Vec<(i64, i64)>,
}

impl Footprint {
    fn reserve(&mut self, start: i64, width: i64) -> Option<()> {
        let end = start.checked_add(width)?;
        if start < self.sp || end > 0 || width <= 0 {
            return None;
        }
        self.ranges.push((start, end));
        Some(())
    }

    fn normalize(&mut self) {
        self.ranges.sort_unstable();
        let mut n = 0;
        for i in 0..self.ranges.len() {
            let (start, end) = self.ranges[i];
            if n > 0 && start <= self.ranges[n - 1].1 {
                self.ranges[n - 1].1 = end.max(self.ranges[n - 1].1);
            } else {
                self.ranges[n] = (start, end);
                n += 1;
            }
        }
        self.ranges.truncate(n);
    }
    pub(super) fn disjoint(&self, start: i64, end: i64) -> bool {
        let i = self.ranges.partition_point(|&(_, b)| b <= start);
        start >= self.sp
            && start < end
            && end <= 0
            && self.ranges.get(i).is_none_or(|&(a, _)| a >= end)
    }
}

// A known direct call can overflow the SIMD bank while leaving argument
// registers free. A generic owner needs a concrete receiver to resolve VAR.
fn window(m: &Model<'_>, a: &Analysis, s: &Step) -> Option<i64> {
    if let Some(width) = staged::window(m, s, a).or_else(|| packets::window(m, a, s)) {
        return Some(width);
    }
    let id = match s.ins.flow {
        Flow::Call(t) if !m.helpers.contains_key(&t) => m.unique(t)?,
        Flow::CallIndirect => *a.calls.get(&s.ins.pc)?,
        _ => return None,
    };
    let f = &m.md.methods[id];
    if let Some((specialized, _)) = a.specialized.get(&s.ins.pc) {
        return crate::specialize::register_call(m, specialized).then_some(0);
    }
    if f.flags & 16 == 0
        && m.typedef(f.declaring_type).generic_container >= 0
        && matches!(s.ins.flow, Flow::Call(_))
    {
        let owner = a.ty(a.root(s.read(0)?))?;
        crate::specialize::class_signature(m, owner, id)?;
        return Some(0);
    }
    (crate::specialize::register_call(m, f)
        && f.parameters.iter().all(|p| {
            m.info(p.type_index as u32)
                .is_some_and(|t| crate::layout::closed_element(m, t))
                && !(matches!(s.ins.flow, Flow::CallIndirect)
                    && m.pair_size(p.type_index).is_some())
        }))
    .then_some(0)
}

// Caller copies of large structs, X8 return buffers and mutable receivers
// remain in memory. All three need the actual unboxed width, never pointer
// width or the distance to the next spill.
fn record(m: &Model<'_>, s: &Step, site: Site) -> Option<i64> {
    let Flow::Call(target) = s.ins.flow else {
        return None;
    };
    if m.helpers.contains_key(&target) {
        return None;
    }
    let id = m.unique(target)?;
    let f = &m.md.methods[id];
    let d = m.typedef(f.declaring_type);
    let result = m.info(f.return_type as u32)?;
    if m.addresses[id] != Some(target)
        || f.flags & 0x2400 != 0
        || f.generic_container != -1
        || d.generic_container != -1
        || result.by_ref
        || matches!(result.kind, 0xf | 0x10 | 0x18 | 0x19 | 0x1b)
    {
        return None;
    }
    let (t, receiver) = if site.n == 8 {
        (result, false)
    } else {
        let (r, receiver, ty) = m
            .abi_inputs(f)
            .find(|&(r, _, _)| usize::from(r) == site.n)?;
        s.read(r)?;
        (m.info(ty as u32)?, receiver)
    };
    let owner = t.definition?;
    if t.kind != 0x11
        || t.by_ref
        || m.typedef(owner).generic_container >= 0
        || m.typedef(owner).bitfield & 3 != 1
        || !crate::layout::closed_element(m, t)
    {
        return None;
    }
    let width = if receiver {
        if owner != f.declaring_type {
            return None;
        }
        crate::layout::width(m, t)?
    } else {
        i64::from(crate::layout::indirect_size(m, t)?)
    };
    (i64::from(m.boxed_size(owner)?) == 16 + width).then_some(width)
}

impl Scan {
    pub(super) fn footprint(
        &self,
        g: &Graph,
        m: &Model<'_>,
        a: &Analysis,
        facts: Option<&crate::usage::Facts>,
    ) -> Option<Footprint> {
        if self.invalid
            || self.indexed
            || !self.pointer_slots.is_empty()
            || self.arguments.len() > 512
            || self.unbounded.len() > 1024
            || !self.slots.values().any(|slot| {
                !slot.blocked && slot.sites.len() > 1 && matches!(slot.view, b's' | b'd')
            })
            || self.pops.iter().any(|(s, _)| {
                !terminal(g, s.block)
                    || g.steps[s.i + 1..g.blocks[s.block].ops.end]
                        .iter()
                        .any(|step| matches!(step.ins.flow, Flow::Call(_) | Flow::CallIndirect))
            })
            || g.steps
                .iter()
                .any(|s| matches!(s.ins.op, Op::Atomic | Op::Opaque))
        {
            return None;
        }
        let sp = self.call_sp?;
        if sp >= 0 || sp % 16 != 0 {
            return None;
        }
        let mut out = Footprint {
            sp,
            ranges: Vec::new(),
        };
        let mut bytes = self.outgoing_end.unwrap_or(sp).checked_sub(sp)?;
        for &i in &self.unbounded {
            bytes = bytes.max(window(m, a, &g.steps[i])?)
        }
        if bytes != 0 {
            out.reserve(sp, bytes)?;
        }
        for &(site, offset) in &self.arguments {
            let s = &g.steps[site.i];
            let size = unwind::argument_bytes(g, m, site)
                .or_else(|| unwind::managed_bytes(g, m, a, facts?, site))
                .or_else(|| {
                    (!a.specialized.contains_key(&s.ins.pc))
                        .then(|| record(m, s, site))
                        .flatten()
                })?;
            out.reserve(offset, size)?;
        }
        out.normalize();
        Some(out)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::graph::V0;

    #[test]
    fn adjacent_borrows_leave_only_whole_disjoint_spills() {
        let mut frame = Footprint {
            sp: -160,
            ranges: Vec::new(),
        };
        for (offset, width) in [(-80, 12), (-76, 16), (-144, 4), (-60, 8), (-160, 16)] {
            frame.reserve(offset, width).unwrap();
        }
        frame.normalize();
        assert_eq!(frame.ranges, [(-160, -140), (-80, -52)]);
        assert!(frame.disjoint(-140, -80));
        assert!(frame.disjoint(-52, 0));
        for (a, b) in [
            (-164, -160),
            (-144, -136),
            (-84, -79),
            (-56, -48),
            (-140, -140),
            (-4, 4),
        ] {
            assert!(!frame.disjoint(a, b));
        }
        for (offset, width) in [(-168, 8), (-8, 12), (-4, 0), (i64::MAX, 4)] {
            assert!(frame.reserve(offset, width).is_none());
        }
    }

    const STORE: u64 = 0x4108;
    const RELOAD: u64 = 0x4118;

    // Spill [SP+12, SP+16). modff borrows [SP+8, SP+12);
    // modf borrows twice the width from the same address.
    fn around_call(name: Option<&str>, next: u32, addr: u32) -> Plan {
        let mut elf = crate::native::tests::example();
        elf[0x480..0x48b].copy_from_slice(b"Example.dll");
        let data = crate::input::Inputs {
            elf,
            metadata: crate::metadata::tests::fixture(31, 4),
        };
        let mut m = Model::load(&data).unwrap();
        if let Some(h) = name {
            m.helpers
                .insert(0x4200, crate::helpers::libm::import(h).unwrap());
        }
        let code = [
            0xd10083ff, 0x1e232841, 0xbd000fe1, addr, 0x9400003c, next, 0xbd400fe2, 0x1e232840,
            0x910083ff, 0xd65f03c0,
        ]
        .into_iter()
        .flat_map(u32::to_le_bytes)
        .collect::<Vec<_>>();
        let g = Graph::build(0x4100, &code, |_| 1 | (1 << V0), 1 << V0).unwrap();
        Plan::build(&g, |_| name.map(|_| 0), Some((&m, &Analysis::default())))
    }

    #[test]
    fn output_width_and_aliases_bound_a_spill_across_a_call() {
        let p = around_call(Some("modff"), 0xd503201f, 0x910023e0);
        assert_eq!(p.action(STORE, 0), Action::Save(0));
        assert_eq!(p.action(RELOAD, 0), Action::Load(0));
        assert_eq!(p.scalar_slots.get(&0), Some(&"float"));
        assert_eq!(p.action(0x4110, 0), Action::Keep);
        for (name, word, addr) in [
            (Some("modf"), 0xd503201f, 0x910023e0),
            (Some("modff"), 0xd503201f, 0x910033e0),
            (Some("modff"), 0x390037e8, 0x910023e0), // STRB w8,[sp,#13]
            (Some("modff"), 0xb9000fe8, 0x910023e0), // integer replacement
            (None, 0xd503201f, 0x910023e0),
        ] {
            let p = around_call(name, word, addr);
            assert_eq!(
                p.action(STORE, 0),
                Action::Keep,
                "{name:?} {word:x} {addr:x}"
            );
            assert_eq!(p.action(RELOAD, 0), Action::Keep);
        }
    }

    #[test]
    fn later_full_definition_updates_the_same_local() {
        let p = around_call(Some("modff"), 0xbd000fe0, 0x910023e0); // STR s0,[sp,#12]
        assert_eq!(p.action(STORE, 0), Action::Save(0));
        assert_eq!(p.action(0x4114, 0), Action::Save(0));
        assert_eq!(p.action(RELOAD, 0), Action::Load(0));
    }
}
