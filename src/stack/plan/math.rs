//! Bound the write through each libm output pointer by its prototype.
//! Resolve each read against the call that wrote *its* memory version.
//! A slot may be reused, but never by two outputs of the same call.
use super::*;
use crate::graph::{MEM, V0};
use crate::helpers::libm::Operation;

impl Scan {
    pub(super) fn math_outputs(&mut self, g: &Graph, p: &mut Plan, m: &Model<'_>) -> Option<()> {
        if self.arguments.is_empty()
            || self.arguments.len() > 64
            || !self.unbounded.is_empty()
            || self.outgoing_end.is_some()
            || !self.pointer_slots.is_empty()
        {
            return None;
        }
        // No lifetime may cross a pop/reallocation, even when the
        // memory SSA version happens to survive a pair of SP adjustments.
        let sp = self.call_sp?;
        if self.pops.iter().any(|(s, after)| {
            *after != 0
                || !terminal(g, s.block)
                || g.steps[s.i + 1..g.blocks[s.block].ops.end]
                    .iter()
                    .any(|step| {
                        step.written(SP).is_some()
                            || matches!(step.ins.flow, Flow::Call(_) | Flow::CallIndirect)
                    })
        }) {
            return None;
        }
        let mut writes = HashMap::new();
        let mut slots = HashSet::new();
        let mut actions = Vec::new();
        let mut consumed = Vec::new();
        let mut remaining = self.arguments.as_slice();
        while let Some(&(site, _)) = remaining.first() {
            let call = &g.steps[site.i];
            let Flow::Call(target) = call.ins.flow else {
                return None;
            };
            let h = m.helpers.get(&target)?;
            let math = h.math?;
            let roles: &[&'static str] = match math.op {
                Operation::Split if h.returns => &["whole"],
                Operation::SinCos if !h.returns => &["sin", "cos"],
                _ => return None,
            };
            call.read(V0)?;
            let version = call.written(MEM)?;
            if usize::from(h.args) != roles.len() {
                return None;
            }
            let (width, view) = if math.single { (4, b's') } else { (8, b'd') };
            for (r, &role) in roles.iter().enumerate() {
                let &(arg, start) = remaining.get(r)?;
                let addr = call.read(r as Reg)?;
                let slot = self.slots.get(&start)?;
                if site.i != arg.i
                    || r != arg.n
                    || !self.addresses.contains_key(&addr)
                    || g.uses[addr as usize] != 1
                    || start < sp
                    || start % width != 0
                    || slot.end > 0
                    || slot.end != start.checked_add(width)?
                    || slot.blocked
                    || slot.view != view
                    || writes
                        .insert((start, version), (call.ins.pc, role))
                        .is_some()
                {
                    return None;
                }
                consumed.push(addr);
                slots.insert(start);
            }
            remaining = &remaining[roles.len()..];
            actions.push(((call.ins.pc, 0), Action::MathCall));
        }
        if g.uses.len() > 262144 {
            return None;
        }
        let mut views = vec![0; g.uses.len()];
        let mut used = HashSet::new();
        for start in &slots {
            let slot = self.slots.get(start)?;
            for &site in &slot.sites {
                let s = &g.steps[site.i];
                let mem = s.ins.memory.as_ref()?;
                if !matches!(s.ins.mnemonic.as_str(), "ldr" | "ldur" | "ldp")
                    || mem.base != "sp"
                    || mem.writeback
                    || mem.index.is_some()
                {
                    return None;
                }
                let key = (*start, s.read(MEM)?);
                let &(pc, role) = writes.get(&key)?;
                views[s.written(site.reg(g)?)? as usize] = slot.view;
                used.insert(key);
                actions.push(((s.ins.pc, site.n), Action::MathLoad { pc, role }));
            }
        }
        if used.len() != writes.len() {
            return None;
        }
        scalar_uses(g, &mut views)?;
        p.silent.extend(consumed);
        p.actions.extend(actions);
        // The complete set of borrowed bytes is now private and
        // accounted for. Keep the remaining frame to the ordinary pass.
        for start in slots {
            self.slots.remove(&start);
        }
        self.arguments.clear();
        self.highest_escape = None;
        Some(())
    }
}

// A D load may instead be a packed pair of single-precision values.
// Follow joins to their explicit uses and do not change the interpretation
// of any projected lane or vector. Bound the propagation through loops.
fn scalar_uses(g: &Graph, views: &mut [u8]) -> Option<()> {
    for round in 0..8 {
        let mut changed = false;
        for phi in g
            .blocks
            .iter()
            .flat_map(|b| &b.phis)
            .filter(|p| (V0..crate::graph::FLAGS).contains(&p.reg))
        {
            for &(_, source) in &phi.args {
                let value = views[source as usize];
                if value == 0 {
                    continue;
                }
                let view = &mut views[phi.id as usize];
                if *view == 0 {
                    *view = value;
                    changed = true
                } else if value != *view {
                    return None;
                }
            }
        }
        if !changed {
            break;
        }
        if round == 7 {
            return None;
        }
    }
    for step in &g.steps {
        for &(r, v) in &step.inputs {
            let width = views[v as usize];
            if width == 0 || step.ins.flow == Flow::Return {
                continue;
            }
            // An implicit call operand needs its own prototype proof.
            let skip = usize::from(step.written(r).is_some());
            let mut found = false;
            for arg in step
                .ins
                .operands
                .iter()
                .skip(skip)
                .filter(|x| reg(x) == Some(r))
            {
                if arg.as_bytes().first() != Some(&width) {
                    return None;
                }
                found = true;
            }
            if !found {
                return None;
            }
        }
    }
    Some(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::input::Inputs;

    fn plan(name: &str, words: &[u32]) -> Plan {
        plan_and_base(name, words).0
    }

    // 0x4200 is a synthetic PLT address. All models and words are local.
    fn plan_and_base(name: &str, words: &[u32]) -> (Plan, Id) {
        let mut elf = crate::native::tests::example();
        elf[0x480..0x48b].copy_from_slice(b"Example.dll");
        let data = Inputs {
            elf,
            metadata: crate::metadata::tests::fixture(31, 4),
        };
        let mut m = Model::load(&data).unwrap();
        let helper = crate::helpers::libm::import(name).unwrap();
        m.helpers.insert(0x4200, helper);
        let bytes = words
            .iter()
            .flat_map(|w| w.to_le_bytes())
            .collect::<Vec<_>>();
        let g = Graph::build(
            0x4100,
            &bytes,
            |pc| if pc == 0x4200 { helper.inputs() } else { 0 },
            1 << V0,
        )
        .unwrap();
        let p = Plan::build(&g, |_| Some(0), Some((&m, &Analysis::default())));
        (p, g.steps[0].written(SP).unwrap())
    }

    #[test]
    fn consumed_math_pointer_retires_only_an_unobserved_frame_base() {
        let mut words = [
            0xd10083ff, 0xf9000bfe, 0x910023e0, 0x9400003d, 0xfd4007e0, 0xd503201f, 0xf9400bfe,
            0x910083ff, 0xd65f03c0,
        ];
        let (p, sp) = plan_and_base("modf", &words);
        assert_eq!(p.action(0x410c, 0), Action::MathCall);
        assert!(p.silent(sp));
        words[5] = 0xf94013e9; // ldr x9, [sp,#32] still uses this frame address
        let (p, sp) = plan_and_base("modf", &words);
        assert_eq!(p.action(0x410c, 0), Action::MathCall);
        assert!(!p.silent(sp));
    }

    #[test]
    fn sin_and_cos_are_bound_by_argument_order_not_lowest_address() {
        // sub sp,#32; save LR; x0=sp+12; x1=sp+8; BL; nop; LDP s0,s1...
        let words = [
            0xd10083ff, 0xf9000bfe, 0x910033e0, 0x910023e1, 0x9400003c, 0xd503201f, 0x2d4107e0,
            0xf9400bfe, 0x910083ff, 0xd65f03c0,
        ];
        let p = plan("sincosf", &words);
        assert_eq!(p.action(0x4110, 0), Action::MathCall);
        assert_eq!(
            p.action(0x4118, 0),
            Action::MathLoad {
                pc: 0x4110,
                role: "cos"
            }
        );
        assert_eq!(
            p.action(0x4118, 1),
            Action::MathLoad {
                pc: 0x4110,
                role: "sin"
            }
        );
        let mut swapped = words;
        swapped[2] = 0x910023e0;
        swapped[3] = 0x910033e1;
        assert_eq!(
            plan("sincosf", &swapped).action(0x4118, 0),
            Action::MathLoad {
                pc: 0x4110,
                role: "sin"
            }
        );
        for (i, replacement) in [
            (2, 0x910023e0), // aliased outputs
            (3, 0x910027e1), // unaligned pointer
            (3, 0xaa0003e1), // address re-used
            (5, 0x94000022), // intervening call
            (5, 0xb9000be1), // clobber
            (5, 0x794017e3), // partial alias
            (6, 0x294107e0), // W instead of S
            (6, 0xbd400fe0), // only one result read
        ] {
            let mut reject = words;
            reject[i] = replacement;
            let p = plan("sincosf", &reject);
            assert_eq!(p.action(0x4110, 0), Action::Keep, "{replacement:x}");
            assert!(!matches!(p.action(0x4118, 0), Action::MathLoad { .. }));
        }
        assert_eq!(plan("sincos", &words).action(0x4110, 0), Action::Keep);
    }

    #[test]
    fn two_splits_reusing_a_slot_need_their_own_reaching_versions() {
        let mut words = [
            0xd10083ff, 0xf9000bfe, 0x910023e0, 0x9400003d, 0xfd4007e1, 0x910023e0, 0x9400003a,
            0xfd4007e0, 0xf9400bfe, 0x910083ff, 0xd65f03c0,
        ];
        let p = plan("modf", &words);
        assert_eq!(
            p.action(0x4110, 0),
            Action::MathLoad {
                pc: 0x410c,
                role: "whole"
            }
        );
        assert_eq!(
            p.action(0x411c, 0),
            Action::MathLoad {
                pc: 0x4118,
                role: "whole"
            }
        );
        words.swap(3, 4);
        words[4] = 0x9400003c;
        let p = plan("modf", &words);
        assert_eq!(p.action(0x4110, 0), Action::Keep);
        assert_eq!(p.action(0x4118, 0), Action::Keep);
    }

    #[test]
    fn whole_double_cannot_be_reinterpreted_as_single_after_reload() {
        let words = [
            0xd10083ff, 0xf9000bfe, 0x910023e0, 0x9400003d, 0xfd4007e1,
            0x1e204020, // fmov s0,s1
            0xf9400bfe, 0x910083ff, 0xd65f03c0,
        ];
        assert_eq!(plan("modf", &words).action(0x410c, 0), Action::Keep);
    }
}
