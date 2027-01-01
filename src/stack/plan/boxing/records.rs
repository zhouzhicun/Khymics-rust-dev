//! Reconstruct the payload before boxing. Every byte and every use of
//! every overlapping slot must be accounted for before changing the plan.
use super::*;
use crate::{
    graph::MEM,
    semantic::{memory::Address, transfer},
};

impl Scan {
    pub(in crate::stack::plan) fn boxed_records(
        &self,
        g: &Graph,
        p: &mut Plan,
        m: &Model<'_>,
        a: &Analysis,
        caller: usize,
        facts: &crate::usage::Facts,
    ) -> Option<()> {
        if self.arguments.is_empty()
            || self.arguments.len() > 64
            || !p.boxed_arguments.is_empty()
            || !self.pointer_slots.is_empty()
        {
            return None;
        }
        let mut floor = self.outgoing_end.unwrap_or(self.stable_frame(g)?);
        for &i in &self.unbounded {
            let n = outgoing_limit(g, i, m, a).or_else(|| footprint::window(m, a, &g.steps[i]))?;
            floor = floor.max(self.call_sp?.checked_add(n)?);
        }
        let versions = self.versions(g, p, m, a, facts);
        let mut claimed = HashSet::new();
        let mut slots = HashSet::new();
        let mut pending = Vec::new();
        let mut reads = HashMap::new();
        let mut actions = Vec::new();
        let mut fields = HashMap::new();
        let mut sources = None;
        for &(site, start) in &self.arguments {
            let (class, addr) = self.box_inputs(g, m, site)?;
            if !facts.class_slots.contains_key(&class)
                || facts.default_classes.iter().any(|&(id, ..)| id == class)
            {
                return None;
            }
            let ty = *facts.classes.get(&class)?;
            let t = m.info(ty as u32)?;
            let (bits, count) = m.hfa(ty)?;
            let lane = i64::from(bits / 8);
            let width = lane * i64::from(count);
            let place = Address::frame(start).lane(width, 0)?;
            if start < floor
                || place.end > 0
                || !matches!(bits, 32 | 64)
                || !(2..=4).contains(&count)
                || start % lane != 0
                || t.kind != 0x11
                || !crate::layout::complete_value(m, t, width)
            {
                return None;
            }
            m.closed_type(ty)?;
            let call = &g.steps[site.i];
            let parts = versions.pieces(place, call.read(MEM)?)?;
            let k = p.locals + pending.len();
            let capture = transfer::capture(m, g, a, site.block, ty, &parts);
            if let Some(ref c) = capture {
                reads.insert(c.at, Some((k, c.array, c.index)));
                for i in 1..parts.len() {
                    reads.insert(c.at + i, None);
                }
            } else {
                let names = m.writable_hfa_members(ty, true)?;
                if names.len() != usize::from(count) {
                    return None;
                }
                fields.insert(k, names);
            }
            for (pos, range) in parts {
                let step = &g.steps[pos];
                let ins = &step.ins;
                let mem = ins.memory.as_ref()?;
                if !matches!(ins.mnemonic.as_str(), "str" | "stur" | "stp")
                    || mem.base != "sp"
                    || mem.index.is_some()
                    || mem.writeback
                    || mem.post_index
                {
                    return None;
                }
                let (size, n) = layout(ins)?;
                for j in 0..n {
                    let part = range.address.lane(size, j)?;
                    let off = part.address.offset;
                    let slot = self.slots.get(&off)?;
                    if slot.blocked
                        || slot.end != part.end
                        || slot.sites.len() > 128
                        || !claimed.insert((pos, j))
                        || !slot.sites.iter().any(|s| s.i == pos && s.n == j)
                        || p.action(ins.pc, j) != Action::Keep
                    {
                        return None;
                    }
                    slots.insert(off);
                    let action = if capture.is_some() {
                        Action::Drop
                    } else {
                        let (view, kind) = if bits == 32 { (b's', 12) } else { (b'd', 13) };
                        if size != lane || slot.view != view {
                            return None;
                        }
                        let v = step.read(reg(ins.operands.get(j)?)?)?;
                        if sources.is_none() {
                            sources = Some(expressions::Sources::build(g, m, caller)?);
                        }
                        sources.as_ref()?.scalar(m, a, v, kind, view, Some(facts))?;
                        Action::BoxPart(k, usize::try_from((off - start) / lane).ok()?)
                    };
                    actions.push(((ins.pc, j), action));
                }
            }
            pending.push((call.ins.pc, call.written(0)?, k, ty, class, addr));
        }
        for off in slots {
            if self
                .slots
                .get(&off)?
                .sites
                .iter()
                .any(|s| !claimed.contains(&(s.i, s.n)))
            {
                return None;
            }
        }
        p.actions.extend(actions);
        p.captures = reads;
        p.box_fields = fields;
        for (pc, out, k, ty, class, addr) in pending {
            p.typed.insert(k, ty);
            p.locals += 1;
            p.reference_loads.insert(out);
            p.boxed_loads.push(class);
            p.silent.insert(addr);
            p.boxed_arguments
                .insert(pc, BoxValue::Parameter(format!("__stack{k}")));
        }
        Some(())
    }
}
