//! A loop can carry the same class pointer through several reload joins.
//! Propagate only from fixed metadata slots. Then invalidate every merge
//! that has an unproved input, including users of other rejected merges.
use super::*;

impl Addresses {
    pub(super) fn with_cycles(
        &self,
        g: &Graph,
        class: &impl Fn(Id) -> Option<i32>,
    ) -> Option<Self> {
        let mut open = Vec::new();
        for p in g.blocks.iter().flat_map(|b| &b.phis) {
            if p.reg < 31
                && !self.classes.contains_key(&p.id)
                && let Some(ty) = class(p.id)
                && p.args.iter().all(|(pred, _)| pred.is_some())
            {
                open.push((p, ty));
                if open.len() > 128 {
                    return None;
                }
            }
        }
        if open.is_empty() {
            return None;
        }
        let mut known = HashMap::new();
        // First discover candidates reached from a real load. A cycle
        // with no known incoming value can never acquire a slot.
        for _ in 0..16 {
            let before = known.len();
            for &(p, ty) in &open {
                if !known.contains_key(&p.id)
                    && let Some(&slot) = p
                        .args
                        .iter()
                        .find_map(|(_, id)| self.classes.get(id).or_else(|| known.get(id)))
                    && matches!(slot.location, Location::Fixed(_))
                    && slot.ty == ty
                {
                    known.insert(p.id, slot);
                }
            }
            if before == known.len() {
                break;
            }
        }
        for _ in 0..16 {
            if known.is_empty() {
                return None;
            }
            let before = known.len();
            for &(p, _) in &open {
                if let Some(slot) = known.get(&p.id)
                    && p.args
                        .iter()
                        .any(|(_, id)| self.classes.get(id).or_else(|| known.get(id)) != Some(slot))
                {
                    known.remove(&p.id);
                }
            }
            if before == known.len() {
                let mut next = self.clone();
                // The reverse walk cannot retire cyclic users one by one.
                // Charge only the phi edges here. Every non-phi use still
                // needs its own independent guard or static-field proof.
                for (p, _) in open {
                    if let Some(&slot) = known.get(&p.id) {
                        next.cyclic.insert(p.id);
                        next.classes.insert(p.id, slot);
                        for &(_, id) in &p.args {
                            next.cover(id, 1);
                        }
                    }
                }
                for s in &g.steps {
                    if let Some((dst, base, off)) = pointer(s)
                        && self.statics == Some(off)
                        && known.contains_key(&base)
                    {
                        next.storage.insert(dst, base);
                        if self.retired(g, dst) {
                            next.cover(base, 1);
                        }
                    }
                }
                return Some(next);
            }
        }
        None
    }
}
