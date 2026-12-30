//! Coalesce two single-use phi destinations at an aggregate return.
//! Edge copies are still emitted by the ordinary parallel-copy planner.
use super::*;
use crate::graph::Block;

impl Writer<'_> {
    pub(in crate::emit) fn joined_result(&mut self, b: &Block, ret: &Step) -> Option<String> {
        if b.phis.len() < 2 || self.parts.is_empty() || ret.ins.word != 0xd65f03c0 {
            return None;
        }
        let ty = self.model.md.methods.get(self.id)?.return_type;
        self.model.pair_size(ty)?;
        let dst = self.model.info(ty as u32)?;
        let low = ret.read(0)?;
        let high = ret.read(1)?;
        let only = |id: Id| {
            id > Id::from(MEM)
                && self.g.uses[id as usize] == 1
                && !self.consumed.contains(&id)
                && !self.values[id as usize].is_empty()
        };
        if !only(low) || !only(high) {
            return None;
        }
        let lo = b.phis.iter().find(|p| p.id == low && p.reg == 0)?;
        let hi = b.phis.iter().find(|p| p.id == high && p.reg == 1)?;
        if lo.args.len() != hi.args.len() || lo.args.len() != b.preds.len() || b.preds.len() < 2 {
            return None;
        }
        let mut edges = Vec::with_capacity(b.preds.len());
        let mut any = false;
        for ((&(a, x), &(b, y)), &pred) in lo.args.iter().zip(&hi.args).zip(&b.preds) {
            if a != Some(pred) || b != a || !only(x) || !only(y) {
                return None;
            }
            let expr = if self.values[x as usize] == "0" && self.values[y as usize] == "0" {
                format!("default({})", self.model.ty(ty))
            } else {
                let &(group, 0) = self.parts.get(&x)? else {
                    return None;
                };
                if self.parts.get(&y) != Some(&(group, 1)) {
                    return None;
                }
                let (from, value) = self.aggregates.get(&group)?;
                let src = self.model.info(*from as u32)?;
                if src.kind != dst.kind || src.data != dst.data || src.by_ref {
                    return None;
                }
                any = true;
                value.clone()
            };
            edges.push((x, expr));
        }
        if !any {
            return None;
        }
        // Each affected producer is a projection or a constant and has no
        // other use. Commit only after checking every predecessor.
        for (id, expr) in edges {
            self.values[id as usize] = expr;
        }
        self.values[high as usize].clear();
        Some(format!("return {};", self.values[low as usize]))
    }
}
