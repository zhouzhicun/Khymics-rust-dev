//! A full-width spill needs a matching SSA view at both ends. S, D and Q
//! share a physical register. A slot accessed only as S can still truncate
//! a D at the store or need a zeroed upper lane on a later Q consumer.
use super::{Graph, Slot, layout, reg};
use crate::graph::{FLAGS, V0};

#[derive(Clone, Copy, Default)]
struct View {
    produced: u8,
    consumed: u8,
}

pub(super) struct Views(Vec<View>);

fn view(op: &str) -> u8 {
    match op.as_bytes().first() {
        Some(&width @ (b's' | b'd' | b'q')) => width,
        Some(b'v')
            if op
                .split_once('.')
                .is_some_and(|(_, lanes)| matches!(lanes, "16b" | "8h" | "4s" | "2d")) =>
        {
            b'q'
        }
        _ => b'?',
    }
}

impl Views {
    pub(super) fn collect(g: &Graph) -> Self {
        let mut views = vec![View::default(); g.uses.len()];
        for step in &g.steps {
            let ins = &step.ins;
            let op = ins.mnemonic.as_str();
            if matches!(
                op,
                "mov"
                    | "movz"
                    | "movn"
                    | "add"
                    | "sub"
                    | "mul"
                    | "lsl"
                    | "lsr"
                    | "asr"
                    | "neg"
                    | "sdiv"
                    | "udiv"
            ) && (op != "mov" || ins.operands.get(1).is_some_and(|x| x.starts_with('#')))
                && let Some(dst) = ins.operands.first().filter(|x| x.starts_with('w'))
                && let Some(id) = reg(dst).and_then(|r| step.written(r))
            {
                views[id as usize].produced = b'w';
            }
            // Only operations whose complete output view is explicit.
            // Calls, incoming values, partial lane writes and PHIs do not
            // supply a source width, even if their next use is scalar.
            let defs = match op {
                "ldr" | "ldur" | "ldp" | "ldnp" => layout(ins).map_or(0, |(_, n)| n),
                "fadd" | "fsub" | "fmul" | "fdiv" | "fcsel" | "fmov" | "fcvt" | "ucvtf"
                | "scvtf" | "fabs" | "fneg" | "fsqrt" | "fmax" | "fmin" | "fmadd" | "fmsub"
                | "movi" => 1,
                _ => 0,
            };
            for dst in ins.operands.iter().take(defs) {
                if let Some(r) = reg(dst).filter(|r| (V0..FLAGS).contains(r))
                    && let Some(id) = step.written(r)
                {
                    views[id as usize].produced = view(dst);
                }
            }
            for &(r, id) in &step.inputs {
                if !(V0..FLAGS).contains(&r) {
                    continue;
                }
                let used = &mut views[id as usize].consumed;
                let mut found = false;
                for operand in ins.operands.iter().filter(|o| reg(o) == Some(r)) {
                    let width = view(operand);
                    *used = if *used == 0 || *used == width {
                        width
                    } else {
                        b'?'
                    };
                    found = true;
                }
                if !found {
                    *used = b'?';
                }
            }
        }
        for phi in g.blocks.iter().flat_map(|b| &b.phis) {
            for &(_, id) in &phi.args {
                views[id as usize].consumed = b'?';
            }
        }
        Self(views)
    }

    pub(super) fn matches(&self, g: &Graph, slot: &Slot) -> bool {
        slot.sites.iter().all(|&site| {
            if slot.view == b'w' && (site.load(g) || g.steps[site.i].ins.operands[site.n] == "wzr")
            {
                return true;
            }
            let Some(r) = site.reg(g) else { return false };
            // Graph models V8..V15 as callee-saved. AAPCS64 preserves only
            // their low D lane, so an unbroken Q SSA ID is insufficient.
            if slot.view == b'q' && (V0 + 8..V0 + 16).contains(&r) {
                return false;
            }
            let step = &g.steps[site.i];
            if site.load(g) {
                step.written(r)
                    .is_some_and(|id| self.0[id as usize].consumed == slot.view)
            } else {
                step.read(r)
                    .is_some_and(|id| self.0[id as usize].produced == slot.view)
            }
        })
    }
}
