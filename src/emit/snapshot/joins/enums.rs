//! Preserve the declared enum at a word load or call. The width alone
//! cannot establish an enum, and an integer operation such as ADD needs
//! a separate conversion. Require evidence for every use, including
//! implicit uses on phi edges.
use super::*;

impl Writer<'_> {
    pub(super) fn enum_readers(&self, i: usize, r: Reg, t: TypeInfo) -> bool {
        let g = self.g;
        let m = self.model;
        let Some(id) = g.steps[i].written(r) else {
            return false;
        };
        let mut left = g.uses[id as usize];
        if left == 0 || left > 16 {
            return false;
        }
        for (j, s) in g.steps.iter().enumerate().skip(i + 1).take(64) {
            if s.read(r) != Some(id) {
                continue;
            }
            let ok = match (s.ins.flow, s.ins.mnemonic.as_str()) {
                (_, "cmp" | "cbz" | "cbnz") => {
                    matches!(s.ins.operands.as_slice(),[a,b] if a.starts_with('w') && reg(a)==Some(r) && imm(b).is_some())
                }
                (Flow::Return, _) if r == 0 => m
                    .info(m.md.methods[self.id].return_type as u32)
                    .is_some_and(|v| same(t, v)),
                (_, "str" | "stur")
                    if crate::stack::layout(&s.ins) == Some((4, 1))
                        && s.ins.operands[0].starts_with('w')
                        && reg(&s.ins.operands[0]) == Some(r) =>
                {
                    matches!(self.analysis.access(m,s,0,4), Some(Access::Member(owner,f)) if owner==0 && m.md.methods[self.id].flags&16==0 && m.info(f.ty as u32).is_some_and(|v|same(t,v)))
                }
                _ if s.ins.op == Op::Load => {
                    let b = g.blocks.partition_point(|b| b.ops.end <= j);
                    g.blocks[b]
                        .switch
                        .as_ref()
                        .is_some_and(|sw| sw.index == r && sw.load == j && !sw.residual)
                }
                _ => false,
            };
            if !ok {
                return false;
            }
            left -= 1;
            if left == 0 {
                return true;
            }
        }
        false
    }

    pub(super) fn plan_enum_reads(&mut self) {
        let m = self.model;
        for (i, s) in self.g.steps.iter().enumerate() {
            let (ty, r) = match s.ins.flow {
                Flow::Call(pc) if !m.helpers.contains_key(&pc) => {
                    let Some(mid) = m.unique(pc) else {
                        continue;
                    };
                    let f = &m.md.methods[mid];
                    if f.generic_container != -1
                        || m.typedef(f.declaring_type).generic_container != -1
                    {
                        continue;
                    }
                    (f.return_type, 0)
                }
                Flow::Next
                    if matches!(s.ins.mnemonic.as_str(), "ldr" | "ldur")
                        && s.ins.operands.first().is_some_and(|v| v.starts_with('w'))
                        && crate::stack::layout(&s.ins) == Some((4, 1)) =>
                {
                    let Some(Access::Member(_, f) | Access::Static(_, f)) =
                        self.analysis.access(m, s, 0, 4)
                    else {
                        continue;
                    };
                    let Some(r) = reg(&s.ins.operands[0]) else {
                        continue;
                    };
                    (f.ty, r)
                }
                _ => continue,
            };
            let Some(id) = s.written(r) else {
                continue;
            };
            if let Some(info) = m.info(ty as u32)
                && !info.by_ref
                && info.kind == 0x11
                && let Some(word) = crate::infer::enum_storage(m, ty).and_then(|n| m.info(n as u32))
                && matches!(word.kind, 8 | 9)
                && self.enum_readers(i, r, info)
                && let Some(name) = m.public_name(info)
            {
                // This table controls local declarations. Never submit the
                // enum to reference_types (the receiver proof).
                self.reference_joins.insert(id, name);
                self.enum_results.insert(id, word.kind);
            }
        }
    }
}
