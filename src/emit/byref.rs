//! A formal managed reference denotes caller storage. Preserve each read at
//! its machine location, even if another parameter could alias that storage.
use super::*;

#[derive(Default)]
pub(super) struct Plan {
    enabled: u8,
    kinds: [u8; 8],
}

fn access(s: &Step, r: Reg, kind: u8) -> bool {
    let ins = &s.ins;
    let Some(mem) = &ins.memory else { return false };
    if reg(&mem.base) != Some(r)
        || mem.index.is_some()
        || mem.offset != 0
        || mem.writeback
        || mem.post_index
        || !matches!(ins.mnemonic.as_str(), "ldr" | "str" | "ldur" | "stur")
    {
        return false;
    }
    let Some(v) = ins.operands.first() else {
        return false;
    };
    if ins.op == Op::Store && reg(v) == Some(r)
        || ins.op == Op::Load && reg(v).and_then(|dst| s.written(dst)).is_none()
    {
        return false;
    }
    match (kind, v.as_bytes().first()) {
        (8, Some(b'w')) | (12, Some(b's')) | (13, Some(b'd')) => true,
        (12, Some(b'w')) | (13, Some(b'x')) => ins.op == Op::Store,
        _ => false,
    }
}

impl Plan {
    pub(super) fn new(
        m: &Model<'_>,
        g: &Graph,
        a: &crate::infer::Analysis,
        params: &[Option<i32>; 8],
        exceptional: bool,
    ) -> Self {
        let mut p = Self::default();
        let mut out = 0;
        for (r, ty) in params.iter().enumerate() {
            if let Some(t) = ty.and_then(|ty| m.info(ty as u32))
                && t.by_ref
                && matches!(t.kind, 8 | 12 | 13)
                && t.attributes & 1 == 0
                // Only the normal CFG participates in definite assignment.
                && !(exceptional && t.attributes&2!=0)
            {
                p.enabled |= 1 << r;
                p.kinds[r] = t.kind;
                if t.attributes & 2 != 0 {
                    out |= 1 << r;
                }
            }
        }
        if p.enabled == 0 {
            return p;
        }
        // Refuse a partial conversion of a pointer that is also used as
        // data, merged into a phi or passed to an unmodelled operation.
        let mut facts = Vec::new();
        for b in &g.blocks {
            for phi in &b.phis {
                for &(_, v) in &phi.args {
                    let root = a.root(v);
                    if root < 8 {
                        p.enabled &= !(1 << root);
                    }
                }
            }
            let (mut read, mut written) = (0, 0);
            for s in &g.steps[b.ops.clone()] {
                for &(r, v) in &s.inputs {
                    if r >= crate::graph::SP {
                        continue;
                    }
                    let root = a.root(v);
                    if root >= 8 || p.enabled & (1 << root) == 0 {
                        continue;
                    }
                    if s.ins.word & 0xffe0_ffe0 == 0xaa00_03e0
                        && s.written((s.ins.word & 31) as Reg)
                            .is_some_and(|dst| a.root(dst) == root)
                    {
                        continue;
                    }
                    let bit = 1 << root;
                    if !access(s, r, p.kinds[root as usize]) {
                        p.enabled &= !bit;
                    } else if s.ins.op == Op::Load {
                        read |= bit & !written;
                    } else {
                        written |= bit;
                    }
                }
            }
            if p.enabled == 0 {
                return p;
            }
            if out != 0 {
                facts.push((read, written, 0u8));
            }
        }
        // A bit means there exists a path from the entry without a
        // preceding write. Iterate only at joins that gain such a path.
        if out & p.enabled != 0 && !facts.is_empty() {
            let mut work = vec![(0, out)];
            while let Some((i, pending)) = work.pop() {
                let (read, written, seen) = &mut facts[i];
                let incoming = pending & p.enabled & !*seen;
                if incoming == 0 {
                    continue;
                }
                *seen |= incoming;
                p.enabled &= !(incoming & *read);
                let left = incoming & !*written;
                if left == 0 {
                    continue;
                }
                let b = &g.blocks[i];
                if b.edges.is_empty() {
                    let terminal = g.steps[b.ops.clone()].last().is_some_and(|s| {
                        let Flow::Call(pc) = s.ins.flow else {
                            return false;
                        };
                        m.helpers.get(&pc).is_some_and(|h| h.noreturn())
                    });
                    if !terminal {
                        p.enabled &= !left;
                    }
                }
                for target in &b.edges {
                    if let Some(&next) = g.index.get(target) {
                        work.push((next, left));
                    } else {
                        p.enabled &= !left;
                    }
                }
            }
        }
        p
    }
    pub(super) fn copied_address(&self, s: &Step, a: &crate::infer::Analysis) -> bool {
        s.ins.word & 0xffe0_ffe0 == 0xaa00_03e0
            && s.written((s.ins.word & 31) as Reg).is_some_and(|id| {
                let root = a.root(id);
                root < 8 && self.enabled & (1 << root) != 0
            })
    }
    pub(super) fn active(&self) -> bool {
        self.enabled != 0
    }
}
impl Writer<'_> {
    pub(super) fn scalar_reference(
        &mut self,
        s: &Step,
        base: Reg,
        bytes: i64,
        c: &mut Code,
    ) -> Option<()> {
        let root = self.analysis.root(s.read(base)?) as usize;
        let kind = *self.byref.kinds.get(root)?;
        if self.byref.enabled & (1 << root) == 0 || !access(s, base, kind) {
            return None;
        }
        let arg = &self.values[root];
        if s.ins.op == Op::Load {
            self.assign(s, reg(s.ins.operands.first()?)?, arg.clone(), true, c);
        } else {
            let value = if kind == 8 {
                if let Some(bits) = self.constants.stored_bits(s, 0) {
                    (bits as i32).to_string()
                } else {
                    let value = self.arg(s, 0);
                    let source = reg(&s.ins.operands[0]).and_then(|r| s.read(r));
                    if source.is_some_and(|id| {
                        self.entry_integer(id) == Some(8)
                            || self.arithmetic_types.get(&id) == Some(&8)
                    }) {
                        value
                    } else if value
                        .bytes()
                        .all(|c| c.is_ascii_alphanumeric() || c == b'_')
                    {
                        format!("unchecked((int){value})")
                    } else {
                        format!("unchecked((int)({value}))")
                    }
                }
            } else if let Some(literal) = self.constants.stored_float(s, 0, bytes) {
                literal
            } else if s.ins.operands[0].starts_with(['w', 'x']) {
                let (convert, ty) = if bytes == 4 {
                    ("Int32BitsToSingle", "int")
                } else {
                    ("Int64BitsToDouble", "long")
                };
                format!(
                    "global::System.BitConverter.{convert}(unchecked(({ty})({})))",
                    self.arg(s, 0)
                )
            } else {
                self.arg(s, 0)
            };
            c.body.push(format!("{arg} = {value};"));
        }
        Some(())
    }
}
