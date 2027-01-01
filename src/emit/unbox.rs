//! UnBoxNullable_internal itself performs no cast check. A managed cast
//! is sound only on the null and matching-element edges of the caller.
pub(super) mod checked;
use super::*;
use crate::graph::SP;

fn checked(g: &Graph, at: usize) -> Option<()> {
    let b = g.blocks.partition_point(|b| b.ops.end <= at);
    let test = b.checked_sub(2)?;
    let entry = &g.blocks[test];
    let guard = &g.blocks[test + 1];
    let target = &g.blocks[b];
    let [a, d] = target.preds.as_slice() else {
        return None;
    };
    if !((*a == test && *d == test + 1) || (*d == test && *a == test + 1))
        || guard.preds.as_slice() != [test]
        || at != target.ops.start + 1
    {
        return None;
    }
    let s = &g.steps[at];
    let cbz = &g.steps[entry.ops.end - 1];
    let [klass, expected, cmp, bad] = &g.steps[guard.ops.clone()] else {
        return None;
    };
    let Flow::Conditional(fail) = bad.ins.flow else {
        return None;
    };
    if cbz.ins.word & 0xff00001f != 0xb4000000
        || cbz.ins.flow != Flow::Conditional(target.start)
        || fail == target.start
        || bad.ins.word & 0xff00001f != 0x54000001
        || klass.ins.word != 0xf9400009
        || expected.ins.word != 0xf9402028
        || cmp.ins.word != 0xeb08013f
        || cbz.read(0)? != s.read(0)?
        || klass.read(0)? != s.read(0)?
        || expected.read(1)? != s.read(1)?
        || klass.read(MEM)? != s.read(MEM)?
        || expected.read(MEM)? != s.read(MEM)?
        || g.steps[at - 1].ins.word & 0xffe0ffff != 0xaa0003e2
    {
        return None;
    }
    Some(())
}

// Follow only single-entry fallthroughs. Track each observed memory
// version exactly, allowing a plain disjoint spill, never another call.
fn reloads(
    g: &Graph,
    stack: &crate::stack::Plan,
    at: usize,
    start: i64,
    n: usize,
) -> Option<Vec<(u64, usize)>> {
    let mut b = g.blocks.partition_point(|b| b.ops.end <= at);
    let mut version = g.steps[at].written(MEM)?;
    let end = start + 4 * (1 + n as i64);
    let mut uses = Vec::new();
    for (i, s) in g.steps.iter().enumerate().skip(at + 1).take(24) {
        if i == g.blocks[b].ops.end {
            let next = g.blocks.get(b + 1)?;
            if next.preds.as_slice() != [b]
                || !next.phis.is_empty()
                || !g.blocks[b].edges.contains(&next.start)
            {
                return None;
            }
            b += 1;
        }
        if s.written(SP).is_some()
            || !matches!(s.ins.flow, Flow::Next | Flow::Conditional(_))
            || matches!(s.ins.op, Op::Opaque | Op::Atomic)
        {
            return None;
        }
        if let Some(new) = s.written(MEM) {
            let offset = *stack.get(&s.ins.pc)?;
            let (width, parts) = crate::stack::layout(&s.ins)?;
            if s.ins.op != Op::Store
                || s.read(MEM)? != version
                || (offset < end && offset + width * parts as i64 > start)
            {
                return None;
            }
            version = new;
            continue;
        }
        if s.ins.op != Op::Load {
            continue;
        }
        let Some(&offset) = stack.get(&s.ins.pc) else {
            continue;
        };
        let (width, parts) = crate::stack::layout(&s.ins)?;
        if offset >= end || offset + width * parts as i64 <= start {
            continue;
        }
        if s.read(MEM)? != version || s.ins.memory.as_ref()?.writeback {
            return None;
        }
        for j in 0..parts {
            let k = uses.len();
            let source = s.ins.operands.get(j)?;
            let r = reg(source)?;
            s.written(r)?;
            if k > n
                || offset + width * j as i64 != start + 4 * k as i64
                || stack.action(s.ins.pc, j) != crate::stack::Action::Keep
                || (k == 0 && !(s.ins.mnemonic == "ldrb" && width == 1 && source.starts_with('w')))
                || (k > 0
                    && !(matches!(s.ins.mnemonic.as_str(), "ldp" | "ldr")
                        && width == 4
                        && source.starts_with('s')))
            {
                return None;
            }
            uses.push((s.ins.pc, j));
        }
        if uses.len() == n + 1 {
            return Some(uses);
        }
    }
    None
}

impl Writer<'_> {
    // A mutable indirection can carry a useful speculative type for
    // inference. It cannot prove the layout of the class at this call.
    pub(super) fn fixed_class(&self, id: Id) -> Option<i32> {
        let ty = self.analysis.class(id)?;
        ((self.facts.class_slots.contains_key(&id) && self.facts.classes.get(&id) == Some(&ty))
            || self.facts.resolved_classes.get(&id) == Some(&ty))
        .then_some(ty)
    }

    pub(super) fn unbox_nullable(&mut self, s: &Step, c: &mut Code) -> Option<()> {
        if self.g.uses[s.written(0)? as usize] != 0 || self.g.steps[self.at].ins.pc != s.ins.pc {
            return None;
        }
        checked(self.g, self.at)?;
        let m = self.model;
        let ty = self.fixed_class(s.read(1)?)?;
        pair::nullable::nullable_flag(m, ty)?;
        let [flag, value] = crate::layout::fields(m, ty)? else {
            return None;
        };
        let (bits, n) = m.hfa(value.ty)?;
        let fields = m.hfa_members(value.ty)?;
        let name = m.closed_type(value.ty)?;
        let mut area = None;
        crate::stack::call_frames(self.g, |pc, sp, r| {
            if pc == s.ins.pc {
                area = r[2].map(|p| (sp, p));
            }
        });
        let (sp, start) = area?;
        if bits != 32
            || value.offset != 20
            || value.number != flag.number + 1
            || value.width != 4 * i64::from(n)
            || start % 4 != 0
            || start < sp
            || start > -(4 + value.width)
        {
            return None;
        }
        let reads = reloads(self.g, &self.stack, self.at, start, fields.len())?;
        let local = format!("__nullable_{:X}", s.ins.pc);
        let input = self.get(s, 0);
        let _ = writeln!(self.decls, "    {name}? {local};");
        c.body
            .push(format!("{local} = ({name}?)(object)({input});"));
        // Keep the actual frame observable even to unknown aliases. No
        // whole-struct write: the bytes after hasValue retain old contents.
        for (i, field) in fields.iter().enumerate() {
            let expr = format!("{local}.GetValueOrDefault().{field}");
            c.body.push(format!(
                "Native.StackWrite4({}, {expr});",
                start + 4 + 4 * i as i64
            ));
            self.nullable_reads.insert(reads[i + 1], (expr, "float"));
        }
        let flag = format!("({local}.HasValue ? 1 : 0)");
        c.body.push(format!("Native.StackWrite1({start}, {flag});"));
        self.nullable_reads.insert(reads[0], (flag, "int"));
        Some(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    fn probe(change: Option<(usize, u32)>) -> (bool, bool) {
        let mut words: [u32; 15] = [
            0xd10083ff, 0x910003f4, 0xb40000a0, // frame and null bypass
            0xf9400009, 0xf9402028, 0xeb08013f, 0x540000e1, 0xaa1403e2, 0x94000080, 0xd503201f,
            0x39400288, 0x2d408680, 0xbd400e82, 0x910083ff, 0xd65f03c0,
        ];
        if let Some((i, w)) = change {
            words[i] = w;
        }
        let bytes = words
            .into_iter()
            .flat_map(u32::to_le_bytes)
            .collect::<Vec<_>>();
        let g = Graph::build(0x1000, &bytes, |_| 7, 1).unwrap();
        let plan = crate::stack::Plan::new(&g, |_| None);
        (
            checked(&g, 8).is_some(),
            reloads(&g, &plan, 8, -32, 3).is_some(),
        )
    }
    #[test]
    fn accept_null_or_same_runtime_element_class_only() {
        assert_eq!(probe(None), (true, true));
        for (i, w) in [
            (2, 0xb50000a0),
            (2, 0xb40000a1),
            (3, 0xf9400409),
            (4, 0xf9402428),
            (5, 0xeb08015f),
            (6, 0x540000e0),
            (7, 0xaa1403e0),
        ] {
            assert!(!probe(Some((i, w))).0, "{i} {w:x}");
        }
    }
    #[test]
    fn disjoint_spill_forwards_but_alias_unknown_write_or_new_call_does_not() {
        assert!(probe(Some((9, 0xb90013ed))).1);
        for (i, w) in [
            (9, 0x390003e9),
            (9, 0xb9000fe9),
            (9, 0xb9000269),
            (9, 0x94000040),
            (10, 0xb9400288),
            (11, 0x2d410680),
            (12, 0xbd400a82),
        ] {
            assert!(!probe(Some((i, w))).1, "{i} {w:x}");
        }
    }
}
