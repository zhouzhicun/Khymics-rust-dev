//! Compare a private implementation to the registered implementation.
//! Normalize the two IL2CPP schedules of a cached metadata slot. Only
//! loading an immutable relocation may be hoisted over another operation;
//! dereferencing the mutable slot must stay after the same helper calls.
use super::*;
use crate::helpers::{Helper, destination, page};

struct Body {
    base: u64,
    ops: Vec<u32>,
}

impl Body {
    fn read(m: &Model<'_>, base: u64) -> Option<Self> {
        let frame = m.native.function_frame(base)?;
        let size = usize::try_from(frame.end.checked_sub(base)?).ok()?;
        if frame.start != base
            || frame.has_lsda()
            || !(256..=4096).contains(&size)
            || !size.is_multiple_of(4)
        {
            return None;
        }
        let ops = m
            .native
            .bytes_at(base, size)?
            .as_chunks::<4>()
            .0
            .iter()
            .copied()
            .map(u32::from_le_bytes)
            .collect();
        Some(Self { base, ops })
    }

    fn pc(&self, i: usize) -> u64 {
        self.base + i as u64 * 4
    }
    fn call(&self, i: usize) -> Option<u64> {
        destination(self.pc(i), self.ops[i], true)
    }
    fn page(&self, i: usize, r: u32) -> Option<u64> {
        let word = self.ops[i];
        if word & 0x9f00001f != 0x90000000 | r {
            return None;
        }
        page(self.pc(i), word)
    }
    fn slot(&self, i: usize, j: usize, r: u32) -> Option<u64> {
        let w = self.ops[j];
        if w & 0xffc003ff != 0xf9400000 | (33 * r) {
            return None;
        }
        self.page(i, r)?.checked_add(u64::from(w >> 10 & 4095) * 8)
    }
}

fn guard(b: &Body, reg: u32, load: usize, store: usize) -> Option<u64> {
    let op = b.ops[load];
    if op & 0xffc003ff != 0x39400008 | (reg << 5)
        || b.ops[store] != op ^ 0x00400000
        || b.ops[store - 1] != 0x52800028
    {
        return None;
    }
    b.page(3, reg)?.checked_add(u64::from(op >> 10 & 4095))
}

fn same_call(a: &Body, i: usize, b: &Body, j: usize) -> Option<u64> {
    let pc = a.call(i)?;
    (pc == b.call(j)?
        && [a, b]
            .iter()
            .all(|f| pc < f.base || pc >= f.pc(f.ops.len())))
    .then_some(pc)
}

// Neither schedule observes the first load of the default string until
// the format test has returned. The TST and the LDR commute.
fn prefix(m: &Model<'_>, a: &Body, b: &Body) -> Option<u64> {
    let x = &a.ops;
    let y = &b.ops;
    let flag = guard(a, 22, 4, 22)?;
    let other = guard(b, 23, 5, 24)?;
    if flag == other
        || !m.native.bss_flag(flag)
        || !m.native.bss_flag(other)
        || x[..3] != [0xa9bd5ffe, 0xa90157f6, 0xa9024ff4]
        || x[..3] != y[..3]
        || x[5..8] != [0xaa0203f4, 0xaa0103f5, 0xaa0003f3]
        || x[5..8] != y[7..10]
        || x[8] != 0x350001e8
        || y[10] != 0x370001e8
        || x[23..25] != [0xaa1503e0, 0xaa1f03e1]
        || x[23..25] != y[25..27]
        || x[28..31] != [0x7200001f, 0xf9400108, 0x9a951115]
        || y[28..31] != [0xf94002c8, 0x7200001f, 0x9a951115]
    {
        return None;
    }
    let mut slots = [0u64; 4];
    for (i, s) in slots.iter_mut().enumerate() {
        let j = 9 + 3 * i;
        let slot = a.slot(j, j + 1, 0)?;
        let helper = same_call(a, j + 2, b, j + 4)?;
        if b.slot(j + 2, j + 3, 0)? != slot
            || !m.native.fixed_pointer(slot)
            || m.helpers.get(&helper)
                != Some(&Helper::new(
                    "il2cpp_codegen_initialize_runtime_metadata",
                    1,
                    true,
                ))
        {
            return None;
        }
        let dest = m.native.pointer(slot)?;
        let (kind, id) = crate::usage::unpack(m.native.pointer(dest)?, m.md.version)?;
        if !m.native.writable_slot(dest) {
            return None;
        }
        match (i, kind) {
            (0 | 1, 1) => {
                m.info(id)?;
            }
            (2 | 3, 5) => {
                m.md.literal(id)?;
            }
            _ => return None,
        }
        *s = slot;
    }
    if a.slot(26, 27, 8)? != slots[2] || b.slot(4, 6, 22)? != slots[2] {
        return None;
    }
    let check = m.md.methods.get(m.unique(same_call(a, 25, b, 27)?)?)?;
    if check.name != "IsNullOrEmpty"
        || check.flags & 16 == 0
        || check.parameters.len() != 1
        || m.ty(check.parameters[0].type_index) != "string"
        || m.ty(check.return_type) != "bool"
    {
        return None;
    }
    Some(slots[3])
}

fn suffix(m: &Model<'_>, a: &Body, b: &Body, slot: u64) -> Option<()> {
    let n = a.ops.len() - 18;
    let x = &a.ops[n..];
    let y = &b.ops[n..];
    let dirty = same_call(a, n + 3, b, n + 5)?;
    // The address of the last string slot crosses the barrier, its load
    // does not. No result register or writeback may differ.
    if a.slot(n + 4, n + 5, 8)? != slot
        || b.slot(n, n + 1, 20)? != slot
        || x[..3] != y[2..5]
        || x[0] != 0xaa1603e0
        || x[1] & 0xffe00fff != 0xf8000c13
        || x[2] != 0xaa1303e1
        || m.helpers.get(&dirty)
            != Some(&Helper::new("il2cpp_codegen_write_barrier_dirty", 1, false))
        || x[6..9] != [0xaa1603e1, 0xa9424ff4, 0xa94157f6]
        || y[7..10] != x[6..9]
        || x[9] != 0xf9400100
        || y[6] != 0xf9400280
        || x[10..12] != [0xaa1f03e2, 0xa8c35ffe]
        || y[10..12] != x[10..12]
    {
        return None;
    }
    let tail = destination(a.pc(n + 12), x[12], false)?;
    if tail != destination(b.pc(n + 12), y[12], false)? {
        return None;
    }
    let f = m.md.methods.get(m.unique(tail)?)?;
    if f.flags & 16 == 0
        || f.parameters.len() != 2
        || m.ty(f.return_type) != "string"
        || m.ty(f.parameters[0].type_index) != "string"
        || m.ty(f.parameters[1].type_index) != "object[]"
    {
        return None;
    }
    for i in n + 13..n + 18 {
        if a.ops[i] == 0xaa1f03e1 && b.ops[i] == a.ops[i] {
            continue;
        }
        let h = m.helpers.get(&same_call(a, i, b, i)?)?;
        if i == n + 17 && !h.noreturn() {
            return None;
        }
    }
    Some(())
}

// Pair the remaining forward CFG. X22/X23 are initially different
// because of the hoist. A use is accepted only after both have the same
// definition on every incoming path. LR and SP never serve as data.
fn middle(a: &Body, b: &Body, known: impl Fn(u64) -> bool) -> Option<()> {
    let n = a.ops.len() - 18;
    let mut dirty = vec![0u128; n + 1];
    dirty[31] = bit(22) | bit(23);
    for i in 31..n {
        let (u, v) = (a.ops[i], b.ops[i]);
        let pc = a.pc(i);
        let ins = crate::arm64::decode(u, pc);
        let (reads, writes) = ins.register_masks();
        if ins.op == Op::Opaque
            || reads & (dirty[i] | bit(30) | bit(SP)) != 0
            || writes & bit(SP) != 0
            || u & 0x3b000000 == 0x18000000
        {
            return None;
        }
        let mut mask = dirty[i];
        if u == 0xaa0003f6 || u == 0xaa0003f7 {
            mask &= !writes;
        }
        dirty[i + 1] |= mask;
        if u & 0x1f000000 == 0x10000000 {
            if a.page(i, u & 31)? != b.page(i, u & 31)? {
                return None;
            }
            continue;
        }
        if let Flow::Call(_) = ins.flow {
            if !known(same_call(a, i, b, i)?) {
                return None;
            }
            continue;
        }
        if u != v {
            return None;
        }
        match ins.flow {
            Flow::Next => {}
            Flow::CallIndirect if u == 0xd63f0120 => {}
            Flow::Conditional(target) => {
                let next = (target.checked_sub(a.base)? / 4) as usize;
                if next <= i || next >= a.ops.len() {
                    return None;
                }
                if next <= n {
                    dirty[next] |= mask;
                } else if next < n + 13 {
                    return None;
                }
            }
            _ => return None,
        }
    }
    (dirty[n] & bit(22) == 0).then_some(())
}

pub(super) fn equivalent(m: &Model<'_>, local: u64, registered: u64) -> Option<()> {
    let a = Body::read(m, local)?;
    let b = Body::read(m, registered)?;
    if a.ops.len() != b.ops.len() || local.abs_diff(registered) < a.ops.len() as u64 * 4 {
        return None;
    }
    let last = prefix(m, &a, &b)?;
    suffix(m, &a, &b, last)?;
    middle(&a, &b, |pc| {
        m.helpers.contains_key(&pc) || m.unique(pc).is_some()
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn require_the_same_callee_and_no_uses_of_hoisted_registers() {
        let build = |base: u64| {
            let mut ops = vec![0xaa0003e0; 64];
            ops[31] = 0xaa0003f6;
            ops[32] = 0xaa1603e0;
            ops[33] = 0x94000000 | ((0x7000 - base - 4 * 33) / 4) as u32;
            Body { base, ops }
        };
        let a = build(0x1000);
        let b = build(0x2000);
        assert!(middle(&a, &b, |t| t == 0x7000).is_some());
        assert!(middle(&a, &b, |_| false).is_none());
        for (i, w) in [(33, b.ops[33] + 1), (32, 0xaa1703e0), (34, 0x90000000)] {
            let mut different = build(0x2000);
            different.ops[i] = w;
            assert!(middle(&a, &different, |_| true).is_none());
        }
        let mut a = build(0x1000);
        let mut b = build(0x2000);
        for w in [0xaa1603e0, 0xaa1e03e0, 0x58000001, 0x14000001] {
            a.ops[31] = w;
            b.ops[31] = w;
            assert!(middle(&a, &b, |_| true).is_none());
        }
        // One incoming edge skips the overwrite of X22.
        for f in [&mut a, &mut b] {
            f.ops[31] = 0xb4000040;
            f.ops[32] = 0xaa0003f6;
            f.ops[33] = 0xaa1603e0;
        }
        assert!(middle(&a, &b, |_| true).is_none());
    }
    #[test]
    fn publication_targets_the_exact_guard_byte() {
        let mut b = Body {
            base: 0x1000,
            ops: vec![0; 10],
        };
        b.ops[3] = 0x90000016;
        b.ops[4] = 0x39400ac8;
        b.ops[8] = 0x52800028;
        b.ops[9] = 0x39000ac8;
        assert_eq!(guard(&b, 22, 4, 9), Some(0x1002));
        for i in [3, 4, 8, 9] {
            b.ops[i] ^= 1;
            assert_eq!(guard(&b, 22, 4, 9), None);
            b.ops[i] ^= 1;
        }
    }
}
