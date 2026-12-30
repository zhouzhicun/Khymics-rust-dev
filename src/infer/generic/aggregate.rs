//! AAPCS64 indirect composites. A value larger than 16 bytes that is not
//! homogeneous travels via an argument copy or an X8 result address.
use super::*;
use crate::graph::MEM;
impl Analysis {
    pub(crate) fn special_result(
        &self,
        m: &Model<'_>,
        pc: u64,
        sig: &crate::metadata::MethodDef,
    ) -> u128 {
        if self.auto_pairs.contains(&pc) {
            3
        } else if self.buffered_delegates.contains_key(&pc)
            || self.indirect_values.get(&pc).is_some_and(|a| a.reg == 8)
        {
            0
        } else {
            m.result_mask(sig)
        }
    }

    pub(super) fn aggregate(
        &self,
        prior: &[Step],
        call: &Step,
        result: Id,
        hidden: u8,
        (sp, offsets): (i64, [Option<i64>; 9]),
        (reg, bytes): (u8, u8),
    ) -> Option<Indirect> {
        let pos = prior.iter().rposition(|p| p.written(0) == Some(result))?;
        let get = &prior[pos];
        let mem = get.written(MEM)?;
        if !private_target(call, hidden)
            || (0..hidden).any(|r| call.read(r).is_none_or(|v| self.root(v) == result))
            || call.read(hidden).map(|v| self.root(v)) != Some(result)
            || !self.local_resolution(prior, call, result, true, Some(mem))
        {
            return None;
        }
        Self::indirect_copy(&prior[pos + 1..], call, mem, (sp, offsets), (reg, bytes))
    }
    pub(in crate::infer) fn indirect_copy(
        ops: &[Step],
        call: &Step,
        mem: Id,
        (sp, offsets): (i64, [Option<i64>; 9]),
        (reg, bytes): (u8, u8),
    ) -> Option<Indirect> {
        let offset = offsets[reg as usize]?;
        let end = offset.checked_add(i64::from(bytes))?;
        if offset < sp || end > 0 {
            return None;
        }
        // X8 is implicit: require an actual, full-width definition after
        // the resolver, never a surviving incoming or clobbered address.
        let def = ops.iter().rev().find(|s| s.written(reg).is_some())?;
        if def.ins.word & 0xffc00000 != 0x91000000
            || !matches!((def.ins.word >> 5) & 31, 29 | 31)
            || (reg != 8 && def.written(reg) != call.read(reg))
        {
            return None;
        }
        let mut version = mem;
        let mut stores = Vec::new();
        for step in ops {
            if step.ins.flow != Flow::Next || step.written(SP).is_some() {
                return None;
            }
            if let Some(next) = step.written(MEM) {
                let m = step.ins.memory.as_ref()?;
                if reg == 8
                    || step.read(MEM) != Some(version)
                    || m.base != "sp"
                    || m.index.is_some()
                    || m.writeback
                    || m.post_index
                    || m.offset < 0
                    || !matches!(step.ins.mnemonic.as_str(), "str" | "stur" | "stp")
                {
                    return None;
                }
                let (width, n) = stack::layout(&step.ins)?;
                let lo = sp.checked_add(m.offset)?;
                let hi = lo.checked_add(width * n as i64)?;
                stores.push((lo, hi));
                version = next;
            }
        }
        if call.read(MEM) != Some(version) || reg != 8 && !exact_copy(stores, offset, end) {
            return None;
        }
        Some(Indirect { reg, offset, bytes })
    }
}

// Reject partial, overlapping or unrelated writes. The actual stack stores
// stay in program order; the sort is only for checking interval coverage.
fn exact_copy(mut stores: Vec<(i64, i64)>, mut next: i64, end: i64) -> bool {
    stores.sort_unstable();
    for (lo, hi) in stores {
        if lo != next || hi <= lo {
            return false;
        }
        next = hi;
    }
    next == end
}

#[cfg(test)]
mod tests {
    use super::*;

    fn check(ops: &[u32], reg: u8) -> Option<i64> {
        let data = [0xd10203ffu32, 0xf9400400, 0x94000080] // sub sp,sp,#128; descriptor; resolver
            .into_iter()
            .chain(ops.iter().copied())
            .chain([0xd63f0120, 0xd65f03c0])
            .flat_map(u32::to_le_bytes)
            .collect::<Vec<_>>();
        let g = Graph::build(0x1000, &data, |_| 3, 0).unwrap();
        let mut a = Analysis::default();
        a.track(&g);
        let i = g.steps.len() - 2;
        let call = &g.steps[i];
        let frame = stack::indirect_frames(&g)[&call.ins.pc];
        a.aggregate(
            &g.steps[..i],
            call,
            g.steps[2].written(0)?,
            if reg == 8 { 1 } else { 2 },
            frame,
            (reg, 32),
        )
        .map(|x| x.offset)
    }

    #[test]
    fn indirect_result_requires_local_x8_and_exact_pointer_versions() {
        let steps = [0xaa0003e1, 0xf9400429, 0x910083e8, 0xaa1303e0]; // hidden, pointer, X8=SP+32, receiver
        assert_eq!(check(&steps, 8), Some(-96));
        for (i, word) in [
            (0, 0xaa1203e1), // different hidden descriptor
            (1, 0xf9400029), // non-virtual pointer
            (2, 0x110083e8), // truncated address
            (2, 0x9101c3e8), // crosses entry SP
            (2, 0x910083ea), // no X8 result
        ] {
            let mut changed = steps;
            changed[i] = word;
            assert_eq!(check(&changed, 8), None);
        }
        for word in [0xf90003e1, 0x940000a0, 0xd10043ff] {
            let mut changed = steps.to_vec();
            changed.insert(3, word);
            assert_eq!(check(&changed, 8), None);
        }
    }

    #[test]
    fn argument_copy_requires_complete_private_writes_to_the_same_range() {
        let steps = [0xaa0003e2, 0xf9400409, 0x910083e1, 0xaa1303e0, 0xad0103e1];
        assert_eq!(check(&steps, 1), Some(-96));
        for (i, word) in [
            (2, 0x9100c3e1), // pointer to a different slot
            (4, 0x3d800be1), // only half
            (4, 0xad010261), // object write
            (4, 0xad0203e1), // unrelated stack write
        ] {
            let mut changed = steps;
            changed[i] = word;
            assert_eq!(check(&changed, 1), None);
        }
        assert!(exact_copy(vec![(-32, -16), (-48, -32)], -48, -16));
        assert!(!exact_copy(vec![(-48, -32), (-40, -16)], -48, -16));
        assert!(!exact_copy(vec![(-48, -32), (-24, -16)], -48, -16));
    }
}
