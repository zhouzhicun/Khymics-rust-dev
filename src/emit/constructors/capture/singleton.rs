//! A cached instance callback can bind the actual value already loaded
//! from a static readonly field. Do not substitute another field access
//! or move the class initializer. Verify the publication first.
use super::*;
use crate::infer::Access;

impl Writer<'_> {
    pub(super) fn readonly_receiver(&self, rx: Id, owner: u32) -> Option<()> {
        let m = self.model;
        let caller = m.md.methods.get(self.id)?.declaring_type;
        let d = m.md.types.get(owner as usize)?;
        let c = m.md.types.get(caller as usize)?;
        // A private nested class is visible to its enclosing class and
        // siblings. Reject unrelated classes even within the same image.
        let parent = m.info(d.declaring_type as u32)?.definition?;
        if d.flags & 0x107 != 0x103
            || d.flags & 0x80 != 0
            || d.method_count > 1024
            || m.image_of_type.get(caller as usize)? != m.image_of_type.get(owner as usize)?
            || !(caller == owner || caller == parent || c.declaring_type == d.declaring_type)
        {
            return None;
        }
        let load = self.g.steps[self.at.saturating_sub(32)..self.at]
            .iter()
            .rev()
            .find(|x| x.outputs.iter().any(|&(_, id)| id == rx))?;
        if load.ins.mnemonic != "ldr" || load.ins.memory.as_ref()?.writeback {
            return None;
        }
        let Access::Static(t, f) = self.analysis.access(m, load, 0, 8)? else {
            return None;
        };
        let ty = m.info(f.ty as u32)?;
        if t != d.byval_type
            || !f.is_static
            || f.offset != 0
            || ty.attributes & 0x77 != 0x36
            || ty.by_ref
            || ty.kind != 0x12
            || ty.definition != Some(owner)
        {
            return None;
        }
        let start = d.method_start as usize;
        let mut initializers =
            m.md.methods
                .get(start..start + d.method_count as usize)?
                .iter()
                .enumerate()
                .filter(|(_, f)| f.name == ".cctor");
        let (index, init) = initializers.next()?;
        if initializers.next().is_some()
            || init.declaring_type != owner
            || init.flags & 16 == 0
            || !init.parameters.is_empty()
            || init.generic_container != -1
            || m.info(init.return_type as u32)?.kind != 1
        {
            return None;
        }
        let (pc, code) = m.body(start + index, 26).ok()?;
        if m.unique(pc) != Some(start + index) {
            return None;
        }
        let (chunks, []) = code.as_chunks::<4>() else {
            return None;
        };
        let words = <&[[u8; 4]; 26]>::try_from(chunks)
            .ok()?
            .map(u32::from_le_bytes);
        let slot = publication(
            pc,
            &words,
            crate::infer::statics_offset(m.md.version)?,
            |addr, kind| {
                if kind == "ctor" {
                    let id = m.unique(addr)?;
                    let ctor = m.md.methods.get(id)?;
                    (instance(m, ctor)
                        && ctor.parameters.is_empty()
                        && (ctor.declaring_type == owner || direct_base(m, owner, ctor).is_some()))
                    .then_some(())
                } else {
                    (m.helpers.get(&addr)?.name == kind).then_some(())
                }
            },
        )?;
        if !m.native.fixed_pointer(slot) {
            return None;
        }
        let target = m.native.pointer(slot)?;
        if !m.native.writable_slot(target) {
            return None;
        }
        let (tag, id) = crate::usage::unpack(m.native.pointer(target)?, m.md.version)?;
        (tag == 1 && id == d.byval_type as u32).then_some(())
    }
}

// A bounded leaf check, without recursively lifting the initializer.
// Both ADRP/LDR pairs must resolve to the same fixed slot. The guard
// may skip metadata publication but never allocation or the store.
fn publication(
    pc: u64,
    w: &[u32; 26],
    offset: i64,
    call: impl Fn(u64, &str) -> Option<()>,
) -> Option<u64> {
    let at = |i: usize| pc.checked_add((i * 4) as u64);
    let page = |i: usize, r: u32| {
        let word = w[i];
        if word & 0x9f00_001f != 0x9000_0000 | r {
            return None;
        }
        let imm = (((word >> 5) & 0x7ffff) << 2) | ((word >> 29) & 3);
        (at(i)? & !4095).checked_add_signed(((i64::from(imm) << 43) >> 43) << 12)
    };
    let disp = |i: usize| u64::from(w[i] >> 10 & 0xfff);
    let target = |i: usize, tail: bool| {
        if w[i] >> 26 != if tail { 5 } else { 37 } {
            return None;
        }
        at(i)?.checked_add_signed(i64::from(((w[i] << 6) as i32) >> 4))
    };
    let mask = 0xffc0_03ff;
    if w[..2] != [0xf81e0ffe, 0xa9014ff4]
        || w[4] & mask != 0x39400268
        || w[5] & mask != 0xf9400294
        || w[6] != 0x370000c8
        || w[8] & mask != 0xf9400000
        || w[10] != 0x52800028
        || w[11] & mask != 0x39000268
        || disp(4) != disp(11)
        || w[12] != 0xf9400280
    {
        return None;
    }
    page(2, 19)?;
    let slot = page(3, 20)?.checked_add(disp(5) * 8)?;
    if page(7, 0)?.checked_add(disp(8) * 8)? != slot {
        return None;
    }
    // Preserve the allocated object in X19 across its constructor;
    // the same X19 must initialize field zero and feed the GC barrier.
    if w[14..16] != [0xaa1f03e1, 0xaa0003f3]
        || w[17..19] != [0xf9400288, 0xaa1303e1]
        || w[19] & mask != 0xf9400108
        || disp(19) * 8 != u64::try_from(offset).ok()?
        || w[20..23] != [0xf9000113, 0xf9400288, 0xa9414ff4]
        || w[23] != w[19] & !31
        || w[24] != 0xf84207fe
    {
        return None;
    }
    call(
        target(9, false)?,
        "il2cpp_codegen_initialize_runtime_metadata",
    )?;
    call(target(13, false)?, "il2cpp_object_new")?;
    call(target(16, false)?, "ctor")?;
    call(target(25, true)?, "il2cpp_codegen_write_barrier_dirty")?;
    Some(slot)
}

#[cfg(test)]
#[test]
fn cached_delegate_requires_the_actual_initialization_and_publication() {
    // Two page references to the same slot, with synthetic call targets.
    let code = [
        0xf81e0ffe, 0xa9014ff4, 0x90000013, 0xb0000014, 0x39400a68, 0xf9400e94, 0x370000c8,
        0xb0000000, 0xf9400c00, 0x94000011, 0x52800028, 0x39000a68, 0xf9400280, 0x94000022,
        0xaa1f03e1, 0xaa0003f3, 0x94000033, 0xf9400288, 0xaa1303e1, 0xf9405d08, 0xf9000113,
        0xf9400288, 0xa9414ff4, 0xf9405d00, 0xf84207fe, 0x17ffffbb,
    ];
    let check = |words: &[u32; 26], off| {
        publication(0x8060, words, off, |target, name| {
            let expected = match name {
                "il2cpp_codegen_initialize_runtime_metadata" => 0x8060 + 4 * (9 + 0x11),
                "il2cpp_object_new" => 0x8060 + 4 * (13 + 0x22),
                "ctor" => 0x8060 + 4 * (16 + 0x33),
                "il2cpp_codegen_write_barrier_dirty" => 0x8060 - 4 * (0x45 - 25),
                _ => return None,
            };
            (target == expected).then_some(())
        })
    };
    assert_eq!(check(&code, 184), Some(0x9018));
    assert_eq!(check(&code, 192), None);
    for i in 0..26 {
        let mut changed = code;
        changed[i] = 0xd503201f;
        assert_eq!(check(&changed, 184), None, "nop at {i}");
    }
    for (i, flip) in [
        (5, 1 << 10),
        (6, 1 << 5),
        (7, 1 << 29),
        (11, 1 << 10),
        (13, 1),
        (15, 1 << 16),
        (16, 1),
        (20, 1 << 10),
        (20, 1),
        (23, 1 << 10),
        (25, 1),
    ] {
        let mut changed = code;
        changed[i] ^= flip;
        assert_eq!(check(&changed, 184), None, "mutation at {i}");
    }
    let mut moved = code;
    for i in [3, 7] {
        moved[i] = moved[i] & 31 | 0xf0ff_ffe0;
    }
    assert_eq!(check(&moved, 184), Some(0x7018));
}
