//! A caught managed exception can provide a virtual string getter to
//! a log call. Keep its evaluation before the logger's class initializer.
use crate::{
    graph::exception::Wrapper,
    helpers::{destination, page},
    infer::Analysis,
    usage::unpack,
};

fn operands(saved: u32, w: impl Fn(u64) -> Option<u32>) -> Option<(i64, i64)> {
    let guard = w(0)?;
    let klass = w(1)? & 31;
    let pair = w(3)?;
    let target = pair & 31;
    if guard & 0xff00001f != 0xb4000000 | saved
        || !(2..=17).contains(&klass)
        || !(2..=17).contains(&target)
        || w(1)? != 0xf9400000 | saved << 5 | klass
        || w(2)? != 0xaa0003e0 | saved << 16
        || pair & !0x001f8000 != 0xa9400400 | klass << 5 | target
        || w(4)? != 0xd63f0000 | target << 5
        || w(5)? != 0xaa0003e0 | saved
        || w(9)? != 0xaa0003e1 | saved << 16
        || w(10)? != 0xaa1f03e2
        || w(12)? != 0xaa0003e0 | saved
    {
        return None;
    }
    Some((
        i64::from((guard << 8) as i32 >> 13) * 4,
        i64::from(pair >> 15 & 63) * 8,
    ))
}

pub(super) fn prefix(w: &Wrapper<'_>, pc: u64, saved: u32, ty: u32) -> Option<String> {
    let m = w.model;
    let op = |i: u64| w.code.word(pc + i * 4);
    let (delta, offset) = operands(saved, op)?;
    let null = pc.checked_add_signed(delta)?;
    w.call(null, "il2cpp_codegen_throw_null_reference_exception")?;
    for p in [null, pc + 16, pc + 32, pc + 44] {
        if w.site(p)?.landing_pad.is_some() {
            return None;
        }
    }
    // Verify the actual ABI vtable offset on the tested System.Exception.
    // Other getters returning string (Source, StackTrace) are distinct.
    w.system_exception(ty)?;
    let getter = &m.md.methods[Analysis::virtual_at_offset(m, ty as i32, offset)?];
    let string = |t: i32| m.info(t as u32).is_some_and(|t| !t.by_ref && t.kind == 14);
    if getter.name != "get_Message"
        || getter.flags & 0x17 != 6
        || !getter.parameters.is_empty()
        || getter.generic_container != -1
        || !string(getter.return_type)
        || m.info(ty)?.definition != Some(getter.declaring_type)
    {
        return None;
    }
    let adrp = op(6)?;
    let load = op(7)?;
    if adrp & 0x9f00001f != 0x90000000 || load & 0xffc003ff != 0xf9400000 {
        return None;
    }
    let slot = page(pc + 24, adrp)?.checked_add(u64::from(load >> 10 & 4095) * 8)?;
    let va = m.native.pointer(slot)?;
    if !m.native.fixed_pointer(slot) || !m.native.writable_slot(va) {
        return None;
    }
    let (5, index) = unpack(m.native.pointer(va)?, m.md.version)? else {
        return None;
    };
    let text = m.md.literal(index)?;
    if text.len() > 256
        || text
            .chars()
            .any(|c| c.is_control() || matches!(c, '\u{2028}' | '\u{2029}'))
    {
        return None;
    }
    w.call(pc + 32, "il2cpp_codegen_initialize_runtime_metadata_inline")?;
    let concat = &m.md.methods[m.unique(destination(pc + 44, op(11)?, true)?)?];
    let owner = m.typedef(concat.declaring_type);
    let image = &m.md.images[*m.image_of_type.get(concat.declaring_type as usize)?];
    if concat.flags & 0x817 != 0x16
        || concat.generic_container != -1
        || concat.name != "Concat"
        || owner.namespace != "System"
        || owner.name != "String"
        || !matches!(
            image.name.as_str(),
            "mscorlib.dll" | "System.Private.CoreLib.dll"
        )
        || !string(concat.return_type)
        || concat.parameters.len() != 2
        || !concat.parameters.iter().all(|p| string(p.type_index))
    {
        return None;
    }
    serde_json::to_string(text).ok()
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn getter_uses_the_same_caught_object_and_method_info() {
        let mut words = [
            0xb40003f3, 0xf9400268, 0xaa1303e0, 0xa9588509, 0xd63f0120, 0xaa0003f3, 0x90000000,
            0xf9400000, 0x94000008, 0xaa1303e1, 0xaa1f03e2, 0x94000010, 0xaa0003f3,
        ];
        let check = |ws: &[u32]| operands(19, |i| ws.get(i as usize).copied());
        assert_eq!(check(&words), Some((124, 392)));
        assert!(check(&words[..12]).is_none());
        assert!(operands(20, |i| words.get(i as usize).copied()).is_none());
        for (i, bit) in [
            (0, 31),
            (0, 1),
            (1, 5),
            (2, 16),
            (3, 10),
            (3, 5),
            (4, 5),
            (5, 1),
            (9, 16),
            (10, 16),
            (12, 2),
        ] {
            words[i] ^= 1 << bit;
            assert_eq!(check(&words), None, "{i} {bit}");
            words[i] ^= 1 << bit;
        }
    }
}
