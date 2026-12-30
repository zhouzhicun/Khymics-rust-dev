//! Resolve only a closed MethodSpec whose complete signature, including
//! the trailing MethodInfo*, is supported by the AAPCS64 register model.
use crate::{
    graph::{V0, bit},
    metadata::{GenericContainer, GenericParameter, MethodDef},
    model::Model,
    native::TypeInfo,
};

fn argument(
    t: TypeInfo,
    owner: u32,
    c: &GenericContainer,
    parameters: &[GenericParameter],
    args: &[i32],
) -> Option<i32> {
    if t.kind != 0x1e || t.by_ref || !c.is_method || args.len() != c.parameter_count as usize {
        return None;
    }
    let index = t.data as u32;
    let p = parameters.get(index as usize)?;
    if p.owner != owner || c.parameter_start.checked_add(u32::from(p.number))? != index {
        return None;
    }
    args.get(p.number as usize).copied()
}

fn supported(m: &Model<'_>, index: i32, t: TypeInfo, result: bool) -> bool {
    if t.by_ref {
        return false;
    }
    match t.kind {
        1 => result,
        2..=14 | 0x18 | 0x19 | 0x1c => true,
        0x11 | 0x12 => t
            .definition
            .and_then(|i| m.md.types.get(i as usize))
            .is_some_and(|d| {
                d.generic_container == -1
                    && !matches!(
                        d.name.as_str(),
                        "__Il2CppFullySharedGenericType" | "__Il2CppFullySharedGenericStructType"
                    )
                    && if t.kind == 0x11 {
                        m.hfa(index).is_some()
                    } else {
                        d.bitfield & 1 == 0
                    }
            }),
        // Includes open VAR, nested GENERICINST and arrays of open types.
        _ => false,
    }
}

fn register_only(mask: u128, regs: impl Iterator<Item = u8>) -> bool {
    mask & bit(7) == 0 && regs.into_iter().all(|r| r < 8 || (V0..V0 + 8).contains(&r))
}

pub(crate) fn resolve(m: &Model<'_>, spec: u32) -> Option<(usize, MethodDef, String)> {
    let id = m.native.method_spec(spec)?;
    let original = m.md.methods.get(id as usize)?;
    let owner = u32::try_from(original.generic_container).ok()?;
    let c = m.md.generic_containers.get(owner as usize)?;
    if !c.is_method
        || c.owner != id
        || m.md
            .types
            .get(original.declaring_type as usize)?
            .generic_container
            != -1
    {
        return None;
    }
    let addresses = m.native.method_arguments(spec, c.parameter_count)?;
    let ids = m.type_ids.get_or_init(|| m.native.type_indices());
    let mut args = Vec::with_capacity(addresses.len());
    for address in addresses {
        let index = *ids.get(&address)?;
        if !supported(m, index, m.info(index as u32)?, false) {
            return None;
        }
        args.push(index);
    }
    let replace = |index: i32, result: bool| {
        let t = m.info(u32::try_from(index).ok()?)?;
        if t.kind == 0x1e {
            argument(t, owner, c, &m.md.generic_parameters, &args)
        } else {
            supported(m, index, t, result).then_some(index)
        }
    };
    let mut signature = original.clone();
    for p in &mut signature.parameters {
        p.type_index = replace(p.type_index, false)?;
    }
    signature.return_type = replace(signature.return_type, true)?;
    signature.generic_container = -1;
    // x7 must remain free for a hidden pointer. Exhaustion of SIMD
    // registers also forces stack arguments, even if x7 is still free.
    if !register_only(
        m.param_mask(&signature),
        m.params(&signature).iter().map(|p| p.0),
    ) {
        return None;
    }
    let names = args.into_iter().map(|i| m.ty(i)).collect::<Vec<_>>();
    Some((id as usize, signature, format!("<{}>", names.join(", "))))
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn substitution_is_scoped_to_method_and_parameter_number() {
        let c = GenericContainer {
            owner: 19,
            is_method: true,
            parameter_start: 0,
            parameter_count: 2,
        };
        let p = |number| GenericParameter {
            owner: 5,
            name: String::new(),
            constraint_start: 0,
            constraint_count: 0,
            number,
            flags: 0,
        };
        let params = [p(0), p(1)];
        let t = TypeInfo {
            kind: 0x1e,
            attributes: 0,
            by_ref: false,
            definition: None,
            data: 1,
        };
        let lookup = |ty, owner| argument(ty, owner, &c, &params, &[41, 59]);
        assert_eq!(lookup(t, 5), Some(59));
        assert_eq!(lookup(TypeInfo { data: 0, ..t }, 5), Some(41));
        assert_eq!(lookup(TypeInfo { kind: 0x13, ..t }, 5), None);
        assert_eq!(lookup(TypeInfo { by_ref: true, ..t }, 5), None);
        assert_eq!(lookup(t, 6), None);
        assert_eq!(lookup(TypeInfo { data: 2, ..t }, 5), None);
        assert_eq!(argument(t, 5, &c, &params, &[41]), None);
    }
    #[test]
    fn method_info_and_all_simd_arguments_must_fit() {
        assert!(register_only(0x7f, [0, 1, V0, V0 + 7].into_iter()));
        assert!(!register_only(0xff, [0, 1, V0].into_iter()));
        assert!(!register_only(3, [0, 1, u8::MAX].into_iter()));
    }
}
