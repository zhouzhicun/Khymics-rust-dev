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
    if t.kind != (if c.is_method { 0x1e } else { 0x13 })
        || t.by_ref
        || args.len() != c.parameter_count as usize
    {
        return None;
    }
    let index = u32::try_from(t.data).ok()?;
    let p = parameters.get(index as usize)?;
    if p.owner != owner || c.parameter_start.checked_add(u32::from(p.number))? != index {
        return None;
    }
    args.get(p.number as usize).copied()
}

fn substitute(
    m: &Model<'_>,
    index: i32,
    result: bool,
    owner: u32,
    container: &GenericContainer,
    args: &[i32],
    wrappers: bool,
) -> Option<i32> {
    let t = m.info(u32::try_from(index).ok()?)?;
    // A registered wrapper or SZARRAY can contain a direct variable.
    // Require the exact closed registration, including the element of T[].
    if wrappers
        && matches!(t.kind, 0x15 | 0x1d)
        && !t.by_ref
        && !crate::layout::closed_element(m, t)
    {
        let mut parts = crate::layout::expression(m, t)?;
        if !(1..=32).contains(&parts.len()) {
            return None;
        }
        for part in &mut parts {
            let arg = m.info(*part as u32)?;
            if matches!(arg.kind, 0x13 | 0x1e) {
                *part = argument(arg, owner, container, &m.md.generic_parameters, args)?;
            } else if arg.by_ref || !crate::layout::closed_element(m, arg) {
                return None;
            }
        }
        let closed = crate::layout::constructed_type(m, t.definition, &parts)?;
        let actual = m.info(closed as u32)?;
        return (actual.kind == t.kind && supported(m, closed, actual, result)).then_some(closed);
    }
    if !matches!(t.kind, 0x13 | 0x1e) {
        return ((!result && borrowed(m, t)) || supported(m, index, t, result)).then_some(index);
    }
    if t.by_ref && result {
        return None;
    }
    let inner = argument(
        TypeInfo { by_ref: false, ..t },
        owner,
        container,
        &m.md.generic_parameters,
        args,
    )?;
    // MethodSpec arguments were validated as inputs. A substituted
    // result has stricter requirements for packed aggregate components.
    if result && !supported(m, inner, m.info(inner as u32)?, true) {
        return None;
    }
    // A closed reference and its address both take one X register.
    // Keep the concrete element for formatting. The original VAR or
    // MVAR determines the call site's ref/out modifier.
    if t.by_ref && !crate::infer::reference(m, m.info(inner as u32)?) {
        m.reference_to(inner)
    } else {
        Some(inner)
    }
}

fn supported(m: &Model<'_>, index: i32, t: TypeInfo, result: bool) -> bool {
    // A packed return can be consumed by individual shifts and compares.
    // Until those uses are modelled, accept only single-field wrappers.
    scalar_or_hfa(m, index, t, result)
        || m.pair_size(index).is_some()
        || crate::layout::single_gpr_fields(m, t).is_some_and(|n| !result || n == 1)
}

fn scalar_or_hfa(m: &Model<'_>, index: i32, t: TypeInfo, result: bool) -> bool {
    if t.by_ref {
        return false;
    }
    match t.kind {
        1 => result,
        2..=14 | 0x18 | 0x19 | 0x1c => true,
        // Retain managed identities while proving register placement.
        // An array or a constructed reference takes one X register only
        // after the entire type expression has been resolved.
        0x14 | 0x15 | 0x1d => crate::infer::reference(m, t) && crate::layout::closed_element(m, t),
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
                        m.hfa(index).is_some() || crate::infer::enum_storage(m, index).is_some()
                    } else {
                        d.bitfield & 1 == 0
                    }
            }),
        // Open variables and unsupported ABI forms cannot establish the call.
        _ => false,
    }
}

fn register_only(mask: u128, regs: impl Iterator<Item = u8>) -> bool {
    mask & bit(7) == 0 && regs.into_iter().all(|r| r < 8 || (V0..V0 + 8).contains(&r))
}

/// A managed by-reference argument occupies one integer register. Reject
/// open types and by-reference returns, which need a different result model.
fn borrowed(m: &Model<'_>, t: TypeInfo) -> bool {
    t.by_ref && crate::layout::closed_element(m, t)
}

/// Interface calls may also use reference-type generic instances. Reject
/// signatures requiring unmodelled composite returns, generic parameters,
/// or a stack argument in place of the trailing MethodInfo pointer.
pub(crate) fn register_call(m: &Model<'_>, method: &MethodDef) -> bool {
    // Keep the existing reference-only ABI for open reference types.
    // Extending the signature to a value aggregate requires every type
    // to be closed, including its other arguments and result.
    let accepts = |closed: bool| {
        let known = |index: i32, result| {
            m.info(index as u32).is_some_and(|t| {
                (!result && borrowed(m, t))
                    || if closed {
                        supported(m, index, t, result)
                    } else {
                        crate::infer::reference(m, t) || scalar_or_hfa(m, index, t, result)
                    }
            })
        };
        known(method.return_type, true)
            && method.parameters.iter().all(|p| known(p.type_index, false))
    };
    method.generic_container == -1
        && (accepts(false) || accepts(true))
        && register_only(m.param_mask(method), m.abi_inputs(method).map(|p| p.0))
}

pub(crate) fn interface_signature(m: &Model<'_>, ty: i32, id: usize) -> Option<MethodDef<'static>> {
    let owner = m.md.methods.get(id)?.declaring_type;
    if m.md.types.get(owner as usize)?.flags & 0x20 == 0 {
        return None;
    }
    class_signature(m, ty, id)
}

/// A closed class's VAR belongs to its type container, independently
/// of a method's MVAR. The generic context must describe the exact declaring
/// class. Reuse the registration's address-to-type index for substitutions.
pub(crate) fn class_signature(m: &Model<'_>, ty: i32, id: usize) -> Option<MethodDef<'static>> {
    let t = m.info(ty as u32)?;
    let d = m.md.types.get(t.definition? as usize)?;
    let c = m.md.generic_containers.get(d.generic_container as usize)?;
    if !(1..=32).contains(&c.parameter_count) {
        return None;
    }
    let args = crate::layout::arguments(m, t, d)?;
    class_call(m, ty, id, &args)
}

/// No receiver is available for a static factory or conversion. The
/// MethodSpec must identify a registered closed declaring type, which
/// need not be the type returned by the conversion.
pub(crate) fn static_pair(m: &Model<'_>, spec: u32) -> Option<(MethodDef<'static>, i32)> {
    let id = m.native.method_spec(spec)? as usize;
    let f = m.md.methods.get(id)?;
    if f.flags & 16 == 0 || f.generic_container != -1 {
        return None;
    }
    let d = m.md.types.get(f.declaring_type as usize)?;
    let c = m.md.generic_containers.get(d.generic_container as usize)?;
    let addresses = m.native.owner_arguments(spec, c.parameter_count)?;
    let ids = m.type_ids.get_or_init(|| m.native.type_indices());
    let args = addresses
        .iter()
        .map(|p| ids.get(p).copied())
        .collect::<Option<Vec<_>>>()?;
    let ty = crate::layout::constructed_type(m, Some(f.declaring_type), &args)?;
    if m.native
        .class_arguments(m.info(ty as u32)?, c.parameter_count)?
        != addresses
    {
        return None;
    }
    let closed = class_call_with(m, ty, id, &args, true)?;
    m.pair_size(closed.return_type)?;
    Some((closed, ty))
}

pub(crate) fn class_call(
    m: &Model<'_>,
    ty: i32,
    id: usize,
    args: &[i32],
) -> Option<MethodDef<'static>> {
    class_call_with(m, ty, id, args, false)
}

pub(crate) fn class_call_with(
    m: &Model<'_>,
    ty: i32,
    id: usize,
    args: &[i32],
    wrappers: bool,
) -> Option<MethodDef<'static>> {
    let method = m.md.methods.get(id)?;
    let (owner, c) = class_container(m, ty, method, args)?;
    for &index in args {
        if !supported(m, index, m.info(index as u32)?, false) {
            return None;
        }
    }
    let replace = |index, result| substitute(m, index, result, owner, c, args, wrappers);
    let mut signature = method.owned_signature();
    for p in &mut signature.parameters {
        p.type_index = replace(p.type_index, false)?;
    }
    signature.return_type = replace(signature.return_type, true)?;
    register_call(m, &signature).then_some(signature)
}

fn class_container<'a>(
    m: &'a Model<'_>,
    ty: i32,
    method: &MethodDef,
    args: &[i32],
) -> Option<(u32, &'a GenericContainer)> {
    let t = m.info(ty as u32)?;
    if t.kind != 0x15
        || t.by_ref
        || t.definition != Some(method.declaring_type)
        || method.generic_container != -1
    {
        return None;
    }
    let d = m.md.types.get(method.declaring_type as usize)?;
    let owner = u32::try_from(d.generic_container).ok()?;
    let c = m.md.generic_containers.get(owner as usize)?;
    if c.is_method || c.owner != method.declaring_type || !(1..=32).contains(&c.parameter_count) {
        return None;
    }
    if args.len() != c.parameter_count as usize {
        return None;
    }
    Some((owner, c))
}

/// A delegate constructor only transports an object and method pointer.
/// Check managed type identity without imposing the ABI of a later Invoke.
/// This proof does not give a callable signature to indirect call analysis.
pub(crate) fn callback(
    m: &Model<'_>,
    ty: i32,
    invoke: &MethodDef,
    target: &MethodDef,
) -> Option<()> {
    if invoke.parameters.len() != target.parameters.len()
        || target.generic_container != -1
        || invoke.generic_container != -1
    {
        return None;
    }
    let t = m.info(ty as u32)?;
    let d = m.md.types.get(t.definition? as usize)?;
    if t.by_ref || t.definition != Some(invoke.declaring_type) {
        return None;
    }
    let class = match t.kind {
        0x12 if d.generic_container == -1 => None,
        0x15 => {
            let args = crate::layout::arguments(m, t, d)?;
            let (owner, c) = class_container(m, ty, invoke, &args)?;
            for &index in &args {
                let a = m.info(index as u32)?;
                if a.by_ref || !crate::layout::closed_element(m, a) {
                    return None;
                }
            }
            Some((owner, c, args))
        }
        _ => return None,
    };
    let same = |formal: i32, actual: i32, result| {
        let mut x = m.info(formal as u32)?;
        if x.kind == 0x13 {
            let (owner, c, args) = class.as_ref()?;
            let index = argument(x, *owner, c, &m.md.generic_parameters, args)?;
            x = m.info(index as u32)?;
        }
        let y = m.info(actual as u32)?;
        (!x.by_ref
            && !y.by_ref
            && x.kind == y.kind
            && x.data == y.data
            && ((result && x.kind == 1) || crate::layout::closed_element(m, x)))
        .then_some(())
    };
    same(invoke.return_type, target.return_type, true)?;
    for (x, y) in invoke.parameters.iter().zip(&target.parameters) {
        same(x.type_index, y.type_index, false)?;
    }
    Some(())
}

/// Separate result-only evidence from the argument ABI. Auto-layout
/// constructor stores cannot justify changing unrelated call sites.
pub(crate) fn interface_result(
    m: &Model<'_>,
    ty: i32,
    id: usize,
    args: &[i32],
) -> Option<(MethodDef<'static>, u8)> {
    let method = m.md.methods.get(id)?;
    let (owner, c) = class_container(m, ty, method, args)?;
    if c.parameter_count != 1
        || method.flags & 0x50 != 0x40
        || m.typedef(method.declaring_type).flags & 0x20 == 0
        || method.parameters.len() > 6
    {
        return None;
    }
    let index = argument(
        m.info(method.return_type as u32)?,
        owner,
        c,
        &m.md.generic_parameters,
        args,
    )?;
    let info = m.info(index as u32)?;
    let bytes =
        crate::layout::indirect_size(m, info).or_else(|| crate::layout::auto_return(m, info))?;
    // Neither a second composite nor a borrowed address can alias the
    // destination. Restrict explicit arguments to ordinary integer values.
    for p in &method.parameters {
        let t = m.info(p.type_index as u32)?;
        if t.by_ref || !matches!(t.kind, 2..=11) {
            return None;
        }
    }
    let mut sig = method.owned_signature();
    sig.return_type = index;
    (m.param_mask(&sig) == (1u128 << (sig.parameters.len() + 1)) - 1).then_some((sig, bytes))
}

pub(crate) fn resolve(m: &Model<'_>, spec: u32) -> Option<(usize, MethodDef<'static>, String)> {
    resolve_with(m, spec, false)
}

fn method_arguments(m: &Model<'_>, spec: u32) -> Option<(u32, Vec<i32>)> {
    method_arguments_with_vectors(m, spec, false)
}

fn method_arguments_with_vectors(
    m: &Model<'_>,
    spec: u32,
    vectors: bool,
) -> Option<(u32, Vec<i32>)> {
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
        let t = m.info(index as u32)?;
        if !supported(m, index, t, false) {
            // The ABI passes a vector reference, not its elements. A
            // large struct can be T in T[] without being an ABI-safe T.
            // Only admit a single such variable behind a closed vector
            // result, with no direct or by-ref variable arguments.
            let def = m.md.types.get(t.definition? as usize)?;
            let ret = m.info(original.return_type as u32)?;
            if !vectors
                || t.kind != 0x11
                || t.by_ref
                || def.bitfield & 3 != 1
                || def.generic_container != -1
                || m.closed_type(index).is_none()
                || matches!(
                    def.name.as_str(),
                    "__Il2CppFullySharedGenericType" | "__Il2CppFullySharedGenericStructType"
                )
                || c.parameter_count != 1
                || ret.by_ref
                || ret.kind != 0x1d
                || argument(
                    m.native.type_at(ret.data)?,
                    owner,
                    c,
                    &m.md.generic_parameters,
                    &[index],
                ) != Some(index)
                || original.parameters.iter().any(|p| {
                    m.info(p.type_index as u32)
                        .is_none_or(|x| x.by_ref || matches!(x.kind, 0x13 | 0x1e))
                })
            {
                return None;
            }
        }
        args.push(index);
    }
    Some((id, args))
}

// A fixed MethodInfo can prove a reference element even when the player
// does not register a TypeIndex for T[]. Keep the actual SZARRAY return
// type in the signature for the ABI only. Never substitute the element
// type itself for the return type, or expose this to indirect calls.
pub(crate) fn direct_vector(
    m: &Model<'_>,
    spec: u32,
    receiver: Option<i32>,
) -> Option<(MethodDef<'static>, String, i32)> {
    let id = m.native.method_spec(spec)? as usize;
    let f = m.md.methods.get(id)?;
    let result = m.info(f.return_type as u32)?;
    if result.by_ref || result.kind != 0x1d {
        return None;
    }
    let variable = m.native.type_at(result.data)?;
    let (owner, args) = if f.generic_container >= 0 {
        let (_, args) = method_arguments(m, spec)?;
        (f.generic_container as u32, args)
    } else {
        // The first register belongs to the original closed receiver.
        // A matching class definition alone cannot distinguish G<A> from G<B>.
        let actual = m.info(receiver? as u32)?;
        let d = m.md.types.get(f.declaring_type as usize)?;
        let owner = u32::try_from(d.generic_container).ok()?;
        let c = m.md.generic_containers.get(owner as usize)?;
        if f.flags & 16 != 0
            || !f.parameters.is_empty()
            || f.generic_container != -1
            || actual.kind != 0x15
            || actual.by_ref
            || !crate::infer::reference(m, actual)
            || actual.definition != Some(f.declaring_type)
            || c.is_method
            || c.owner != f.declaring_type
            || !(1..=32).contains(&c.parameter_count)
            || m.native.class_arguments(actual, c.parameter_count)?
                != m.native.owner_arguments(spec, c.parameter_count)?
        {
            return None;
        }
        (owner, crate::layout::arguments(m, actual, d)?)
    };
    let c = m.md.generic_containers.get(owner as usize)?;
    let element = argument(variable, owner, c, &m.md.generic_parameters, &args)?;
    let ty = m.info(element as u32)?;
    if ty.by_ref
        || !crate::infer::reference(m, ty)
        || !crate::layout::closed_element(m, ty)
        || !supported(m, element, ty, false)
    {
        return None;
    }
    let mut signature = f.owned_signature();
    for p in &mut signature.parameters {
        p.type_index = substitute(m, p.type_index, false, owner, c, &args, true)?;
    }
    signature.generic_container = -1;
    if !register_call(m, &signature) {
        return None;
    }
    let suffix = if c.is_method {
        let names = args
            .into_iter()
            .map(|i| m.source_type(i))
            .collect::<Vec<_>>();
        format!("<{}>", names.join(", "))
    } else {
        String::new()
    };
    Some((signature, suffix, element))
}

// A static projection from I<T> to C<T> or T sometimes has no TypeIndex for its
// interface input. A fixed method descriptor proves T for the entire signature.
// Retain the declared input solely for the one-register reference ABI.
// Require an actual closed registration for the result.
pub(crate) fn reference_projection(
    m: &Model<'_>,
    spec: u32,
) -> Option<(usize, MethodDef<'static>, String)> {
    let (id, args) = method_arguments(m, spec)?;
    let [element] = *args.as_slice() else {
        return None;
    };
    let f = m.md.methods.get(id as usize)?;
    let [arg, rest @ ..] = f.parameters.as_slice() else {
        return None;
    };
    let owner = u32::try_from(f.generic_container).ok()?;
    let c = m.md.generic_containers.get(owner as usize)?;
    let wrapper = |index: i32| {
        let ty = m.info(index as u32)?;
        let [part] = *crate::layout::expression(m, ty)?.as_slice() else {
            return None;
        };
        (ty.kind == 0x15
            && crate::infer::reference(m, ty)
            && argument(
                m.info(part as u32)?,
                owner,
                c,
                &m.md.generic_parameters,
                &args,
            )? == element)
            .then_some(ty)
    };
    let source = wrapper(arg.type_index)?;
    let result = m.info(f.return_type as u32)?;
    let expected = if result.kind == 0x1e {
        if argument(result, owner, c, &m.md.generic_parameters, &args)? != element || rest.len() > 1
        {
            return None;
        }
        m.info(element as u32)?
    } else {
        if !rest.is_empty() {
            return None;
        }
        wrapper(f.return_type)?
    };
    if f.flags & 0x50 != 0x10
        || m.md.types.get(source.definition? as usize)?.flags & 0x20 == 0
        || crate::layout::constructed_type(m, source.definition, &args).is_some()
        || !crate::layout::closed_element(m, m.info(element as u32)?)
    {
        return None;
    }
    let mut signature = f.owned_signature();
    // An optional companion (e.g. a predicate) must be a closed,
    // registered generic reference after substituting the same T.
    if let [companion] = rest {
        let ty = m.info(companion.type_index as u32)?;
        if ty.kind != 0x15
            || !crate::infer::reference(m, ty)
            || !crate::layout::expression(m, ty)?.iter().any(|&i| {
                m.info(i as u32).is_some_and(|t| {
                    argument(t, owner, c, &m.md.generic_parameters, &args) == Some(element)
                })
            })
        {
            return None;
        }
        let actual = substitute(m, companion.type_index, false, owner, c, &args, true)?;
        if !crate::infer::reference(m, m.info(actual as u32)?) {
            return None;
        }
        signature.parameters[1].type_index = actual;
    }
    signature.return_type = substitute(m, f.return_type, true, owner, c, &args, true)?;
    signature.generic_container = -1;
    let closed = m.info(signature.return_type as u32)?;
    (closed.definition == expected.definition
        && crate::infer::reference(m, closed)
        && m.param_mask(&signature) == (1u128 << f.parameters.len()) - 1
        && m.result_mask(&signature) == 1)
        .then(|| {
            (
                id as usize,
                signature,
                format!("<{}>", m.source_type(element)),
            )
        })
}

pub(crate) fn resolve_with(
    m: &Model<'_>,
    spec: u32,
    wrappers: bool,
) -> Option<(usize, MethodDef<'static>, String)> {
    let (id, args) = method_arguments_with_vectors(m, spec, wrappers)?;
    let original = m.md.methods.get(id as usize)?;
    let owner = original.generic_container as u32;
    let c = m.md.generic_containers.get(owner as usize)?;
    let replace = |index, result| substitute(m, index, result, owner, c, &args, wrappers);
    let mut signature = original.owned_signature();
    for p in &mut signature.parameters {
        p.type_index = replace(p.type_index, false)?;
    }
    signature.return_type = replace(signature.return_type, true)?;
    signature.generic_container = -1;
    // x7 must remain free for a hidden pointer. Exhaustion of SIMD
    // registers also forces stack arguments, even if x7 is still free.
    if !register_only(
        m.param_mask(&signature),
        m.abi_inputs(&signature).map(|p| p.0),
    ) {
        return None;
    }
    let names = args
        .into_iter()
        .map(|i| m.source_type(i))
        .collect::<Vec<_>>();
    Some((id as usize, signature, format!("<{}>", names.join(", "))))
}

// A single direct method variable may be passed or returned by value
// through an indirect ABI slot. Do not broaden resolve() for any other
// caller. In particular an open nested wrapper or a byref is not T.
pub(crate) fn indirect(
    m: &Model<'_>,
    spec: u32,
) -> Option<(usize, MethodDef<'static>, String, u8, u8)> {
    let mid = m.native.method_spec(spec)?;
    let mut sig = m.md.methods.get(mid as usize)?.owned_signature();
    let owner = u32::try_from(sig.generic_container).ok()?;
    let c = m.md.generic_containers.get(owner as usize)?;
    if !c.is_method
        || c.owner != mid
        || c.parameter_count != 1
        || sig.flags & 0x50 != 0x40
        || m.typedef(sig.declaring_type).generic_container != -1
        || sig.parameters.len() > 6
    {
        return None;
    }
    let [ptr] = m.native.method_arguments(spec, 1)?[..] else {
        return None;
    };
    let ty = *m
        .type_ids
        .get_or_init(|| m.native.type_indices())
        .get(&ptr)?;
    let bytes = crate::layout::indirect_size(m, m.info(ty as u32)?)?;
    let mut slot = None;
    let mut close = |index: &mut i32, reg: u8| -> Option<()> {
        let t = m.info(*index as u32)?;
        if t.kind == 0x1e {
            if slot.replace(reg).is_some() {
                return None;
            }
            *index = argument(t, owner, c, &m.md.generic_parameters, &[ty])?;
        } else if t.by_ref
            || !(if reg == 8 {
                t.kind == 1
            } else {
                matches!(t.kind, 2..=11 | 14 | 0x18 | 0x19 | 0x1c)
            })
        {
            return None;
        }
        Some(())
    };
    close(&mut sig.return_type, 8)?;
    for (n, p) in sig.parameters.iter_mut().enumerate() {
        close(&mut p.type_index, n as u8 + 1)?;
    }
    sig.generic_container = -1;
    (m.param_mask(&sig) == (1u128 << (sig.parameters.len() + 1)) - 1).then_some((
        mid as usize,
        sig,
        format!("<{}>", m.source_type(ty)),
        slot?,
        bytes,
    ))
}

#[cfg(test)]
mod tests {
    use super::*;
    fn method_spec_input(arg: u64, element: u64) -> crate::input::Inputs {
        let mut elf = crate::native::tests::example();
        elf[0x480..0x48b].copy_from_slice(b"Example.dll");
        let mut put =
            |off: usize, value: u64| elf[off..off + 8].copy_from_slice(&value.to_le_bytes());
        put(0x640, 0xffff_ffff_0000_0000); // MethodDef 0, no class arguments
        put(0x670, arg);
        put(0x688, 0x80110000); // 0: value type
        put(0x698, element); // 1: value__ or array element
        put(0x6a0, 0);
        put(0x6a8, 0x1e0000); // 2: method variable 0
        put(0x6b0, 0x690); // 3: SZARRAY of 1
        crate::input::Inputs {
            elf,
            metadata: crate::metadata::tests::fixture(31, 4),
        }
    }

    fn generic_model(input: &crate::input::Inputs) -> Model<'_> {
        let mut m = Model::load(input).unwrap();
        let d = &mut m.md.types[0];
        d.name = "Mode".into();
        d.bitfield = 3;
        d.field_start = 0;
        d.field_count = 1;
        d.generic_container = -1;
        d.byval_type = 0;
        m.md.fields[0].name = "value__".into();
        m.md.fields[0].type_index = 1;
        let method = &mut m.md.methods[0];
        method.name = "Map".into();
        method.return_type = 2;
        method.parameters[0].type_index = 2;
        method.generic_container = 0;
        m.md.generic_containers = vec![GenericContainer {
            owner: 0,
            is_method: true,
            parameter_start: 0,
            parameter_count: 1,
        }];
        m.md.generic_parameters = vec![GenericParameter {
            owner: 0,
            name: "T".into(),
            constraint_start: 0,
            constraint_count: 0,
            number: 0,
            flags: 0,
        }];
        m
    }

    #[test]
    fn method_spec_uses_verified_enum_or_closed_array_without_erasing_identity() {
        for (address, idx, suffix) in [(0x680, 0, "<global::Ns.Mode>"), (0x6b0, 3, "<int[]>")] {
            let input = method_spec_input(address, 0x80000);
            let mut m = generic_model(&input);
            let (mid, f, text) = resolve(&m, 0).unwrap();
            assert_eq!(mid, 0);
            assert_eq!(f.return_type, idx);
            assert_eq!(f.parameters[0].type_index, idx);
            assert_eq!(text, suffix);
            assert_eq!(m.param_mask(&f), bit(0) | bit(1));
            assert_eq!(m.result_mask(&f), bit(0));
            m.md.generic_parameters[0].owner = 1;
            assert!(resolve(&m, 0).is_none());
        }
        for (address, element) in [
            (0x680, 0xc0000),    // enum storage cannot be float
            (0x680, 0x80010),    // static underlying field
            (0x6b0, 0x1e0000),   // array of an open variable
            (0x6b0, 0x20080000), // array of managed references to storage
        ] {
            let input = method_spec_input(address, element);
            assert!(resolve(&generic_model(&input), 0).is_none());
        }
    }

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
        assert_eq!(
            lookup(
                TypeInfo {
                    data: 0x1_0000_0001,
                    ..t
                },
                5
            ),
            None
        );
        let ty = GenericContainer {
            is_method: false,
            ..c.clone()
        };
        let var = TypeInfo { kind: 0x13, ..t };
        assert_eq!(argument(var, 5, &ty, &params, &[41, 59]), Some(59));
        assert_eq!(argument(t, 5, &ty, &params, &[41, 59]), None);
        assert_eq!(argument(var, 4, &ty, &params, &[41, 59]), None);
        assert_eq!(lookup(TypeInfo { data: 2, ..t }, 5), None);
        assert_eq!(argument(t, 5, &c, &params, &[41]), None);
    }
    #[test]
    fn method_info_and_all_simd_arguments_must_fit() {
        assert!(register_only(0x7f, [0, 1, V0, V0 + 7].into_iter()));
        assert!(!register_only(0xff, [0, 1, V0].into_iter()));
        assert!(!register_only(3, [0, 1, u8::MAX].into_iter()));
    }

    #[test]
    fn method_group_can_transport_a_record_without_proving_an_invoke_abi() {
        let mut input = method_spec_input(0x680, 0x000a_0000);
        for (at, v) in [
            (0x550, 2u64),
            (0x560, 2),
            (0x6a8, 0x130000),
            (0x6b0, 0x780),
            (0x6b8, 0x150000),
            (0x780, 0x790),
            (0x788, 0x660),
            (0x790, 1),
            (0x798, 0x120000),
        ] {
            input.elf[at..at + 8].copy_from_slice(&v.to_le_bytes());
        }
        let mut m = generic_model(&input);
        m.md.types[0].bitfield = 1;
        let mut owner = m.md.types[0].clone();
        owner.bitfield = 0;
        owner.generic_container = 0;
        m.md.types.push(owner);
        m.md.generic_containers[0].is_method = false;
        m.md.generic_containers[0].owner = 1;
        let invoke = &mut m.md.methods[0];
        invoke.generic_container = -1;
        invoke.declaring_type = 1;
        invoke.flags = 0x46;
        let mut target = invoke.clone();
        target.declaring_type = 0;
        target.parameters[0].type_index = 0;
        target.return_type = 0;
        let check = |m: &Model<'_>, f: &MethodDef| callback(m, 3, &m.md.methods[0], f);
        assert!(class_signature(&m, 3, 0).is_none());
        assert!(check(&m, &target).is_some());
        target.parameters[0].type_index = 1;
        assert!(check(&m, &target).is_none());
        target.parameters[0].type_index = 0;
        target.return_type = 1;
        assert!(check(&m, &target).is_none());
        target.return_type = 0;
        m.md.generic_parameters[0].owner = 99;
        assert!(check(&m, &target).is_none());
        m.md.generic_parameters[0].owner = 0;
        m.md.generic_parameters[0].number = 1;
        assert!(check(&m, &target).is_none());
    }

    #[test]
    fn class_variable_result_needs_a_closed_interface_and_indirect_layout() {
        for (fields, element, ok) in [
            (4, 0x000a_0000, true),
            (2, 0x000a_0000, false),
            (4, 0x000d_0000, false),
        ] {
            let mut input = method_spec_input(0x680, element);
            let mut put =
                |at: usize, v: u64| input.elf[at..at + 8].copy_from_slice(&v.to_le_bytes());
            put(0x550, 2); // Register both the aggregate and the interface.
            put(0x560, 2);
            put(0x6a8, 0x130000); // Type variable T, owned by the interface.
            put(0x6b0, 0x780); // ISource<T>
            put(0x6b8, 0x150000);
            put(0x780, 0x790);
            put(0x790, 1);
            put(0x798, 0x120000);
            input.elf[0x6e0] = 16 + 8 * fields;
            for n in 0..fields as usize {
                let off = 0x6f0 + 4 * n;
                input.elf[off..off + 4].copy_from_slice(&(16 + 8 * n as u32).to_le_bytes());
            }
            let mut m = generic_model(&input);
            m.md.types[0].bitfield = 1;
            m.md.types[0].field_count = fields.into();
            m.md.fields = vec![m.md.fields[0].clone(); fields as usize];
            let mut interface = m.md.types[0].clone();
            interface.bitfield = 0;
            interface.flags = 0x20;
            interface.generic_container = 0;
            m.md.types.push(interface);
            let c = &mut m.md.generic_containers[0];
            c.is_method = false;
            c.owner = 1;
            let method = &mut m.md.methods[0];
            method.flags = 0x46;
            method.generic_container = -1;
            method.declaring_type = 1;
            method.parameters[0].type_index = 1;
            let check = |m: &Model<'_>| {
                interface_result(m, 3, 0, &[0]).map(|(sig, n)| (sig.return_type, n))
            };
            assert_eq!(check(&m), ok.then_some((0, 32)));
            if ok {
                assert!(class_call(&m, 3, 0, &[0]).is_none());
                assert!(interface_result(&m, 3, 0, &[]).is_none());
                assert!(interface_result(&m, 3, 0, &[2]).is_none());
                m.md.methods[0].parameters[0].type_index = 2;
                assert_eq!(check(&m), None);
                m.md.methods[0].parameters[0].type_index = 1;
                m.md.methods[0].generic_container = 0;
                assert_eq!(check(&m), None);
                m.md.methods[0].generic_container = -1;
                m.md.generic_parameters[0].owner = 2;
                assert_eq!(check(&m), None);
            }
        }
    }

    #[test]
    fn indirect_spec_needs_one_owned_variable_and_a_proven_non_hfa_layout() {
        for (element, ok) in [(0x000a_0000, true), (0x000d_0000, false)] {
            let mut input = method_spec_input(0x680, element);
            input.elf[0x6e0] = 48;
            for n in 0..4 {
                let off = 0x6f0 + 4 * n;
                input.elf[off..off + 4].copy_from_slice(&(16 + 8 * n as u32).to_le_bytes());
            }
            let mut m = generic_model(&input);
            m.md.types[0].bitfield = 1;
            m.md.types[0].field_count = 4;
            m.md.fields = vec![m.md.fields[0].clone(); 4];
            m.md.methods[0].flags = 0x46;
            assert!(indirect(&m, 0).is_none()); // input and output together
            m.md.methods[0].parameters.clear();
            assert_eq!(resolve(&m, 0).is_none(), ok); // Four doubles still use the HFA path.
            assert_eq!(
                indirect(&m, 0).map(|(_, sig, _, r, n)| (sig.return_type, r, n)),
                ok.then_some((0, 8, 32))
            );
            m.md.generic_parameters[0].owner = 2;
            assert!(indirect(&m, 0).is_none());
        }
    }

    #[test]
    fn method_spec_accepts_a_wrapper_but_not_a_packed_result() {
        let mut input = method_spec_input(0x680, 0x0008_0000);
        input.elf[0x6e0] = 20;
        input.elf[0x6f4..0x6f8].copy_from_slice(&20u32.to_le_bytes());
        let mut m = generic_model(&input);
        m.md.types[0].bitfield = 1;
        let (_, method, text) = resolve(&m, 0).unwrap();
        assert_eq!(text, "<global::Ns.Mode>");
        assert_eq!(method.return_type, 0);
        assert_eq!(method.parameters[0].type_index, 0);
        assert_eq!(m.result_mask(&method), bit(0));
        input.elf[0x6e0] = 24;
        let mut m = generic_model(&input);
        m.md.types[0].bitfield = 1;
        m.md.types[0].field_count = 2;
        m.md.fields = vec![m.md.fields[0].clone(); 2];
        assert!(resolve(&m, 0).is_none());
        m.md.methods[0].return_type = 1;
        assert!(resolve(&m, 0).is_some());
    }
    #[test]
    fn vector_of_record_does_not_pass_the_record_by_value() {
        // Closed record, T[], T, and Record[]. There is no direct-call
        // proof for T by value and none is required for an array pointer.
        let mut input = method_spec_input(0x680, 0x1d0000);
        for (at, bits) in [(0x690, 0x6a0u64), (0x6b0, 0x680), (0x6e0, 60)] {
            input.elf[at..at + 8].copy_from_slice(&bits.to_le_bytes());
        }
        let mut m = generic_model(&input);
        m.md.types[0].bitfield = 1;
        m.md.types[0].field_count = 0;
        m.md.types[0].flags = 9;
        m.md.methods[0].parameters[0].type_index = 1;
        m.md.methods[0].return_type = 1;
        assert!(resolve(&m, 0).is_none());
        let (_, sig, _) = resolve_with(&m, 0, true).expect("T[] is a reference at both ends");
        assert_eq!((sig.parameters[0].type_index, sig.return_type), (3, 3));
        m.md.methods[0].parameters[0].type_index = 2;
        assert!(
            resolve_with(&m, 0, true).is_none(),
            "unsafe promotion of a record parameter"
        );
        m.md.methods[0].parameters[0].type_index = 1;
        m.md.methods[0].return_type = 2;
        assert!(
            resolve_with(&m, 0, true).is_none(),
            "unsafe promotion of a record result"
        );
        m.md.methods[0].return_type = 1;
        m.md.generic_parameters[0].owner = 1;
        assert!(resolve_with(&m, 0, true).is_none());
    }
}
