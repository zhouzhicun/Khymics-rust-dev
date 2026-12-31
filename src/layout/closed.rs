//! Partial type availability is different from partial layout information.
//! A stripped type can occupy a proven range but cannot name a managed field.
use super::*;

pub(super) enum Resolved {
    Type(i32),
    Anonymous(Storage),
}

impl Walker<'_, '_> {
    pub(super) fn substitute(
        &mut self,
        d: &TypeDef,
        args: &[i32],
        ty: i32,
        depth: u8,
    ) -> Option<Resolved> {
        let m = self.m;
        let t = m.info(ty as u32)?;
        match t.kind {
            0x13 if !t.by_ref => {
                let owner = u32::try_from(d.generic_container).ok()?;
                let c = m.md.generic_containers.get(owner as usize)?;
                let index = u32::try_from(t.data).ok()?;
                let p = m.md.generic_parameters.get(index as usize)?;
                if p.owner != owner || c.parameter_start.checked_add(p.number.into())? != index {
                    return None;
                }
                let actual = *args.get(p.number as usize)?;
                let info = m.info(actual as u32)?;
                (!info.by_ref && !matches!(info.kind, 0x13 | 0x1e))
                    .then_some(Resolved::Type(actual))
            }
            0x13 | 0x1e => None,
            0x15 | 0x1d if !args.is_empty() => {
                if depth >= 16 || t.by_ref {
                    return None;
                }
                let mut parts = expression(m, t)?;
                self.remaining = self.remaining.checked_sub(parts.len() as u32)?;
                let mut changed = false;
                let mut missing = false;
                let mut measurable = true;
                for p in &mut parts {
                    match self.substitute(d, args, *p, depth + 1)? {
                        Resolved::Type(closed) => {
                            changed |= *p != closed;
                            *p = closed;
                        }
                        Resolved::Anonymous(_) => {
                            // An unavailable reference argument can keep its
                            // original identity solely for measuring a nested
                            // struct. Do not reinterpret a value as a pointer.
                            missing = true;
                            measurable &= reference(m, m.info(*p as u32)?);
                        }
                    }
                }
                if !missing {
                    if !changed {
                        return Some(Resolved::Type(ty));
                    }
                    if let Some(closed) = constructed_type(m, t.definition, &parts) {
                        return Some(Resolved::Type(closed));
                    }
                }
                // Neither a pointer-sized reference nor an unboxed struct
                // needs a printed name to constrain its following siblings.
                // Only measure a wrapper with known argument storage.
                let storage = if reference(m, t) {
                    scalar(m, t)?
                } else if measurable {
                    self.measure_with(t, Some(&parts), None)?
                } else {
                    return None;
                };
                Some(Resolved::Anonymous(storage))
            }
            _ => Some(Resolved::Type(ty)),
        }
    }
}

/// Derive instance offsets only for a class with a known object-header base.
/// Other parents can carry state or reuse tail padding. Keep their original
/// registered fields until a complete base layout has been established.
pub(super) fn class_fields(m: &Model<'_>, t: TypeInfo, registered: &[Field]) -> Option<Instance> {
    let d = m.md.types.get(t.definition? as usize)?;
    let parent = m.info(d.parent_type as u32)?;
    if parent.kind != 0x1c || parent.by_ref || d.flags & 0x30 != 0 || !closed_element(m, t) {
        return None;
    }
    let mut result = Vec::new();
    let mut walker = Walker::new(m);
    let measured = walker.measure(t, Some(&mut result))?;
    if registered_size(m, t.definition?).is_some_and(|size| size != measured.bytes) {
        return None;
    }
    result.extend(registered.iter().filter(|f| f.is_static).copied());
    Some(Instance {
        fields: result.into_boxed_slice(),
        arrays: walker.arrays.into_boxed_slice(),
    })
}

/// Identity of the declaring interface and its independently resolved
/// parameters. The registration need not contain a closed wrapper TypeIndex.
/// Never propagate the open declaration as a concrete managed type.
pub(crate) struct ContextClass {
    pub declaration: i32,
    pub arguments: Vec<i32>,
}

pub(crate) fn context_type(m: &Model<'_>, spec: u32, slot: u32) -> Option<ContextClass> {
    if !matches!(m.md.version, 29 | 31 | 39) {
        return None;
    }
    let mid = m.native.method_spec(spec)? as usize;
    let method = m.md.methods.get(mid)?;
    let d = m.md.types.get(method.declaring_type as usize)?;
    let c = m.md.generic_containers.get(d.generic_container as usize)?;
    if c.is_method || c.owner != method.declaring_type || method.generic_container != -1 {
        return None;
    }
    let index = i32::try_from(m.native.context_class(m.image(mid), d.token, slot)?).ok()?;
    let args = m.native.owner_arguments(spec, c.parameter_count)?;
    let ids = m.type_ids.get_or_init(|| m.native.type_indices());
    let args = args
        .iter()
        .map(|addr| {
            let ty = *ids.get(addr)?;
            let arg = m.info(ty as u32)?;
            (!arg.by_ref && closed_element(m, arg)).then_some(ty)
        })
        .collect::<Option<Vec<_>>>()?;
    let t = m.info(index as u32)?;
    let def = m.md.types.get(t.definition? as usize)?;
    if t.by_ref || t.kind != 0x15 || def.flags & 0x20 == 0 || def.bitfield & 1 != 0 {
        return None;
    }
    let parts = expression(m, t)?;
    if !(1..=32).contains(&parts.len()) {
        return None;
    }
    let mut walker = Walker::new(m);
    let arguments = parts
        .into_iter()
        .map(|part| match walker.substitute(d, &args, part, 0)? {
            Resolved::Type(t)
                if m.info(t as u32)
                    .is_some_and(|i| !i.by_ref && closed_element(m, i)) =>
            {
                Some(t)
            }
            _ => None,
        })
        .collect::<Option<Vec<_>>>()?;
    Some(ContextClass {
        declaration: index,
        arguments,
    })
}

/// Concrete values only. Keep the storage footprint independent of the
/// register ABI for an ordinary (non-shared) method returning the same type.
pub(crate) struct Buffer {
    pub ty: String,
    pub size: i64,
    pub align: i64,
}

pub(crate) fn shared_buffers(m: &Model<'_>, mid: usize, spec: u32) -> Option<[Buffer; 2]> {
    let f = m.md.methods.get(mid)?;
    let d = m.md.types.get(f.declaring_type as usize)?;
    let c = m.md.generic_containers.get(d.generic_container as usize)?;
    let &(arity, 0) = m.fully_shared_methods.get(mid)? else {
        return None;
    };
    let raw = m.info(f.return_type as u32)?;
    if arity == 0
        || u32::from(arity) != c.parameter_count
        || c.owner != f.declaring_type
        || c.is_method
        || d.bitfield & 3 != 1
        || d.flags & 0x30 != 0
        || f.generic_container != -1
        || f.flags & 0xc57 != 6
        || f.impl_flags & 0x20 != 0
        || !f.parameters.is_empty()
        || m.native.method_spec(spec)? as usize != mid
        || raw.by_ref
        || !matches!(raw.kind, 0x13 | 0x15)
        || closed_element(m, raw)
        || raw.kind == 0x15 && m.md.types.get(raw.definition? as usize)?.bitfield & 3 != 1
    {
        return None;
    }
    let (owner, args) = receiver_storage(m, mid, spec)?;
    let mut walker = Walker::new(m);
    walker.bound_auto_size = true;
    let Resolved::Type(result) = walker.substitute(d, &args, f.return_type, 0)? else {
        return None;
    };
    let t = m.info(result as u32)?;
    if t.by_ref || !closed_element(m, t) {
        return None;
    }
    let out = scalar(m, t).or_else(|| walker.measure(t, None))?;
    Some([
        owner,
        Buffer {
            ty: m.ty(result),
            size: out.bytes,
            align: out.align,
        },
    ])
}

/// Resolve the exact class-only context even when the selected method
/// does not itself use a shared return buffer.
pub(crate) fn receiver_storage(m: &Model<'_>, mid: usize, spec: u32) -> Option<(Buffer, Vec<i32>)> {
    let f = m.md.methods.get(mid)?;
    let d = m.md.types.get(f.declaring_type as usize)?;
    let c = m.md.generic_containers.get(d.generic_container as usize)?;
    if c.owner != f.declaring_type
        || c.is_method
        || d.bitfield & 3 != 1
        || d.flags & 0x30 != 0
        || f.generic_container != -1
        || m.native.method_spec(spec)? as usize != mid
    {
        return None;
    }
    let ptrs = m.native.owner_arguments(spec, c.parameter_count)?;
    let ids = m.type_ids.get_or_init(|| m.native.type_indices());
    let args = ptrs
        .iter()
        .map(|addr| {
            let ty = *ids.get(addr)?;
            let arg = m.info(ty as u32)?;
            (!arg.by_ref && closed_element(m, arg)).then_some(ty)
        })
        .collect::<Option<Vec<_>>>()?;
    let mut walker = Walker::new(m);
    walker.bound_auto_size = true;
    // Stripping can remove the constructed type index while retaining
    // the concrete MethodSpec. Measure the definition with these exact
    // arguments. Never reuse open offsets or invent a type index.
    let (owner, area) = if let Some(index) = constructed_type(m, Some(f.declaring_type), &args) {
        let t = m.info(index as u32)?;
        if t.kind != 0x15
            || t.by_ref
            || t.definition != Some(f.declaring_type)
            || m.native.class_arguments(t, c.parameter_count)? != ptrs
        {
            return None;
        }
        (m.ty(index), walker.measure(t, None)?)
    } else {
        let t = m.info(d.byval_type as u32)?;
        if t.kind != 0x11 || t.by_ref || t.definition != Some(f.declaring_type) {
            return None;
        }
        for n in 0..c.parameter_count {
            let p =
                m.md.generic_parameters
                    .get(c.parameter_start.checked_add(n)? as usize)?;
            if p.owner != d.generic_container as u32 || u32::from(p.number) != n {
                return None;
            }
        }
        let names = args
            .iter()
            .map(|&ty| m.ty(ty))
            .collect::<Vec<_>>()
            .join(", ");
        let name = format!("{}<{names}>", crate::model::bare(&d.name));
        (name, walker.measure_with(t, Some(&args), None)?)
    };
    Some((
        Buffer {
            ty: owner,
            size: area.bytes,
            align: area.align,
        },
        args,
    ))
}
