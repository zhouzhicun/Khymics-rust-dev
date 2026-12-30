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
                    if let Some(&closed) = m
                        .constructed_types
                        .get_or_init(|| constructed(m))
                        .get(&(t.definition, parts.clone()))
                    {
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
pub(super) fn class_fields(
    m: &Model<'_>,
    t: TypeInfo,
    registered: &[Field],
) -> Option<Box<[Field]>> {
    let d = m.md.types.get(t.definition? as usize)?;
    let parent = m.info(d.parent_type as u32)?;
    if parent.kind != 0x1c || parent.by_ref || d.flags & 0x30 != 0 || !closed_element(m, t) {
        return None;
    }
    let mut result = Vec::new();
    let measured = Walker::new(m).measure(t, Some(&mut result))?;
    if registered_size(m, t.definition?).is_some_and(|size| size != measured.bytes) {
        return None;
    }
    result.extend(registered.iter().filter(|f| f.is_static).copied());
    Some(result.into_boxed_slice())
}
