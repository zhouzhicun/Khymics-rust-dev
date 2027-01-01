//! Qualified C# expression types. Keep metadata display names and
//! signature keys independent of the names used to disambiguate source.
use super::{Model, ident};
use crate::native::TypeInfo;
use std::fmt::Write;

impl Model<'_> {
    pub(crate) fn source_type(&self, ty: i32) -> String {
        self.qualified_expression(ty).unwrap_or_else(|| self.ty(ty))
    }

    fn qualified_expression(&self, ty: i32) -> Option<String> {
        let info = self.info(u32::try_from(ty).ok()?)?;
        if info.by_ref {
            return None;
        }
        if info.kind == 0x1d {
            let elem = self.native.type_at(info.data)?;
            let id = *self
                .type_ids
                .get_or_init(|| self.native.type_indices())
                .get(&info.data)?;
            if !matches!(elem.kind, 0x11 | 0x12 | 0x15) {
                return None;
            }
            return Some(format!("{}[]", self.qualified_expression(id)?));
        }
        if !matches!(info.kind, 0x11 | 0x12 | 0x15) {
            return None;
        }
        let d = self.md.types.get(info.definition? as usize)?;
        // A top-level type in the global namespace already has its
        // complete name. Avoid turning escaped compiler tokens into names.
        if d.namespace.is_empty() && d.declaring_type < 0 {
            return None;
        }
        self.closed_type(ty)
    }

    pub(crate) fn construction_type(&self, ty: i32) -> String {
        if crate::infer::delegate_declaration(self, ty).is_some()
            && let Some(name) = self.closed_type(ty)
        {
            return name;
        }
        self.source_type(ty)
    }

    // Construct the source name of a closed delegate or framework type. Both
    // generic owners and the enclosing-type chain use runtime indices. Stop
    // before an open parameter, inaccessible owner or unbounded expansion.
    pub(crate) fn closed_type(&self, ty: i32) -> Option<String> {
        self.public_name(self.info(ty.try_into().ok()?)?)
    }

    pub(crate) fn public_name(&self, info: TypeInfo) -> Option<String> {
        fn render(
            m: &Model<'_>,
            info: TypeInfo,
            depth: u8,
            remaining: &mut usize,
        ) -> Option<String> {
            if depth == 0 || *remaining == 0 {
                return None;
            }
            *remaining -= 1;
            if info.by_ref {
                return None;
            }
            match info.kind {
                2..=14 | 0x1c => return Some(m.render_type(info, 0)),
                0x1d => {
                    let element = m.native.type_at(info.data)?;
                    return Some(format!("{}[]", render(m, element, depth - 1, remaining)?));
                }
                0x11 | 0x12 | 0x15 => (),
                _ => return None,
            }
            let d = m.md.types.get(info.definition? as usize)?;
            let args = crate::layout::arguments(m, info, d)?;
            let stem = if args.is_empty() {
                if d.generic_container != -1 {
                    return None;
                }
                d.name.as_str()
            } else {
                let (name, arity) = d.name.rsplit_once('`')?;
                if args.len() > 16 || arity.parse::<usize>().ok()? != args.len() {
                    return None;
                }
                name
            };
            if stem.is_empty() || ident(stem) != stem {
                return None;
            }
            let mut label = if d.declaring_type < 0 {
                if d.flags & 7 != 1 || d.declaring_type != -1 {
                    return None;
                }
                if d.namespace.is_empty() {
                    format!("global::{stem}")
                } else if crate::model::namespace(&d.namespace) == d.namespace {
                    format!("global::{}.{stem}", d.namespace)
                } else {
                    return None;
                }
            } else {
                if d.flags & 7 != 2 || !d.namespace.is_empty() {
                    return None;
                }
                let outer = render(m, m.info(d.declaring_type as u32)?, depth - 1, remaining)?;
                format!("{outer}.{stem}")
            };
            if !args.is_empty() {
                let names = args
                    .into_iter()
                    .map(|arg| render(m, m.info(arg as u32)?, depth - 1, remaining))
                    .collect::<Option<Vec<_>>>()?;
                let _ = write!(label, "<{}>", names.join(", "));
            }
            Some(label)
        }
        render(self, info, 12, &mut 64)
    }
}

// Unity's mscorlib predates UInt128. On such targets the raw memory
// interface carries a Q register as (low, high) unsigned 64-bit words.
// Keep the existing UInt128 ABI for other profiles or missing metadata.
pub(super) fn legacy_vectors(md: &crate::metadata::Metadata<'_>) -> bool {
    md.images.iter().any(|image| {
        if image.name != "mscorlib.dll" {
            return false;
        }
        let start = image.type_start as usize;
        md.types
            .get(start..start + image.type_count as usize)
            .is_some_and(|types| {
                !types.is_empty()
                    && !types
                        .iter()
                        .any(|t| t.namespace == "System" && t.name == "UInt128")
            })
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::input::Inputs;
    #[test]
    fn split_words_require_legacy_core_and_no_unsigned_128() {
        let mut elf = crate::native::tests::example();
        elf[0x480..0x48b].copy_from_slice(b"Example.dll");
        let data = Inputs {
            elf,
            metadata: crate::metadata::tests::fixture(31, 4),
        };
        let mut m = Model::load(&data).unwrap();
        m.md.images[0].name = "System.Private.CoreLib.dll".into();
        assert!(!legacy_vectors(&m.md));
        m.md.images[0].name = "mscorlib.dll".into();
        m.md.images[0].type_start = 0;
        m.md.images[0].type_count = 1;
        assert!(legacy_vectors(&m.md));
        m.md.types[0].namespace = "System".into();
        m.md.types[0].name = "UInt128".into();
        assert!(!legacy_vectors(&m.md));
        m.md.images[0].type_count = u32::MAX;
        assert!(!legacy_vectors(&m.md));
    }
}
