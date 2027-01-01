//! The declaration of a recovered result follows the bound signature,
//! not a guess from its register number or its textual expression.
use super::*;
use crate::native::TypeInfo;

// HFA components are projections from a single value. Preserve the call
// at its original site and require an exact public, flat field layout.
pub(super) fn hfa_name(
    model: &Model<'_>,
    ty: i32,
    mask: u128,
    members: Option<&[String]>,
) -> Option<String> {
    let t = model.info(ty as u32)?;
    let n = u8::try_from(members?.len()).ok()?;
    if t.by_ref || t.kind != 0x11 || !(1..=4).contains(&n) || mask != (bit(n) - 1) << V0 {
        return None;
    }
    exact::public_type(model.md.types.get(t.definition? as usize)?)
}

impl Writer<'_> {
    pub(super) fn result_name(&self, t: TypeInfo) -> Option<String> {
        self.model.public_name(t).or_else(|| self.local_name(t))
    }

    // A constructed value may later become a field initializer. Use the
    // same visibility and qualification at both stages of that decision.
    pub(super) fn construction_name(&self, ty: i32) -> String {
        self.model
            .info(ty as u32)
            .and_then(|info| self.local_name(info))
            .unwrap_or_else(|| self.model.construction_type(ty))
    }

    // A directly nested type is visible inside its declaring class, even
    // when private. Do not leak that name into a caller in another class.
    fn local_name(&self, t: TypeInfo) -> Option<String> {
        if t.kind != 0x12 || t.by_ref {
            return None;
        }
        let m = self.model;
        let d = m.md.types.get(t.definition? as usize)?;
        if d.generic_container != -1 || ident(&d.name) != d.name || d.name.is_empty() {
            return None;
        }
        let index = m.md.methods[self.id].declaring_type;
        if d.declaring_type == -1 && d.flags & 7 == 0 {
            // Internal top-level references can be named only from this image.
            // Unmapped type definitions share a sentinel, never a visibility scope.
            let image = *m.image_of_type.get(index as usize)?;
            m.md.images.get(image)?;
            if *m.image_of_type.get(t.definition? as usize)? != image {
                return None;
            }
            return exact::top_level_name(d);
        }
        if d.declaring_type < 0 || m.info(d.declaring_type as u32)?.definition != Some(index) {
            return None;
        }
        let parent = exact::public_type(m.md.types.get(index as usize)?)?;
        Some(format!("{parent}.{}", d.name))
    }
}

pub(super) fn enum_word(storage: u8, formal: u8, value: &str) -> Option<String> {
    match (storage, formal) {
        (8 | 9, 8) => Some(format!("unchecked((int)({value}))")),
        (8 | 9, 9) => Some(format!("unchecked((uint)({value}))")),
        _ => None,
    }
}

pub(super) fn word_enum(kind: u8, name: &str, value: &str) -> Option<String> {
    let word = match kind {
        8 => "int",
        9 => "uint",
        _ => return None,
    };
    Some(format!("unchecked(({name})({word})({value}))"))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn enum_reinterpretation_requires_the_same_word_width() {
        assert_eq!(
            enum_word(8, 9, "state").as_deref(),
            Some("unchecked((uint)(state))")
        );
        assert_eq!(
            enum_word(9, 8, "flags").as_deref(),
            Some("unchecked((int)(flags))")
        );
        for pair in [(4, 8), (10, 9), (9, 0x11), (8, 2), (8, 10)] {
            assert!(enum_word(pair.0, pair.1, "bits").is_none());
        }
    }
}

#[cfg(test)]
mod propagation_tests;

#[test]
fn raw_register_word_needs_the_declared_enum_signedness() {
    assert_eq!(
        word_enum(8, "State", "v").as_deref(),
        Some("unchecked((State)(int)(v))")
    );
    assert_eq!(
        word_enum(9, "Options", "bits").as_deref(),
        Some("unchecked((Options)(uint)(bits))")
    );
    for k in [2, 3, 4, 5, 6, 7, 10, 11, 12, 13] {
        assert!(word_enum(k, "E", "v").is_none());
    }
}
