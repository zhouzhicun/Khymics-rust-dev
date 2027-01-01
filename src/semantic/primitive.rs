//! A primitive class may originate in the runtime defaults table or
//! an encoded metadata slot. Both supply the same nominal type. Keep
//! the extra address use only for real two-level defaults-table reads.
use crate::{graph::Id, model::Model, usage::Facts};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct Primitive {
    pub(crate) kind: u8,
    pub(crate) width: i64,
    pub(crate) bank: u8,
}

const NAMES: [&str; 12] = [
    "Boolean", "Char", "SByte", "Byte", "Int16", "UInt16", "Int32", "UInt32", "Int64", "UInt64",
    "Single", "Double",
];

impl Primitive {
    pub(crate) fn runtime(name: &str) -> Option<Self> {
        Self::kind(2 + NAMES.iter().position(|&x| x == name)? as u8)
    }
    fn kind(kind: u8) -> Option<Self> {
        let (width, bank) = match kind {
            2 | 4 | 5 => (1, b'w'),
            3 | 6 | 7 => (2, b'w'),
            8 | 9 => (4, b'w'),
            10 | 11 => (8, b'x'),
            12 => (4, b's'),
            13 => (8, b'd'),
            _ => return None,
        };
        Some(Self { kind, width, bank })
    }
    pub(crate) fn descriptor(m: &Model<'_>, facts: &Facts, id: Id) -> Option<(Option<Id>, Self)> {
        if let Some(&(_, base, name)) = facts.default_classes.iter().find(|&&(v, ..)| v == id) {
            // A conflicting origin must not be silently resolved by priority.
            if facts.classes.contains_key(&id) {
                return None;
            }
            return Some((base, Self::runtime(name)?));
        }
        facts.class_slots.get(&id)?;
        let t = m.info(u32::try_from(*facts.classes.get(&id)?).ok()?)?;
        if t.by_ref {
            return None;
        }
        let primitive = Self::kind(t.kind)?;
        (crate::layout::width(m, t) == Some(primitive.width)).then_some((None, primitive))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn width_is_not_nominal_type() {
        for (n, name) in NAMES.iter().enumerate() {
            let p = Primitive::runtime(name).unwrap();
            assert_eq!(p.kind, n as u8 + 2);
            assert_eq!(p, Primitive::kind(p.kind).unwrap());
        }
        for other in ["UInt32", "Single"] {
            let (a, b) = (
                Primitive::runtime("Int32").unwrap(),
                Primitive::runtime(other).unwrap(),
            );
            assert_eq!(a.width, b.width);
            assert_ne!(a, b);
        }
        assert_eq!(Primitive::runtime("System.Int32"), None);
        for kind in [0, 1, 14, 0x11, 0x12, 0x15] {
            assert_eq!(Primitive::kind(kind), None);
        }
    }
}
