//! Byte locations shared by address inference, frame analysis and typed
//! consumers. Equality requires the exact SSA base and index expression.
//! Different SSA pointers alone never prove disjointness.
mod versions;
use crate::arm64::{Flow, Op};
use crate::graph::{Graph, Id, MEM, SP, Step};
pub(crate) use versions::{CallMemory, Versions};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct Address {
    pub(crate) root: Id,
    pub(crate) offset: i64,
    pub(crate) index: Option<(Id, u8, Option<bool>)>,
}
impl Address {
    pub(crate) fn plain(root: Id) -> Self {
        Self {
            root,
            offset: 0,
            index: None,
        }
    }
    pub(crate) fn plus(mut self, off: i64) -> Option<Self> {
        self.offset = self.offset.checked_add(off)?;
        Some(self)
    }
    pub(crate) fn indexed(mut self, id: Id, shift: u8, extend: Option<&str>) -> Option<Self> {
        if self.index.is_some() {
            return None;
        }
        let ext = match extend {
            Some("sxtw") => Some(true),
            Some("uxtw") => Some(false),
            None | Some("lsl") | Some("sxtx") | Some("uxtx") => None,
            _ => return None,
        };
        self.index = Some((id, shift, ext));
        Some(self)
    }
}

/// Half-open byte interval in one address space. Entry SP is the
/// canonical origin for the fixed frame. Offsets can be negative.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct Place {
    pub(crate) address: Address,
    pub(crate) end: i64,
}
impl Address {
    /// The writeback output is an address, distinct from the value
    /// loaded by this instruction. Never consume or reorder the load.
    pub(crate) fn derived(step: &Step, output: crate::graph::Reg) -> Option<Self> {
        let w = step.ins.word;
        let base = ((w >> 5) & 31) as u8;
        if base == SP {
            return None;
        }
        let source = Self::plain(step.read(base)?);
        let delta = if w & 0xffc0_0000 == 0x9100_0000 && w & 31 == u32::from(output) {
            i64::from((w >> 10) & 4095)
        } else if matches!(w & 0xffe0_0c00, 0xf840_0c00 | 0xb840_0c00)
            && base == output
            && w & 31 != u32::from(base)
        {
            let mem = step.ins.memory.as_ref()?;
            if !mem.writeback || mem.post_index || mem.index.is_some() {
                return None;
            }
            mem.offset
        } else {
            return None;
        };
        source.plus(delta)
    }
    pub(crate) fn frame(offset: i64) -> Self {
        Self {
            offset,
            ..Self::plain(Id::from(SP))
        }
    }
    pub(crate) fn lane(self, width: i64, n: usize) -> Option<Place> {
        if width <= 0 {
            return None;
        }
        let address = self.plus(width.checked_mul(i64::try_from(n).ok()?)?)?;
        let end = address.offset.checked_add(width)?;
        Some(Place { address, end })
    }
}
impl Place {
    fn disjoint(self, other: Self) -> bool {
        self.address.root == other.address.root
            && self.address.index == other.address.index
            && (self.end <= other.address.offset || other.end <= self.address.offset)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn ranges_require_matching_bases_and_index_extension() {
        let a = Address::plain(5);
        let p = a.lane(4, 1).unwrap();
        assert_eq!(p.address.offset, 4);
        assert!(a.lane(4, 0).unwrap().disjoint(p));
        assert!(!a.lane(8, 0).unwrap().disjoint(p));
        assert!(!Address::plain(6).lane(4, 0).unwrap().disjoint(p));
        let x = a.indexed(7, 2, Some("sxtw")).unwrap();
        let y = a.indexed(7, 2, Some("uxtw")).unwrap();
        assert!(!x.lane(4, 1).unwrap().disjoint(y.lane(4, 0).unwrap()));
        assert!(a.plus(i64::MAX).unwrap().lane(8, 0).is_none());
        assert!(a.lane(8, usize::MAX).is_none());
        assert!(a.lane(0, 0).is_none());
    }

    #[test]
    fn projection_requires_an_unbroken_version_chain() {
        let run = |extra: u32, version: Option<Id>| {
            let words = [0xb9000be0, extra, 0xb9400be1, 0xd65f03c0];
            let bytes: Vec<_> = words.into_iter().flat_map(u32::to_le_bytes).collect();
            let g = Graph::build(0, &bytes, |_| 0, 1).unwrap();
            let end = version.unwrap_or_else(|| g.steps[2].read(MEM).unwrap());
            let vs = Versions::build(
                &g,
                |s| {
                    let mem = s.ins.memory.as_ref()?;
                    (mem.base == "sp").then(|| Address::frame(mem.offset))
                },
                |_, _| None,
            );
            let ids = vs.definitions(Address::frame(8).lane(4, 0)?, end)?;
            match ids.as_slice() {
                [only] => Some(*only),
                _ => None,
            }
        };
        assert_eq!(run(0xb9000fe0, None), Some(0));
        assert_eq!(run(0xb9000be0, None), Some(1));
        assert_eq!(run(0xb9000fe0, Some(65)), None);
        assert_eq!(run(0x390023e0, None), None);
        assert_eq!(run(0xb9000c40, None), None);
        assert_eq!(run(0x94000020, None), None);
    }
}
