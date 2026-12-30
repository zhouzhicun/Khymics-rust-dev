//! Only the 64-bit codegen-module profile with pointer-backed RGCTX
//! definitions is supported. Never interpret an encoded method as a type.
use super::Native;

impl Native<'_> {
    /// MethodSpec with class arguments and no separate method instantiation.
    pub(crate) fn owner_arguments(&self, spec: u32, arity: u32) -> Option<Vec<u64>> {
        let row = self.method_spec_row(spec)?;
        if self.word(row + 8)? != u32::MAX || !(1..=32).contains(&arity) {
            return None;
        }
        let insts = self.table(self.metadata.as_ref()?.address.checked_add(16)?, 8)?;
        let inst = self.pointer(insts.slot(self.word(row + 4)?)?)?;
        self.inst_arguments(inst, arity)
    }

    /// The same TypeDef token can denote different classes in different
    /// assemblies. Use the owning image and the module's sorted token ranges.
    pub(crate) fn context_class(&self, image: &str, token: u32, slot: u32) -> Option<u32> {
        if token >> 24 != 2 || token & 0xffffff == 0 {
            return None;
        }
        let module = self.modules.get(image)?.address;
        let ranges = self.table(module.checked_add(64)?, 12)?;
        let values = self.table(module.checked_add(80)?, 16)?;
        let (mut lo, mut hi) = (0, ranges.count);
        while lo < hi {
            let mid = lo + (hi - lo) / 2;
            let addr = ranges.row(mid, 12)?;
            match self.word(addr)?.cmp(&token) {
                std::cmp::Ordering::Less => lo = mid + 1,
                std::cmp::Ordering::Greater => hi = mid,
                std::cmp::Ordering::Equal => {
                    if (mid > 0 && self.word(ranges.row(mid - 1, 12)?)? >= token)
                        || (mid + 1 < ranges.count && self.word(ranges.row(mid + 1, 12)?)? <= token)
                    {
                        return None;
                    }
                    let start = self.word(addr + 4)?;
                    let length = self.word(addr + 8)?;
                    if slot >= length || length > 65536 || start.checked_add(length)? > values.count
                    {
                        return None;
                    }
                    let record = values.row(start + slot, 16)?;
                    // IL2CPP_RGCTX_DATA_CLASS, followed by a pointer to TypeIndex.
                    if self.raw(record)? != 2 {
                        return None;
                    }
                    let data = self.pointer(record + 8)?;
                    if data == 0 || !data.is_multiple_of(4) {
                        return None;
                    }
                    let index = self.word(data)?;
                    return (index < self.type_count()).then_some(index);
                }
            }
        }
        None
    }
}
