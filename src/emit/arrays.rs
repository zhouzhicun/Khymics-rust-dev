//! Reconstruct a primitive array from the exact RVA span consumed by
//! RuntimeHelpers.InitializeArray. Never substitute data into a shared
//! array or move initialization across observable code.
use super::*;

// In an array creation expression the sized dimension comes before
// all trailing array ranks. Brackets inside a generic argument stay put.
pub(super) fn allocation_parts(element: &str) -> (&str, &str) {
    let mut n = element.len();
    while let Some(prefix) = element[..n].strip_suffix(']') {
        let Some((base, commas)) = prefix.rsplit_once('[') else {
            break;
        };
        if !commas.bytes().all(|c| c == b',') {
            break;
        }
        n = base.len();
    }
    element.split_at(n)
}

#[test]
fn array_rank_follows_sized_dimension() {
    assert_eq!(allocation_parts("float[]"), ("float", "[]"));
    assert_eq!(allocation_parts("T<int[]>[,][]"), ("T<int[]>", "[,][]"));
    assert_eq!(allocation_parts("T<int[]>"), ("T<int[]>", ""));
}

pub(super) fn runtime(m: &Model<'_>, id: usize) -> Option<()> {
    let f = m.md.methods.get(id)?;
    let owner = m.md.types.get(f.declaring_type as usize)?;
    let [array, field] = f.parameters.as_slice() else {
        return None;
    };
    let parameter = |ty: i32, kind, name: &str| {
        let t = m.info(ty as u32)?;
        let i = t.definition? as usize;
        let d = m.md.types.get(i)?;
        (t.kind == kind
            && !t.by_ref
            && d.name == name
            && d.namespace == "System"
            && m.image_of_type.get(i)? == m.image_of_type.get(f.declaring_type as usize)?)
        .then_some(())
    };
    if !matches!(m.image(id), "mscorlib.dll" | "System.Private.CoreLib.dll")
        || owner.namespace != "System.Runtime.CompilerServices"
        || owner.name != "RuntimeHelpers"
        || f.name != "InitializeArray"
        || f.flags & 16 == 0
        || f.generic_container != -1
        || m.info(f.return_type as u32)?.kind != 1
    {
        return None;
    }
    parameter(array.type_index, 0x12, "Array")?;
    parameter(field.type_index, 0x11, "RuntimeFieldHandle")
}

fn data<'a>(m: &'a Model<'_>, index: u32, bytes: usize) -> Option<&'a [u8]> {
    let &(ty, ordinal) = m.md.field_refs.get(index as usize)?;
    let owner = m.info(ty as u32)?;
    let d = m.md.types.get(owner.definition? as usize)?;
    if owner.kind != 0x12
        || owner.by_ref
        || d.generic_container != -1
        || ordinal as u32 >= d.field_count
    {
        return None;
    }
    let field = d.field_start.checked_add(ordinal as u32)?;
    let t = m.info(m.md.fields.get(field as usize)?.type_index as u32)?;
    // Static, initonly, HasFieldRVA. Exclude literals and mutable fields.
    if t.attributes & 0x170 != 0x130 || t.by_ref || t.kind != 0x11 {
        return None;
    }
    let def = t.definition?;
    let blob = m.md.types.get(def as usize)?;
    if blob.bitfield & 3 != 1
        || blob.generic_container != -1
        || blob.field_count != 0
        || blob.flags & 0x18 != 0x10
        || m.native.rva_size(def)? as usize != bytes
    {
        return None;
    }
    m.md.field_data(field, blob.byval_type as u32, bytes)
}

fn values(bytes: &[u8], width: usize, kind: u8) -> Option<String> {
    if !matches!(width, 1 | 2 | 4 | 8) || bytes.is_empty() || !bytes.len().is_multiple_of(width) {
        return None;
    }
    let mut s = String::new();
    for chunk in bytes.chunks_exact(width) {
        let mut buf = [0; 8];
        buf[..width].copy_from_slice(chunk);
        let value = packed::literal(kind, u64::from_le_bytes(buf).into())?;
        if !s.is_empty() {
            s.push_str(", ");
        }
        s.push_str(&value);
    }
    Some(s)
}

// Stay in the current block and allow register preparation plus the
// single proven x1 field load. Any other read, call or store may expose
// the array or throw before the initialization would have run.
fn allocation(steps: &[Step], dest: Id, src: Id) -> Option<(&Step, u64)> {
    for step in steps.iter().rev().take(10) {
        if step.written(0) == Some(dest) {
            let Flow::Call(addr) = step.ins.flow else {
                return None;
            };
            return Some((step, addr));
        }
        let w = step.ins.word;
        if (w & 0xffc0_001f == 0xf940_0001 && step.written(1) == Some(src))
            || w & 0xffe0_ffe0 == 0xaa00_03e0
            || w & 0x9f00_0000 == 0x9000_0000
        {
            continue;
        }
        return None;
    }
    None
}

impl Writer<'_> {
    pub(super) fn array_initializer(&mut self, call: &Step, id: usize, c: &Code) -> Option<String> {
        let m = self.model;
        runtime(m, id)?;
        let dest = call.read(0)?;
        let src = call.read(1)?;
        let &index = self.facts.fixed_fields.get(&src)?;
        let block = self
            .g
            .blocks
            .get(self.g.blocks.partition_point(|b| b.ops.end <= self.at))?;
        let (alloc, addr) = allocation(self.g.steps.get(block.ops.start..self.at)?, dest, src)?;
        let h = m.helpers.get(&addr)?;
        if !matches!(
            h.name,
            "il2cpp_array_new_specific" | "il2cpp_codegen_array_new_specific_u32"
        ) || !h.returns
            || h.args != 2
        {
            return None;
        }
        let klass = alloc.read(0)?;
        if !self.facts.class_slots.contains_key(&klass) {
            return None;
        }
        let ty = self.analysis.class(klass)?;
        let array = m.info(ty as u32)?;
        if array.kind != 0x1d || array.by_ref {
            return None;
        }
        let elem = m.native.type_at(array.data)?;
        if !matches!(elem.kind, 2..=13) || elem.by_ref {
            return None;
        }
        let width = usize::try_from(crate::layout::width(m, elem)?).ok()?;
        let count = usize::try_from(self.constants.bits(alloc.read(1)?)?).ok()?;
        if !(1..=256).contains(&count) {
            return None;
        }
        let bytes = data(m, index, count.checked_mul(width)?)?;
        let result = self.get(call, 0);
        let (old, _, _) = self.helper(alloc, addr)?;
        if c.body.last()? != &format!("{result} = {old};") {
            return None;
        }
        let text = values(bytes, width, elem.kind)?;
        let ty = m.ty(ty);
        let line = format!("{result} = new {ty} {{ {text} }};");
        // Keep table-heavy methods bounded. Charge only positive growth
        // relative to the allocation and the helper it replaces.
        let invoke = format!("RuntimeHelpers.InitializeArray({result}, Native.FieldRef({index}));");
        let growth = line
            .len()
            .saturating_sub(c.body.last()?.len() + invoke.len());
        self.array_expansion = self.array_expansion.checked_sub(growth)?;
        Some(line)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn allocation_must_reach_the_helper_without_an_observable_access() {
        for (w, expected) in [
            (0xaa0003f3u32, true),
            (0x90000008, true),
            (0xf9000280, false),
            (0xf9400282, false),
            (0x94000020, false),
            (0xaa1403e0, false),
        ] {
            let code: Vec<_> = [
                0x94000010, 0xf9400261, w, 0x94000040, 0xaa1503fe, 0xd65f03c0,
            ]
            .into_iter()
            .flat_map(u32::to_le_bytes)
            .collect();
            let g = Graph::build(0, &code, |_| 3, 0).unwrap();
            let first = g.steps[0].written(0).unwrap();
            let field = g.steps[1].written(1).unwrap();
            let call = &g.steps[3];
            let found =
                allocation(&g.steps[..3], call.read(0).unwrap(), field).map(|(s, _)| s.written(0));
            assert_eq!(found == Some(Some(first)), expected);
        }
    }

    #[test]
    fn exact_little_endian_primitive_data() {
        assert_eq!(
            values(&[0x11, 0x01, 0xff, 0xff], 2, 6).as_deref(),
            Some("273, -1")
        );
        assert_eq!(
            values(&[1, 0, 0, 128], 4, 9).as_deref(),
            Some("2147483649U")
        );
        assert_eq!(values(&[255, 0], 1, 4).as_deref(), Some("-1, 0"));
        assert_eq!(
            values(&(-0.0f32).to_le_bytes(), 4, 12).as_deref(),
            Some("-0.0F")
        );
        assert_eq!(values(&[0, 1], 1, 2).as_deref(), Some("false, true"));
    }
    #[test]
    fn reject_truncation_noncanonical_and_nonfinite_literals() {
        assert!(values(&[1, 2, 3], 2, 6).is_none());
        assert!(values(&[0, 2], 1, 2).is_none());
        assert!(values(&f64::NAN.to_le_bytes(), 8, 13).is_none());
        assert!(values(&f32::INFINITY.to_le_bytes(), 4, 12).is_none());
        assert!(values(&[0; 8], 8, 0x12).is_none());
    }
}
