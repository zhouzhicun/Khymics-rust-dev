//! Reproduce Type.GetType in the actual calling method so IL2CPP can
//! supply the same calling assembly. Do not move this into a helper.
use super::*;

impl Writer<'_> {
    pub(super) fn reflection_type(&self, s: &Step, pc: u64) -> Option<()> {
        let method = |r| {
            let id = s.read(r)?;
            self.facts.fixed_methods.contains(&id).then_some(())?;
            self.facts.methods.get(&id).copied()
        };
        let id = method(1)?;
        let m = self.model;
        let f = m.md.methods.get(id)?;
        let [arg] = f.parameters.as_slice() else {
            return None;
        };
        let owner = m.md.types.get(f.declaring_type as usize)?;
        let formal = m.info(arg.type_index as u32)?;
        let actual = m.info(self.analysis.ty(self.analysis.root(s.read(0)?))? as u32)?;
        let ret = m.info(f.return_type as u32)?;
        if method(2)? != self.id
            || m.helpers.contains_key(&pc)
            || !matches!(m.image(id), "mscorlib.dll" | "System.Private.CoreLib.dll")
            || f.flags & 0x457 != 0x16
            || f.generic_container != -1
            || f.name != "GetType"
            || owner.namespace != "System"
            || owner.name != "Type"
            || formal.kind != 0xe
            || formal.by_ref
            || actual.kind != 0xe
            || actual.by_ref
            || ret.by_ref
            || ret.kind != 0x12
            || ret.definition != Some(f.declaring_type)
        {
            return None;
        }
        crate::helpers::type_lookup::verified(&m.native, pc, &m.helpers, |a| m.unregistered(a))
    }
}
