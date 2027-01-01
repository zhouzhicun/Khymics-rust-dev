//! A delegate constructor consumes a target object and a *different*
//! MethodInfo from its own descriptor. A method group is sound only if
//! this is the exact constructed class and the Invoke contract agrees.
use super::*;
pub(crate) struct MethodGroup {
    pub receiver: Id,
    pub method: String,
    pub(super) descriptor: Id,
}

fn compatible(
    m: &Model<'_>,
    source: &Signature,
    delegate: &Signature,
    invoke: usize,
) -> Option<String> {
    let method = &m.md.methods[source.mid];
    let contract = &m.md.methods[invoke];
    let [arg] = method.parameters.as_slice() else {
        return None;
    };
    let [param] = contract.parameters.as_slice() else {
        return None;
    };
    let result = m.info(method.return_type as u32)?;
    let expected = m.info(contract.return_type as u32)?;
    if method.name.starts_with('.')
        || !matches!(method.flags & 7, 3 | 6)
        || method.flags & 0x1c50 != 0
        || method.generic_container != -1
        || method.impl_flags != 0
        || contract.impl_flags != 3
        || contract.flags != 0x1c6
        || source.var != delegate.var
        || !source.formal(m, m.info(arg.type_index as u32)?)
        || !delegate.formal(m, m.info(param.type_index as u32)?)
        || result.by_ref
        || expected.by_ref
        || !matches!(result.kind, 1 | 2)
        || result.kind != expected.kind
    {
        return None;
    }
    let name = ident(&method.name);
    let owner = m.typedef(method.declaring_type);
    let start = owner.method_start as usize;
    let mut same =
        m.md.methods
            .get(start..start + owner.method_count as usize)?
            .iter()
            .enumerate()
            .filter(|(_, f)| ident(&f.name) == name);
    (same.next()?.0 + start == source.mid && same.next().is_none()).then_some(name)
}

impl Analysis {
    pub(super) fn method_group(
        &self,
        m: &Model<'_>,
        caller: usize,
        s: &Step,
        class: i32,
        sig: &Signature,
    ) -> Option<MethodGroup> {
        let ctor = &m.md.methods[sig.mid];
        let [obj, ptr] = ctor.parameters.as_slice() else {
            return None;
        };
        for (ty, kind) in [(obj.type_index, 0x1c), (ptr.type_index, 0x18)] {
            let arg = m.info(ty as u32)?;
            if arg.kind != kind || arg.by_ref {
                return None;
            }
        }
        let (invoke, _) = crate::infer::delegate::declaration(m, class)?;
        let receiver = self.root(s.read(1)?);
        let descriptor = s.read(2)?;
        let (_, offset) = self.pointer_load(descriptor)?;
        if offset % 8 != 0 {
            return None;
        }
        let spec = m.native.method_context_spec(
            m.image(caller),
            m.md.methods[caller].token,
            u32::try_from(offset / 8).ok()?,
        )?;
        let mid = m.native.method_spec(spec)? as usize;
        let method = m.md.methods.get(mid)?;
        let closed = m.native.owner_arguments(spec, 1)?;
        let var = variable(m, caller, m.native.type_at(closed[0])?)?;
        // Reuse a proven new-expression only. No deferred field reads, null
        // target, virtual lookup or inference based on a display name.
        let allocation = self
            .open_calls
            .values()
            .filter_map(|call| call.allocation.as_ref())
            .find(|site| site.root == receiver && site.group.is_none())?;
        let ty = m.info(allocation.ty as u32)?;
        if ty.definition != Some(method.declaring_type)
            || variable(
                m,
                caller,
                m.native.type_at(m.native.class_arguments(ty, 1)?[0])?,
            )? != var
        {
            return None;
        }
        let source = Signature {
            mid,
            var,
            formal: m.typedef(method.declaring_type).generic_container,
            owner: local_nested(m, caller, method.declaring_type)?,
            name: sig.name.clone(),
            instance: true,
        };
        Some(MethodGroup {
            receiver,
            descriptor,
            method: compatible(m, &source, sig, invoke)?,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::metadata::{GenericContainer, GenericParameter, Parameter};
    #[test]
    fn delegate_contract_requires_both_owner_variables_and_the_same_result() {
        let mut elf = crate::native::tests::example();
        elf[0x480..0x48b].copy_from_slice(b"Example.dll");
        // Owner VAR 0, delegate VAR 1, Boolean and Void.
        for (i, kind) in [0x13u8, 0x13, 2, 1].into_iter().enumerate() {
            let p = 0x680 + 16 * i;
            elf[p..p + 16].fill(0);
            elf[p + 10] = kind;
        }
        elf[0x690] = 1;
        let input = crate::input::Inputs {
            elf,
            metadata: crate::metadata::tests::fixture(31, 4),
        };
        let mut m = Model::load(&input).unwrap();
        m.md.generic_containers = (0..2)
            .map(|i| GenericContainer {
                owner: i,
                is_method: false,
                parameter_start: i,
                parameter_count: 1,
            })
            .collect();
        m.md.generic_parameters = (0..2)
            .map(|owner| GenericParameter {
                owner,
                name: "T".into(),
                number: 0,
                flags: 0,
                constraint_count: 0,
                constraint_start: 0,
            })
            .collect();
        m.md.types[0].method_start = 0;
        m.md.types[0].method_count = 1;
        let f = &mut m.md.methods[0];
        f.name = "<M>b__0".into();
        f.declaring_type = 0;
        f.flags = 0x83;
        f.impl_flags = 0;
        f.generic_container = -1;
        f.return_type = 2;
        f.parameters = vec![Parameter {
            name: "item".into(),
            type_index: 0,
            token: 0,
        }];
        let mut invoke = f.clone();
        invoke.name = "Invoke".into();
        invoke.flags = 0x1c6;
        invoke.impl_flags = 3;
        invoke.parameters[0].type_index = 1;
        m.md.methods.push(invoke);
        let which = m.md.methods.len() - 1;
        let sig = |formal| Signature {
            mid: 0,
            var: 3,
            name: "T".into(),
            formal,
            owner: String::new(),
            instance: true,
        };
        let source = sig(0);
        let mut delegate = sig(1);
        assert_eq!(
            compatible(&m, &source, &delegate, which).as_deref(),
            Some("_M_b__0")
        );
        delegate.var = 4;
        assert!(compatible(&m, &source, &delegate, which).is_none());
        delegate.var = 3;
        m.md.methods[0].parameters[0].type_index = 1;
        assert!(compatible(&m, &source, &delegate, which).is_none());
        m.md.methods[0].parameters[0].type_index = 0;
        m.md.methods[which].return_type = 3;
        assert!(compatible(&m, &source, &delegate, which).is_none());
        m.md.methods[which].return_type = 2;
        m.md.methods[0].flags |= 0x40;
        assert!(compatible(&m, &source, &delegate, which).is_none());
    }
}
