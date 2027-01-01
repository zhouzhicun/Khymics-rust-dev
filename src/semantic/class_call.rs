use crate::{
    arm64::Flow,
    graph::{Graph, Id, Step},
    helpers::Helper,
    infer::Analysis,
    model::Model,
};
use std::collections::HashMap;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum ClassOp {
    Initialize,
    Allocate,
    NewArray { narrow: bool },
    IsInstance,
}

impl ClassOp {
    fn decode(h: Helper) -> Option<(Self, u8)> {
        if h.math.is_some() {
            return None;
        }
        Some(match (h.name, h.args, h.returns) {
            ("il2cpp_object_new", 1, true) => (Self::Allocate, 0),
            ("il2cpp_array_new_specific", 2, true) => (Self::NewArray { narrow: false }, 0),
            ("il2cpp_codegen_array_new_specific_u32", 2, true) => {
                (Self::NewArray { narrow: true }, 0)
            }
            ("il2cpp_codegen_isinst", 2, true) => (Self::IsInstance, 1),
            (
                "il2cpp_runtime_class_init" | "il2cpp_codegen_runtime_class_init_guarded",
                1,
                false,
            ) => (Self::Initialize, 0),
            _ => return None,
        })
    }
}

#[derive(Clone, Copy, Debug)]
pub(crate) struct ClassCall {
    pub(crate) op: ClassOp,
    pub(crate) ty: i32,
    pub(crate) descriptor: Id,
    target: u64,
}

impl ClassCall {
    // Bind after ABI refinement. In particular, X0 of an isinst is a live
    // object even if X1 becomes the type operand of an "as" expression.
    pub(crate) fn bind(m: &Model<'_>, a: &Analysis, s: &Step, target: u64) -> Option<Self> {
        let helper = *m.helpers.get(&target)?;
        let (op, reg) = ClassOp::decode(helper)?;
        let descriptor = s.read(reg)?;
        let ty = a.class(descriptor)?;
        let info = m.info(ty.try_into().ok()?)?;
        if info.by_ref {
            return None;
        }
        match op {
            ClassOp::IsInstance if !crate::infer::reference(m, info) => return None,
            ClassOp::NewArray { .. } if info.kind != 0x1d || !m.source_type(ty).ends_with("[]") => {
                return None;
            }
            _ => {}
        }
        Some(Self {
            op,
            ty,
            descriptor,
            target,
        })
    }

    // Initialization is itself conditional and is charged by the guard
    // verifier. The other operations need only the type identity.
    pub(crate) fn implicit_type(self) -> Option<(Id, i32)> {
        (self.op != ClassOp::Initialize).then_some((self.descriptor, self.ty))
    }
}

#[derive(Default)]
pub(crate) struct Metadata {
    calls: HashMap<u64, ClassCall>,
    boxes: std::collections::HashSet<Id>,
    private: std::collections::HashSet<Id>,
}
impl Metadata {
    pub(crate) fn lower(
        g: &Graph,
        m: &Model<'_>,
        a: &Analysis,
        stack: &crate::stack::Plan,
    ) -> Self {
        let mut plan = Self::default();
        for s in &g.steps {
            if let Flow::Call(pc) = s.ins.flow
                && !g.index.contains_key(&pc)
                && let Some(call) = ClassCall::bind(m, a, s, pc)
            {
                if let Some((id, _)) = call.implicit_type()
                    && g.uses[id as usize] == 1
                {
                    plan.private.insert(id);
                }
                plan.calls.insert(s.ins.pc, call);
            }
            if stack.boxed_arguments.contains_key(&s.ins.pc)
                && let Some(value) = s.written(0)
            {
                plan.boxes.insert(value);
            }
        }
        plan
    }
    // Only full X-register copies may alias an original managed reference.
    pub(crate) fn reference(&self, facts: &crate::usage::Facts, root: Id) -> bool {
        self.boxes.contains(&root)
            || facts.literal_values.contains(&root)
            || facts.selected_strings.contains(&root)
    }
    pub(crate) fn private_class(&self, id: Id) -> bool {
        self.private.contains(&id)
    }
    pub(crate) fn call(&self, s: &Step, target: u64) -> Option<ClassCall> {
        self.calls
            .get(&s.ins.pc)
            .copied()
            .filter(|c| c.target == target)
    }
    pub(crate) fn implicit_types(&self) -> impl Iterator<Item = (Id, i32)> + '_ {
        self.calls
            .values()
            .copied()
            .filter_map(ClassCall::implicit_type)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn class_operands_require_the_exact_runtime_abi() {
        let decode = |n, a, r| ClassOp::decode(Helper::new(n, a, r));
        assert_eq!(
            decode("il2cpp_codegen_isinst", 2, true),
            Some((ClassOp::IsInstance, 1))
        );
        assert_eq!(
            decode("il2cpp_codegen_array_new_specific_u32", 2, true),
            Some((ClassOp::NewArray { narrow: true }, 0))
        );
        assert_eq!(
            decode("il2cpp_object_new", 1, true),
            Some((ClassOp::Allocate, 0))
        );
        assert_eq!(decode("il2cpp_object_new", 2, true), None);
        assert_eq!(decode("il2cpp_runtime_class_init", 1, true), None);
        assert_eq!(decode("il2cpp_value_box", 2, true), None);
        let init = ClassCall {
            op: ClassOp::Initialize,
            ty: 3,
            descriptor: 80,
            target: 1000,
        };
        assert_eq!(init.implicit_type(), None);
        assert_eq!(
            ClassCall {
                op: ClassOp::Allocate,
                ..init
            }
            .implicit_type(),
            Some((80, 3))
        );
    }
}
