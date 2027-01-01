//! Replace a verified helper only when its actual storage can be
//! represented in managed code. Unknown interior pointers remain native.
use super::*;
use crate::helpers::{Helper, memory::*};

impl Writer<'_> {
    // A loaded Il2CppType* is the handle at the ABI boundary. Only the
    // core conversion yields the System.Type object denoted by typeof(T).
    pub(super) fn is_type_token(&self, s: &Step, id: usize, arg: &str) -> bool {
        let m = self.model;
        let method = &m.md.methods[id];
        let [formal] = method.parameters.as_slice() else {
            return false;
        };
        let Some(source) = s.read(0).map(|v| self.analysis.root(v)) else {
            return false;
        };
        if !self.facts.type_handles.contains(&source)
            || self.facts.derefs.get(&source).map(String::as_str) != Some(arg)
            || method.flags & 16 == 0
            || method.generic_container != -1
            || !matches!(m.image(id), "mscorlib.dll" | "System.Private.CoreLib.dll")
        {
            return false;
        }
        let owner = &m.md.types[method.declaring_type as usize];
        let (Some(handle), Some(ret)) = (
            m.info(formal.type_index as u32),
            m.info(method.return_type as u32),
        ) else {
            return false;
        };
        owner.namespace == "System"
            && owner.name == "Type"
            && !ret.by_ref
            && ret.kind == 0x12
            && ret.definition == Some(method.declaring_type)
            && !handle.by_ref
            && handle.kind == 0x11
            && handle.definition.is_some_and(|index| {
                let i = index as usize;
                m.image_of_type.get(i) == m.image_of_type.get(method.declaring_type as usize)
                    && m.md
                        .types
                        .get(i)
                        .is_some_and(|t| t.name == "RuntimeTypeHandle" && t.namespace == "System")
            })
    }

    // An inline metadata publication is implicit in a managed allocation
    // or the current method's exception context. Preserve its position in
    // the listing. Never move a resolver across a memory effect or consume
    // a MethodSpec, an arbitrary method, or a shared result.
    pub(super) fn metadata_role(&mut self, s: &Step) -> Option<&'static str> {
        let result = s.written(0)?;
        let memory = s.written(MEM)?;
        if self.g.uses[result as usize] != 1 {
            return None;
        }
        let next = |n: usize| {
            let op = self.g.steps.get(self.at + n)?;
            (!self.g.index.contains_key(&op.ins.pc)).then_some(op)
        };
        let helper = |op: &Step| {
            let Flow::Call(pc) = op.ins.flow else {
                return None;
            };
            (op.read(MEM) == Some(memory))
                .then(|| self.model.helpers.get(&pc).copied())
                .flatten()
        };
        let first = next(1)?;
        if let Some(&ty) = self.facts.resolved_classes.get(&result) {
            let h = helper(first)?;
            let info = self.model.info(ty as u32)?;
            return (first.read(0) == Some(result)
                && self.analysis.class(result) == Some(ty)
                && h.name == "il2cpp_object_new"
                && h.args == 1
                && h.returns
                && self.g.uses[first.written(0)? as usize] > 0
                && crate::infer::reference(self.model, info)
                && crate::layout::closed_element(self.model, info))
            .then_some("allocation type");
        }
        // Only the exact full-width move of the returned MethodInfo.
        if self.model.keep_fallthrough
            || self.facts.resolved_methods.get(&result) != Some(&self.id)
            || first.ins.word != 0xaa00_03e1
            || first.read(0) != Some(result)
        {
            return None;
        }
        let context = first.written(1)?;
        if self.g.uses[context as usize] != 1 {
            return None;
        }
        let receive = next(2)?;
        // Move the thrown value into X0, without overwriting MethodInfo.
        if receive.ins.word & 0xffe0ffff != 0xaa0003e0 {
            return None;
        }
        let raise = next(3)?;
        let h = helper(raise)?;
        if h.name != "il2cpp_codegen_raise_exception"
            && h.name != "il2cpp_codegen_raise_exception_reset_trace"
            || !h.noreturn()
            || h.args != 2
            || raise.read(0) != Some(receive.written(0)?)
            || raise.read(1) != Some(context)
        {
            return None;
        }
        self.consumed.insert(context);
        Some("throw context")
    }

    // A partial switch must execute the original read exactly once.
    // Zero-extend a reloaded W selector before scaling (except SXTW),
    // and extend the table entry by its own signedness before target ADD.
    pub(super) fn dispatch_read(&mut self, s: &Step, index: Reg, c: &mut Code) {
        let w = s.ins.word;
        let offset = self.get(s, index);
        let base = self.get(s, ((w >> 5) & 31) as Reg);
        let rhs = dispatch_expression(w, &s.ins.mnemonic, &base, &offset);
        self.opaque += 1;
        self.assign(s, (w & 31) as Reg, rhs, true, c);
    }

    // A managed ref/out expression names a static field directly. Credit
    // only the specific SSA input replaced at this call, not the address
    // base or any other argument. The normal address pass walks back over
    // exact copies and offsets once all their users have been accounted for.
    pub(super) fn static_arguments(
        &self,
        s: &Step,
        covered: &mut std::collections::HashMap<Id, u32>,
    ) {
        let (target, tail) = match s.ins.flow {
            Flow::Call(t) => (t, false),
            Flow::Jump(t) if !self.g.index.contains_key(&t) => (t, true),
            _ => return,
        };
        let pc = &s.ins.pc;
        if self.stack.boxed_arguments.contains_key(pc)
            || self.analysis.aggregate_operators.contains_key(pc)
            || self.analysis.field_getters.contains_key(pc)
            || self.analysis.predicates.contains_key(pc)
            || self.analysis.shared_results.contains_key(pc)
            || self.analysis.shared_refs.contains_key(pc)
            || self.analysis.static_accessors.contains_key(pc)
        {
            return;
        }
        if let Some(helper) = self.model.helpers.get(&target) {
            // runtime() renders the CAS helper's first argument via
            // atomic_field. The value and comparand remain plain inputs.
            if !tail
                && *helper == CAS
                && let Some(addr) = s.read(0)
                && matches!(
                    self.analysis.atomic_field(self.model, addr, self.id),
                    Some((crate::infer::Access::Static(..), _))
                )
            {
                *covered.entry(addr).or_default() += 1;
            }
            return;
        }
        let Some(id) = self.model.unique(target) else {
            return;
        };
        let method = &self.model.md.methods[id];
        // Use an ordinary static signature with a leading ref/out
        // parameter. It is evaluated first and cannot be a receiver.
        // A stack borrow, forwarded parameter or cursor uses a different
        // expression in arguments() and cannot retire this address.
        if method.flags & 16 != 0
            && let Some(parameter) = method.parameters.first()
            && let Some(info) = self.model.info(parameter.type_index as u32)
            && info.by_ref
            && let Some(addr) = s.read(0)
            && self.analysis.root(addr) >= 8
            && !self.analysis.specialized.contains_key(pc)
            && !self.facts.init.contains(&target)
            && !matches!(method.name.as_ref(), ".ctor" | "InitializeArray")
            && (!tail || self.model.return_reg(self.id).is_none() || self.tail_result(s, id))
            && !matches!(self.stack.action(*pc, 0), crate::stack::Action::Borrow(_))
            && !self.cursors.contains_key(&self.analysis.root(addr))
            && crate::layout::closed_element(self.model, info)
            && matches!(
                self.analysis.reference_access(self.model, addr, info),
                Some(crate::infer::Access::Static(..))
            )
        {
            *covered.entry(addr).or_default() += 1;
        }
    }

    pub(super) fn runtime(&self, s: &Step, h: Helper, args: &[String]) -> Option<String> {
        match h {
            FENCE => Some("System.Threading.Thread.MemoryBarrier()".into()),
            CHECK | LOAD | STORE => {
                let t = self.model.info(self.analysis.ty(s.read(0)?)? as u32)?;
                if t.by_ref || t.kind != 0x1d {
                    return None;
                }
                let elem = self.model.native.type_at(t.data)?;
                if !crate::infer::reference(self.model, elem) {
                    return None;
                }
                let array = &args[0];
                if h == CHECK {
                    // IsInst uses the *runtime* element class (covariance).
                    // Check before the bounds test, including the null fast
                    // path. A pattern variable evaluates the value once.
                    let value = reference_arg(&args[1]);
                    let tmp = format!("__element_{:X}", s.ins.pc);
                    return Some(format!(
                        "if ((object)({value}) is object {tmp} && !((System.Array)({array})).GetType().GetElementType().IsInstanceOfType({tmp})) throw new System.ArrayTypeMismatchException()"
                    ));
                }
                if !self.low_word(s.read(1)?) {
                    return None;
                }
                let index = &args[1];
                let index = if imm(index).is_some() {
                    index.to_owned()
                } else {
                    format!("unchecked((uint)({index}))")
                };
                // All reference SZARRAYs support object[] covariance.
                // The cast also prevents a dynamic indexer from converting
                // the stored reference through an overloaded conversion.
                let slot = format!("((object[])({array}))[{index}]");
                if h == LOAD {
                    Some(slot)
                } else {
                    Some(format!("{slot} = (object)({})", reference_arg(&args[2])))
                }
            }
            CAS => {
                let (location, ty) = self
                    .analysis
                    .atomic_field(self.model, s.read(0)?, self.id)?;
                let (place, _) = self.render_access(location, 0)?;
                let name = self.model.source_type(ty);
                let cast = |index: usize| {
                    let arg = &args[index];
                    if let Some(id) = s.read(index as Reg).map(|id| self.analysis.root(id))
                        && self.atomic_types.get(&id) == Some(&name)
                        && self.values[id as usize] == *arg
                    {
                        return arg.clone();
                    }
                    format!("({name})(object)({})", reference_arg(arg))
                };
                Some(format!(
                    "global::System.Threading.Interlocked.CompareExchange<{name}>(ref {place}, {}, {})",
                    cast(1),
                    cast(2)
                ))
            }
            _ => None,
        }
    }
}

fn reference_arg(s: &str) -> &str {
    if imm(s) == Some(0) { "null" } else { s }
}

fn dispatch_expression(w: u32, op: &str, base: &str, index: &str) -> String {
    let scale = w >> 30;
    let bytes = 1 << scale;
    let signed = w & (1 << 23) != 0;
    let ty = if signed {
        ["sbyte", "short", "int"]
    } else {
        ["byte", "ushort", "uint"]
    }[scale as usize];
    let extend = if (w >> 13) & 7 == 6 { "(int)" } else { "" };
    format!(
        "unchecked((ulong)({ty})Native.{op}{bytes}((ulong)({base}) + ((ulong){extend}(uint)({index}) << {scale})))"
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn partial_dispatch_widens_the_slot_before_scaling_and_extends_the_entry() {
        let byte = dispatch_expression(0x3863690a, "ldrb", "p", "i");
        assert_eq!(
            byte,
            "unchecked((ulong)(byte)Native.ldrb1((ulong)(p) + ((ulong)(uint)(i) << 0)))"
        );
        let signed = dispatch_expression(0x78a3d90a, "ldrsh", "p", "i");
        assert_eq!(
            signed,
            "unchecked((ulong)(short)Native.ldrsh2((ulong)(p) + ((ulong)(int)(uint)(i) << 1)))"
        );
    }
}
