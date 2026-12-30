//! Replace a verified helper only when its actual storage can be
//! represented in managed code. Unknown interior pointers remain native.
use super::*;
use crate::helpers::{Helper, memory::*};

impl Writer<'_> {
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
                let name = self.model.ty(ty);
                let cast = |arg: &str| format!("({name})(object)({})", reference_arg(arg));
                Some(format!(
                    "System.Threading.Interlocked.CompareExchange<{name}>(ref {place}, {}, {})",
                    cast(&args[1]),
                    cast(&args[2])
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
