//! Typed operations over the refined SSA graph. A call's class operand
//! is part of the operation, not an expression that needs a C# local.
//! Keep machine identities so unclaimed uses and effects stay observable.
pub(crate) mod accessors;
pub(crate) mod aggregate;
pub(crate) mod array;
mod class_call;
pub(crate) use class_call::{ClassCall, ClassOp, Metadata};
pub(crate) mod memory;
pub(crate) mod preservation;
mod primitive;
pub(crate) mod transfer;
pub(crate) mod unbox;
pub(crate) use primitive::Primitive;

use crate::graph::{Id, Reg, Step, V0};

// MOV Vd.16B, Vn.16B is ORR of two identical operands. It preserves
// every bit, but provides no evidence of the scalar type of its source.
pub(crate) fn vector_copy(s: &Step) -> Option<(Id, Id)> {
    let word = s.ins.word;
    let src = ((word >> 5) & 31) as Reg;
    if word & 0xffe0fc00 != 0x4ea01c00 || (word >> 16) & 31 != u32::from(src) {
        return None;
    }
    Some((s.written(V0 + (word & 31) as Reg)?, s.read(V0 + src)?))
}
