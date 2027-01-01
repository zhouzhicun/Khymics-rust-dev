//! Distinguish the physical word width used by the CPU from the declared
//! C# type. In particular, dynamic operators are not ordinary integer casts.
use super::*;

pub(super) use crate::graph::scalar::{float_inputs, scalar_views};

/// Use the scalar operation at the physical operand width. Number forms
/// select the numeric operand for a quiet NaN, unlike ordinary Min/Max.
/// The pseudocode models numeric results, not FPCR or exception flags.
pub(super) fn extrema(
    ins: &crate::arm64::Instruction,
    a: &str,
    b: &str,
    api: math::Api<'_>,
) -> Option<String> {
    let op = match ins.mnemonic.as_str() {
        "fmin" => "Min",
        "fmax" => "Max",
        "fminnm" => "MinNumber",
        "fmaxnm" => "MaxNumber",
        _ => return None,
    };
    let [dst, x, y] = ins.operands.as_slice() else {
        return None;
    };
    let (lane, ty) = match dst.as_bytes().first()? {
        b's' => ('s', "float"),
        b'd' => ('d', "double"),
        _ => return None,
    };
    if !x.starts_with(lane) || !y.starts_with(lane) || [dst, x, y].iter().any(|r| reg(r).is_none())
    {
        return None;
    }
    if ty == "float"
        && let Some(expr) = api.bounded(op, a, b, ins.pc)
    {
        return Some(expr);
    }
    Some(format!("{ty}.{op}(({ty})({a}), ({ty})({b}))"))
}

/// Only scalar S/D instructions with an explicit rounding rule. Fixed-point
/// scales, FPCR-selected modes and vector lane conversions are distinct.
/// ConvertToInteger saturates at the destination width and maps NaN to zero.
pub(super) fn rounding(
    ins: &crate::arm64::Instruction,
    value: &str,
    api: math::Api<'_>,
) -> Option<String> {
    let [dst, src] = ins.operands.as_slice() else {
        return None;
    };
    reg(dst)?;
    reg(src)?;
    let fp = match src.as_bytes().first()? {
        b's' => "float",
        b'd' => "double",
        _ => return None,
    };
    let op = ins.mnemonic.as_str();
    let integer = if op.starts_with("frint") {
        if dst.as_bytes().first() != src.as_bytes().first() {
            return None;
        }
        None
    } else {
        Some(match (dst.as_bytes().first()?, op.as_bytes().last()?) {
            (b'w', b's') => "int",
            (b'w', b'u') => "uint",
            (b'x', b's') => "long",
            (b'x', b'u') => "ulong",
            _ => return None,
        })
    };
    let v = format!("({fp})({value})");
    let rounded = match op {
        "frintn" | "fcvtns" | "fcvtnu" => api.call(fp, "Round", &[&v]),
        "fcvtas" | "fcvtau" => api.away(fp, &v),
        "frinta" => format!("{fp}.Round({v}, System.MidpointRounding.AwayFromZero)"),
        "frintm" | "fcvtms" | "fcvtmu" => api.call(fp, "Floor", &[&v]),
        "frintp" | "fcvtps" | "fcvtpu" => api.call(fp, "Ceiling", &[&v]),
        "frintz" => api.call(fp, "Truncate", &[&v]),
        "fcvtzs" | "fcvtzu" => v,
        _ => return None,
    };
    Some(match integer {
        Some(ty) => api.integer(fp, ty, &rounded, ins.pc),
        None => rounded,
    })
}

// UBFX leaves precisely the extracted low bits. Arithmetic shift
// followed by this mask has the same result as logical shift: every
// bit introduced by the sign fill is outside the field. Keep the
// operand signed in C# to avoid unintended unsigned promotions.
fn unsigned_slice(field: crate::arm64::Bitfield, value: &str, kind: u8) -> Option<String> {
    if field.kind != crate::arm64::FieldKind::Unsigned
        || field.rotate > field.end
        || field.end + 1 == field.bits
    {
        return None;
    }
    if !matches!(kind, 8..=11) || (field.end >= 32 && kind < 10) {
        return None;
    }
    let width = field.end + 1 - field.rotate;
    let mask = (1u64 << width) - 1;
    let ty = if field.end < 31 { "int" } else { "long" };
    let mut v = if matches!((kind, ty), (8, "int") | (10, "long")) {
        value.to_owned()
    } else {
        format!("unchecked(({ty})({value}))")
    };
    if field.rotate != 0 {
        v = format!("({v} >> {})", field.rotate);
    }
    Some(format!("({v} & {mask:#x})"))
}

// The left operand determines the architectural shift mask. The count
// must be an int in C#. A dynamic IntPtr/UIntPtr can throw on a direct
// conversion to int even in unchecked code. Preserve its native bits in
// a long before truncating to the low word.
pub(super) fn right_shift(value: &str, count: &str, wide: bool, signed: bool) -> String {
    let ty = match (wide, signed) {
        (true, true) => "long",
        (true, false) => "ulong",
        (false, true) => "int",
        (false, false) => "uint",
    };
    if imm(count).is_some() {
        format!("(unchecked(({ty})({value})) >> {count})")
    } else {
        // The two conversions share a single unchecked context.
        format!("unchecked(({ty})({value}) >> (int)(long)({count}))")
    }
}

// A managed Char is one UTF-16 code unit, including isolated surrogates.
// Do not pass through Rust char for non-ASCII values or merge pairs.
fn character(word: i64) -> String {
    let unit = word as u16;
    match unit {
        0 => "'\\0'".into(),
        9 => "'\\t'".into(),
        10 => "'\\n'".into(),
        13 => "'\\r'".into(),
        39 => r"'\''".into(),
        92 => "'\\\\'".into(),
        32..=126 => format!("'{}'", unit as u8 as char),
        _ => format!("'\\u{unit:04X}'"),
    }
}

pub(super) fn narrow_argument(kind: u8, value: &str) -> Option<String> {
    if kind == 3
        && let Some(word) = imm(value)
    {
        return Some(character(word));
    }
    let to = match kind {
        3 => "char",
        4 => "sbyte",
        5 => "byte",
        6 => "short",
        7 => "ushort",
        _ => return None,
    };
    if let Some(word) = imm(value) {
        return Some(integer_argument(to, value, word, kind));
    }
    Some(format!("unchecked(({to})({value}))"))
}

#[test]
fn narrow_literals_preserve_the_low_bits_and_the_bound_overload() {
    for (kind, value, rendered) in [
        (3, "0", r"'\0'"),
        (3, "9", r"'\t'"),
        (3, "39", r"'\''"),
        (3, "45", "'-'"),
        (3, "92", r"'\\'"),
        (3, "0x111", r"'\u0111'"),
        (3, "0xd800", r"'\uD800'"),
        (3, "0x1dc00", r"'\uDC00'"),
        (3, "-1", r"'\uFFFF'"),
        (4, "0xff", "unchecked((sbyte)0xff)"),
        (5, "0xff", "(byte)0xff"),
        (6, "-32768", "(short)(-32768)"),
        (6, "32768", "unchecked((short)32768)"),
        (7, "-1", "unchecked((ushort)(-1))"),
        (3, "p", "unchecked((char)(p))"),
    ] {
        assert_eq!(narrow_argument(kind, value).as_deref(), Some(rendered));
    }
}

#[test]
fn narrow_arguments_use_the_formal_width_and_keep_the_original_expression() {
    for (kind, name) in [
        (3, "char"),
        (4, "sbyte"),
        (5, "byte"),
        (6, "short"),
        (7, "ushort"),
    ] {
        assert_eq!(
            narrow_argument(kind, "x + 1"),
            Some(format!("unchecked(({name})(x + 1))"))
        );
    }
    for kind in [2, 8, 9, 10, 11, 12, 14, 0x11, 0x12] {
        assert!(narrow_argument(kind, "x").is_none());
    }
}

// Direct targets have the original parameter type. Avoid guessing
// a short name, open type argument, nested class or byref representation.
pub(super) fn null_argument(model: &Model<'_>, ty: i32) -> Option<String> {
    let t = model.info(ty as u32)?;
    if t.by_ref {
        return None;
    }
    match t.kind {
        0x0e => Some("string".into()),
        0x1c => Some("object".into()),
        0x12 => {
            let d = model.md.types.get(t.definition? as usize)?;
            (d.bitfield & 1 == 0).then(|| super::exact::public_type(d))?
        }
        _ => None,
    }
}

// A register literal has no intrinsic managed type. Use the proven
// parameter signature only at this specific call, never at its definition.
pub(super) fn argument_literal(model: &Model<'_>, ty: i32, value: &str) -> Option<String> {
    let number = imm(value)?;
    let t = model.info(ty as u32)?;
    if t.by_ref {
        return None;
    }
    if t.kind == 2 && matches!(number, 0 | 1) {
        return Some((number == 1).to_string());
    }
    if number == 0 && crate::infer::reference(model, t) {
        let name = model.source_type(ty);
        if name != "nint" && !name.is_empty() {
            return Some(format!("({name})null"));
        }
    }
    if number == 0 && crate::layout::single_gpr_fields(model, t).is_some() {
        return Some(format!("default({})", model.source_type(ty)));
    }
    let backing = crate::infer::enum_storage(model, ty)?;
    let kind = model.info(backing as u32)?.kind;
    Some(integer_argument(
        &model.source_type(ty),
        value,
        number,
        kind,
    ))
}

// C# hex literals with the high bit set are unsigned. Test the numeric
// literal before the signed interpretation performed by imm(), and only
// request unchecked conversion when the underlying type would overflow.
fn integer_argument(name: &str, value: &str, number: i64, kind: u8) -> String {
    let n = if value.starts_with("0x") {
        i128::from(number as u64)
    } else {
        i128::from(number)
    };
    let fits = match kind {
        4 => i8::try_from(n).is_ok(),
        5 => u8::try_from(n).is_ok(),
        6 => i16::try_from(n).is_ok(),
        7 => u16::try_from(n).is_ok(),
        8 => i32::try_from(n).is_ok(),
        9 => u32::try_from(n).is_ok(),
        10 => i64::try_from(n).is_ok(),
        11 => u64::try_from(n).is_ok(),
        _ => false,
    };
    let cast = if value.starts_with('-') {
        format!("({name})({value})")
    } else {
        format!("({name}){value}")
    };
    if fits {
        cast
    } else {
        format!("unchecked({cast})")
    }
}

// AND #1 on a private Boolean return tests bit zero, including when
// different predecessors supplied a bool, a native int or a wider word.
// Pattern variables are local to each arm. Read only an SSA temporary.
pub(super) fn returned_bit(word: u32, value: &str) -> Option<String> {
    if !matches!(word & !0x3ff, 0x12000000 | 0x92400000) {
        return None;
    }
    let (r, n) = value.strip_prefix("__x")?.split_once('_')?;
    let digits = |s: &str| !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit());
    if !digits(r) || !digits(n) {
        return None;
    }
    let bit = format!("__bit{n}");
    Some(format!(
        "((object){value} switch {{ null => false, bool {bit} => {bit}, nint {bit} => ({bit} & 1) != 0, nuint {bit} => ({bit} & 1) != 0, _ => ({value} & 1) != 0 }})"
    ))
}

impl Writer<'_> {
    // A portable FCVT expression may exceed the inlining budget. It
    // returns a signed int even in a checked caller. Narrow its temporary
    // only if its single CSEL consumer has an integer alternative and a
    // proven signed read, never when an X view could observe upper bits.
    pub(super) fn converted_local(&self, s: &Step, r: Reg) -> Option<&'static str> {
        if !matches!(
            s.ins.mnemonic.as_str(),
            "fcvtzs" | "fcvtms" | "fcvtps" | "fcvtas" | "fcvtns"
        ) || s.ins.operands.len() != 2
            || !s.ins.operands[0].starts_with('w')
            || !s.ins.operands[1].starts_with(['s', 'd'])
            || !self.math_api().unity()
        {
            return None;
        }
        let value = s.written(r)?;
        if self.g.uses[value as usize] != 1 {
            return None;
        }
        let following = &self.g.steps[self.at + 1..];
        let (index, select) = following
            .iter()
            .take(16)
            .enumerate()
            .find(|(_, op)| op.read(r) == Some(value))?;
        let [dst, a, b, ..] = select.ins.operands.as_slice() else {
            return None;
        };
        if select.ins.mnemonic != "csel" || !dst.starts_with('w') {
            return None;
        }
        let other = if reg(a) == Some(r) {
            2
        } else if reg(b) == Some(r) {
            1
        } else {
            return None;
        };
        // The alternate constant can be defined between the FCVT and
        // CSEL. It is not in the emitter's constants table yet.
        let source = reg(&select.ins.operands[other])?;
        let alt = select.read(source)?;
        if self.constants.bits(alt) != Some(1 << 31)
            && !following[..index]
                .iter()
                .any(|x| x.ins.word & !31 == 0x52b0_0000 && x.written(source) == Some(alt))
        {
            return None;
        }
        let dest = reg(dst)?;
        let result = select.written(dest)?;
        if self.g.uses[result as usize] != 1 {
            return None;
        }
        let reader = following[index + 1..]
            .iter()
            .take(16)
            .find(|op| op.read(dest) == Some(result))?;
        if !matches!(
            reader.ins.flow,
            Flow::Return | Flow::Call(_) | Flow::Jump(_) | Flow::CallIndirect | Flow::JumpIndirect
        ) {
            return None;
        }
        self.local_type(select, dest, 8, None)
    }

    // C# promotes the ternary int/uint pair to long. When FCVT writes
    // a signed W result, retain the exact 32-bit pattern of the
    // alternate arm without widening or changing its sign.
    fn select_signed_word(&self, s: &Step, arm: usize, other: usize) -> Option<String> {
        if !s.ins.operands.first()?.starts_with('w') {
            return None;
        }
        let bits = u32::try_from(self.constants.stored_bits(s, arm)?).ok()?;
        if bits <= i32::MAX as u32 {
            return None;
        }
        let src = reg(s.ins.operands.get(other)?)?;
        let value = s.read(src)?;
        let convert = self.g.steps[self.at.saturating_sub(16)..self.at]
            .iter()
            .rev()
            .find(|x| x.written(src) == Some(value))?;
        if !matches!(
            convert.ins.mnemonic.as_str(),
            "fcvtzs" | "fcvtms" | "fcvtps" | "fcvtas" | "fcvtns"
        ) || convert.ins.operands.len() != 2
            || !convert.ins.operands.first()?.starts_with('w')
            || !convert.ins.operands.get(1)?.starts_with(['s', 'd'])
        {
            return None;
        }
        Some(if bits == 1 << 31 {
            "int.MinValue".into()
        } else {
            (bits as i32).to_string()
        })
    }

    // A W write clears the upper half of X. Only specialize a selection
    // for a proven use, and zero-extend *both* paths at a wider return.
    pub(super) fn converted_select(&self, s: &Step, left: &str, right: &str) -> Option<String> {
        let dst = reg(s.ins.operands.first()?)?;
        let value = s.written(dst)?;
        if self.g.uses[value as usize] != 1 {
            return None;
        }
        let (a, b) = if let Some(a) = self.select_signed_word(s, 1, 2) {
            (a, right.to_owned())
        } else {
            (left.to_owned(), self.select_signed_word(s, 2, 1)?)
        };
        let consumer = self.g.steps[self.at + 1..]
            .iter()
            .take(16)
            .find(|x| x.read(dst) == Some(value))?;
        let expr = format!("({} ? {a} : {b})", self.branch(s));
        if consumer.ins.flow == Flow::Return && dst == 0 {
            let ret = self.model.md.methods[self.id].return_type;
            let ty = self.model.info(ret as u32)?;
            return match (ty.by_ref, ty.kind) {
                (false, 8) => Some(expr),
                (false, 9) => Some(format!("unchecked((uint){expr})")),
                (false, 10 | 11) => {
                    Some(format!("unchecked(({})(uint){expr})", self.model.ty(ret)))
                }
                _ => None,
            };
        }
        if matches!(
            consumer.ins.flow,
            Flow::Call(_) | Flow::Jump(_) | Flow::CallIndirect | Flow::JumpIndirect
        ) && self.local_type(s, dst, 8, None) == Some("int")
        {
            return Some(expr);
        }
        // A four-byte store only observes the low bits. A pointer use
        // in the address or a store of X is not the same observation.
        let memory = consumer.ins.memory.as_ref()?;
        (matches!(consumer.ins.mnemonic.as_str(), "str" | "stur")
            && consumer
                .ins
                .operands
                .first()
                .is_some_and(|v| v.starts_with('w') && reg(v) == Some(dst))
            && reg(&memory.base) != Some(dst)
            && memory.index.as_deref().and_then(reg) != Some(dst))
        .then_some(expr)
    }

    // C# cannot combine a dynamic ulong and a long with ^, | or &. With
    // uint and int the same operation widens to long. Use an unsigned
    // literal only when the mask, its peer and the result all have the
    // same proven width. Do not change a mask observed by another use.
    pub(super) fn unsigned_mask(&self, shift: &Step, wide: bool) -> Option<&'static str> {
        let (prefix, bytes, kind, suffix) = if wide {
            ('x', 8, 11, "UL")
        } else {
            ('w', 4, 9, "U")
        };
        let exact = |t: i32| {
            self.model
                .info(t as u32)
                .is_some_and(|i| !i.by_ref && i.kind == kind)
        };
        let memory = |step: &Step| -> Option<bool> {
            use crate::infer::Access;
            if !step.ins.operands.first()?.starts_with(prefix) {
                return None;
            }
            Some(match self.analysis.access(self.model, step, 0, bytes)? {
                Access::Member(_, field)
                | Access::Static(_, field)
                | Access::Nested(_, _, field) => exact(field.ty),
                Access::Index {
                    base, member: None, ..
                } => {
                    let array = self.model.info(self.analysis.ty(base)? as u32)?;
                    let element = self.model.native.type_at(array.data)?;
                    array.kind == 0x1d && !array.by_ref && !element.by_ref && element.kind == kind
                }
                _ => false,
            })
        };
        // Search by SSA ID, not the register number alone. A bounded
        // neighborhood suffices for a scheduled read/modify/write.
        let user = |pos: usize, r: Reg, v: Id| {
            if self.g.uses[v as usize] != 1 {
                return None;
            }
            self.g
                .steps
                .iter()
                .enumerate()
                .skip(pos + 1)
                .take(16)
                .find(|(_, s)| s.read(r) == Some(v))
        };
        let r = reg(shift.ins.operands.first()?)?;
        let (pos, bitop) = user(self.at, r, shift.written(r)?)?;
        let [dst, lhs, rhs] = bitop.ins.operands.as_slice() else {
            return None;
        };
        if !matches!(bitop.ins.mnemonic.as_str(), "eor" | "orr" | "and")
            || ![dst, lhs, rhs].iter().all(|x| x.starts_with(prefix))
            || bitop.ins.word & 0x00c0_fc00 != 0
        {
            return None;
        }
        let peer = reg(if reg(lhs)? == r { rhs } else { lhs })?;
        if peer == r {
            return None;
        }
        let id = bitop.read(peer)?;
        if self.entry_integer(id) != Some(kind) {
            let load = self.g.steps[..pos]
                .iter()
                .rev()
                .take(24)
                .find(|s| s.written(peer) == Some(id))?;
            if !matches!(load.ins.mnemonic.as_str(), "ldr" | "ldur") || !memory(load)? {
                return None;
            }
        }
        let out = reg(dst)?;
        let (_, sink) = user(pos, out, bitop.written(out)?)?;
        let unsigned = if sink.ins.flow == Flow::Return && out == 0 {
            exact(self.model.md.methods[self.id].return_type)
        } else {
            matches!(sink.ins.mnemonic.as_str(), "str" | "stur")
                && reg(sink.ins.operands.first()?) == Some(out)
                && memory(sink)?
        };
        unsigned.then_some(suffix)
    }

    // Integer parameter signedness can be lost even when its bits are
    // untouched. Follow only register moves, stopping at truncation or
    // redefinition. Do not turn a W copy into an X pointer alias.
    pub(super) fn entry_integer(&self, id: Id) -> Option<u8> {
        if id >= 8 {
            return self.integer_moves.get(&id).copied();
        }
        let t = self.model.info(self.argument_types[id as usize]? as u32)?;
        (!t.by_ref && matches!(t.kind, 3..=11)).then_some(t.kind)
    }

    pub(super) fn track_integer_move(&mut self, s: &Step, r: Reg) {
        let [to, from] = s.ins.operands.as_slice() else {
            return;
        };
        // Keep the actual C# representation as well as the architectural
        // width. A W read of X truncates. An X read of W zero-extends.
        if !self.arithmetic_types.is_empty()
            && let Some(input) = reg(from).and_then(|src| s.read(src))
            && let Some(&kind) = self.arithmetic_types.get(&input)
            && let Some(out) = s.written(r)
        {
            let wide = to.starts_with('x');
            let copied = match (wide, kind) {
                (true, 8 | 9) => 10,
                (false, 10 | 11) => 8,
                _ => kind,
            };
            self.arithmetic_types.insert(out, copied);
            self.raw_integers.insert(out);
            if wide {
                self.wide_results.insert(out);
            }
        }
        // A W-to-W MOV preserves a complete 32-bit enum across calls.
        // Do not label the zero-extended X view or a truncated 64-bit enum.
        if !self.enum_results.is_empty()
            && s.ins.word & 0xffe0_ffe0 == 0x2a00_03e0
            && let Some(input) = reg(from).and_then(|src| s.read(src))
            && let Some(&kind @ (8 | 9)) = self.enum_results.get(&self.analysis.root(input))
            && let Some(output) = s.written(r)
        {
            self.enum_results.insert(output, kind);
        }
        // A W copy preserves a canonical Boolean, including a result
        // kept in a callee-saved register across another call.
        if to.starts_with('w')
            && from.starts_with('w')
            && let Some(input) = reg(from).and_then(|src| s.read(src))
            && self.managed_bool(input)
            && let Some(output) = s.written(r)
        {
            self.managed_bools.insert(output);
        }
        if let Some(input) = reg(from).and_then(|src| s.read(src))
            && let Some(kind) = self.entry_integer(input)
            && (to.starts_with('x') && from.starts_with('x')
                || kind <= 9 && to.starts_with('w') && from.starts_with('w'))
            && let Some(output) = s.written(r)
        {
            self.integer_moves.insert(output, kind);
        }
    }

    pub(super) fn unsigned_extract(&self, s: &Step, value: &str) -> Option<String> {
        let field = s.ins.bitfield?;
        let source = s.read(reg(s.ins.operands.get(1)?)?)?;
        let kind = self.entry_integer(source).or_else(|| {
            let t = self.model.info(self.analysis.ty(source)? as u32)?;
            (!t.by_ref).then_some(t.kind)
        })?;
        unsigned_slice(field, value, kind)
    }

    pub(super) fn managed_bool(&self, id: Id) -> bool {
        let root = self.analysis.root(id);
        self.managed_bools.contains(&root)
            || self
                .analysis
                .ty(id)
                .or_else(|| self.argument_types.get(root as usize).copied().flatten())
                .and_then(|ty| self.model.info(ty as u32))
                .is_some_and(|t| !t.by_ref && t.kind == 2)
    }

    // A non-shifted W-register logical instruction on two managed Boolean
    // snapshots can keep its predicate for a single low-bit branch. The
    // operation is eager: the original code has read both operands already.
    fn boolean_branch(&self, s: &Step) -> bool {
        if !matches!(s.ins.mnemonic.as_str(), "and" | "orr" | "eor")
            || s.ins.word & 0x80c0_fc00 != 0
        {
            return false;
        }
        let [dst, lhs, rhs] = s.ins.operands.as_slice() else {
            return false;
        };
        if ![lhs, rhs].iter().all(|v| {
            v.starts_with('w')
                && reg(v)
                    .and_then(|r| s.read(r))
                    .is_some_and(|id| self.managed_bool(id))
        }) {
            return false;
        }
        let Some(r) = reg(dst).filter(|&r| r < crate::graph::SP) else {
            return false;
        };
        let Some(id) = s.written(r) else { return false };
        if self.g.uses[id as usize] != 1 {
            return false;
        }
        let b = self.g.blocks.partition_point(|b| b.start <= s.ins.pc);
        let Some(end) = b
            .checked_sub(1)
            .and_then(|b| self.g.blocks[b].ops.clone().last())
            .map(|j| &self.g.steps[j])
        else {
            return false;
        };
        end.read(r) == Some(id)
            && end.ins.operands.first().is_some_and(|v| v.starts_with('w'))
            && match end.ins.mnemonic.as_str() {
                "tbz" | "tbnz" => end.ins.operands.get(1).and_then(|v| imm(v)) == Some(0),
                "cbz" | "cbnz" => true,
                _ => false,
            }
    }

    // Keep the physical integer for arbitrary users. A proven Boolean
    // consumer may reuse its predicate, or test the saved word if assign()
    // has already materialized it. Never expand a saved expression twice.
    pub(super) fn assign_bit(&mut self, s: &Step, r: Reg, dst: Id, expr: String, c: &mut Code) {
        if self.boolean_branch(s) {
            self.managed_bools.insert(dst);
            self.assign(s, r, expr, false, c);
            return;
        }
        self.assign(s, r, format!("({expr} ? 1 : 0)"), false, c);
        let value = &self.values[dst as usize];
        if !value.is_empty() {
            let predicate = if value == &ident_of(r, dst) {
                format!("{value} != 0")
            } else {
                expr
            };
            self.bool_masks.insert(dst, predicate);
        }
    }

    // CSET produces exactly 0 or 1. An AND with one canonical operand
    // observes only bit zero of the other. ORR and EOR require both
    // inputs to be canonical. Use eager C# operators to preserve reads.
    pub(super) fn returned_logic(&self, s: &Step) -> Option<String> {
        let [_, x, y] = s.ins.operands.as_slice() else {
            return None;
        };
        let bit = |arg: &str| -> Option<(String, bool)> {
            let r = reg(arg)?;
            let id = s.read(r)?;
            let value = self.values.get(id as usize)?;
            if value.is_empty() {
                return None;
            }
            if self.managed_bool(id) {
                return Some((value.clone(), true));
            }
            if let Some(expr) = self.bool_masks.get(&id) {
                return Some((expr.clone(), true));
            }
            (self.raw_integers.contains(&id) || self.entry_integer(id).is_some())
                .then(|| (format!("({value} & 1) != 0"), false))
        };
        let (a, ca) = bit(x)?;
        let (b, cb) = bit(y)?;
        let op = match s.ins.mnemonic.as_str() {
            "and" if ca || cb => "&",
            "orr" if ca && cb => "|",
            "eor" if ca && cb => "^",
            _ => return None,
        };
        Some(format!("(({a}) {op} ({b}))"))
    }

    // AND #1 and unshifted BIC on canonical bits also have an exact
    // Boolean interpretation. Retain an integer value for all other uses.
    pub(super) fn boolean_mask(&self, s: &Step) -> Option<String> {
        if self.boolean_branch(s) {
            return self.returned_logic(s);
        }
        if s.ins.mnemonic == "orr" {
            return None;
        }
        let [_, x, y] = s.ins.operands.as_slice() else {
            return None;
        };
        let a = s.read(reg(x)?)?;
        let value = self.values.get(a as usize)?.as_str();
        if value.is_empty() {
            return None;
        }
        if s.ins.mnemonic == "eor" {
            return (imm(y) == Some(1) && self.managed_bool(a)).then(|| format!("!({value})"));
        }
        if s.ins.mnemonic == "bic" {
            let b = s.read(reg(y)?)?;
            if !self.managed_bool(b) {
                return None;
            }
            let rhs = self.values.get(b as usize)?;
            if rhs.is_empty() {
                return None;
            }
            return if imm(value) == Some(1) {
                Some(format!("!({rhs})"))
            } else if self.managed_bool(a) {
                Some(format!("({value} & !({rhs}))"))
            } else {
                None
            };
        }
        if imm(y) != Some(1) {
            return None;
        }
        if self.managed_bool(a) {
            return Some(value.into());
        }
        if let Some(expr) = self.bool_masks.get(&a).filter(|x| x.len() <= 96) {
            return Some(expr.clone());
        }

        if let Some(flag) = self.returned_flag(a) {
            return Some(flag);
        }
        // Dynamic phis may contain both a Boolean and a literal 0/1. No
        // other integers can be converted this way (bit 0 vs nonzero).
        let n = self.g.blocks.partition_point(|b| b.ops.end <= self.at);
        let p = self.g.blocks.get(n)?.phis.iter().find(|p| p.id == a)?;
        let mut mixed = false;
        let mut boolean = false;
        let mut untyped = false;
        for &(_, id) in &p.args {
            if self.managed_bool(id) {
                boolean = true;
            } else if self.bool_masks.contains_key(&id) {
                boolean = true;
                mixed = true;
            } else if matches!(imm(&self.values[id as usize]), Some(0 | 1)) {
                mixed = true;
            } else if !self.values[id as usize].is_empty() {
                untyped = true;
            } else {
                return None;
            }
        }
        boolean.then(|| {
            if untyped {
                // A dynamic SSA local has already been evaluated. Keep
                // bit extraction on the integer path (including 2 and -1).
                format!("((object){value} is bool ? (bool)(object){value} : ({value} & 1) != 0)")
            } else if mixed {
                format!("global::System.Convert.ToBoolean((object){value})")
            } else {
                value.into()
            }
        })
    }

    /// Only bit zero of the merge is observed. CSET and CSETM share
    /// that bit, and a managed boolean result has already been evaluated.
    /// Keep shifted operands, other bits and shared definitions explicit.
    pub(super) fn boolean_test(&self, tail: &[Step]) -> Option<String> {
        let [set, merge, test] = tail else {
            return None;
        };
        if !matches!(set.ins.mnemonic.as_str(), "cset" | "csetm")
            || !matches!(test.ins.flow, Flow::Conditional(_))
            || !matches!(test.ins.mnemonic.as_str(), "tbz" | "tbnz")
            || test.ins.operands.get(1).and_then(|v| imm(v)) != Some(0)
        {
            return None;
        }
        let operator = match merge.ins.mnemonic.as_str() {
            "orr" => "|",
            "and" => "&",
            "eor" => "^",
            _ => return None,
        };
        let [dest, a, b] = merge.ins.operands.as_slice() else {
            return None;
        };
        let flag = set.written(reg(set.ins.operands.first()?)?)?;
        let result = merge.written(reg(dest)?)?;
        if self.g.uses[flag as usize] != 1
            || self.g.uses[result as usize] != 1
            || test.read(reg(test.ins.operands.first()?)?) != Some(result)
        {
            return None;
        }
        let pair = (merge.read(reg(a)?)?, merge.read(reg(b)?)?);
        let (boolean, n) = match pair {
            (id, other) if id == flag => (other, 2),
            (other, id) if id == flag => (other, 1),
            _ => return None,
        };
        if !self.managed_bools.contains(&self.analysis.root(boolean)) {
            return None;
        }
        set.ins.condition?;
        let condition = self.branch(set);
        let value = format!("({condition}) {operator} ({})", self.arg(merge, n));
        Some(if test.ins.mnemonic == "tbz" {
            format!("!({value})")
        } else {
            value
        })
    }

    pub(super) fn compare_value(&self, s: &Step, n: usize, value: String) -> String {
        let Some(r) = s.ins.operands.get(n).and_then(|v| reg(v)) else {
            return value;
        };
        if s.read(r)
            .is_some_and(|id| self.managed_bools.contains(&self.analysis.root(id)))
        {
            return format!("({value} ? 1 : 0)");
        }
        if !self.arithmetic_types.is_empty()
            && let Some(kind) = s.read(r).and_then(|id| self.arithmetic_types.get(&id))
        {
            return match (s.ins.word >> 31 != 0, kind) {
                (false, 9) => format!("unchecked((int)({value}))"),
                (true, 11) => format!("unchecked((long)({value}))"),
                _ => value,
            };
        }
        // These are register values, not addresses of boxed objects. Keep
        // the entry type separate from pointer/field propagation.
        let Some(ty) = s.read(r).and_then(|v| {
            self.analysis.ty(v).or_else(|| {
                self.argument_types
                    .get(self.analysis.root(v) as usize)
                    .copied()
                    .flatten()
            })
        }) else {
            return value;
        };
        let Some(t) = self.model.info(ty as u32).filter(|t| !t.by_ref) else {
            return value;
        };
        let wide = s.ins.word >> 31 != 0;
        let cast = if wide { "long" } else { "int" };
        match t.kind {
            2 => format!("({value} ? 1 : 0)"),
            // CMP W truncates even a 64-bit managed argument. Signed
            // predicates use the sign bit of the register, not the C# type.
            9 | 10 if !wide => format!("unchecked((int)({value}))"),
            11 => format!("unchecked(({cast})({value}))"),
            0x0f | 0x18 => format!("unchecked(({cast})(nint)({value}))"),
            0x19 => format!("unchecked(({cast})(nuint)({value}))"),
            0x11 if crate::infer::enum_storage(self.model, ty).is_some() => {
                format!("unchecked(({cast})({value}))")
            }
            _ => value,
        }
    }

    // C# does not allow explicit calls to operator methods. Only recover
    // equality when metadata fixes both operand types and the result type.
    // A user-defined conversion to bool can encode engine-specific
    // lifetime checks. Never turn it into a reference-null comparison.
    pub(super) fn reference_bool(&self, id: usize, args: &[String]) -> Option<String> {
        let m = &self.model.md.methods[id];
        if m.name != "op_Implicit" || m.flags & 0x857 != 0x816 || m.generic_container != -1 {
            return None;
        }
        let [formal] = m.parameters.as_slice() else {
            return None;
        };
        let [value] = args else { return None };
        let input = self.model.info(formal.type_index as u32)?;
        let out = self.model.info(m.return_type as u32)?;
        let d = self.model.md.types.get(m.declaring_type as usize)?;
        if input.by_ref
            || input.kind != 0x12
            || input.definition != Some(m.declaring_type)
            || d.flags & 0x20 != 0
            || out.by_ref
            || out.kind != 2
            || value == "0"
        {
            return None;
        }
        let ty = super::exact::public_type(d)?;
        Some(format!("((bool)({ty})(object)({value}))"))
    }

    pub(super) fn equality(&self, id: usize, args: &[String]) -> Option<String> {
        let m = &self.model.md.methods[id];
        let symbol = match m.name.as_ref() {
            "op_Equality" => "==",
            "op_Inequality" => "!=",
            _ => return None,
        };
        let [a, b] = args else { return None };
        let [x, y] = m.parameters.as_slice() else {
            return None;
        };
        let owner = self.model.typedef(m.declaring_type);
        if m.flags & 0x810 != 0x810
            || m.generic_container != -1
            || !self
                .model
                .info(m.return_type as u32)
                .is_some_and(|t| t.kind == 2 && !t.by_ref)
        {
            return None;
        }
        let render = |p: &crate::metadata::Parameter, v: &str| {
            let ty = self.model.info(p.type_index as u32)?;
            if ty.by_ref
                || !((ty.kind == 14 && owner.namespace == "System" && owner.name == "String")
                    || (matches!(ty.kind, 0x11 | 0x12)
                        && ty.definition == Some(m.declaring_type)
                        && owner.generic_container == -1
                        && owner.flags & 0x20 == 0))
            {
                return None;
            }
            let v = if v == "0" && crate::infer::reference(self.model, ty) {
                "null"
            } else {
                v
            };
            let name =
                super::exact::external_type(owner).unwrap_or_else(|| self.model.ty(p.type_index));
            if ty.kind == 0x12 && v == format!("({name})null") {
                return Some(v.to_owned());
            }
            Some(format!("({name})({v})"))
        };
        Some(format!("({} {symbol} {})", render(x, a)?, render(y, b)?))
    }
}

/// Extend each W operand *before* multiplication. The optional addend is
/// already an X value. Subtract forms compute accumulator minus product.
pub(super) fn long_product(op: &str, a: &str, b: &str, acc: impl FnOnce() -> String) -> String {
    let (wide, narrow) = if op.starts_with('s') {
        ("long", "int")
    } else {
        ("ulong", "uint")
    };
    let product = format!("({wide})({narrow})({a}) * ({wide})({narrow})({b})");
    match op {
        "smull" | "umull" => format!("unchecked({product})"),
        "smnegl" | "umnegl" => format!("unchecked(({wide})0 - {product})"),
        _ => {
            let sign = if matches!(op, "smaddl" | "umaddl") {
                "+"
            } else {
                "-"
            };
            format!("unchecked(({wide})({}) {sign} {product})", acc())
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{infer::Analysis, input::Inputs, usage::Facts};
    #[test]
    fn unsigned_slices_respect_the_source_width_and_the_signed_mask_limit() {
        let extract = |word, kind| {
            unsigned_slice(
                crate::arm64::Bitfield::from_word(word).unwrap(),
                "arg",
                kind,
            )
        };
        let byte = 0x53083c20; // ubfx w0,w1,#8,#8
        assert_eq!(extract(byte, 8).as_deref(), Some("((arg >> 8) & 0xff)"));
        assert_eq!(
            extract(byte, 9).as_deref(),
            Some("((unchecked((int)(arg)) >> 8) & 0xff)")
        );
        let high = 0xd368bc20; // ubfx x0,x1,#40,#8
        assert_eq!(extract(high, 10).as_deref(), Some("((arg >> 40) & 0xff)"));
        assert_eq!(
            extract(high, 11).as_deref(),
            Some("((unchecked((long)(arg)) >> 40) & 0xff)")
        );
        assert_eq!(
            extract(0xd340f820, 10).as_deref(),
            Some("(arg & 0x7fffffffffffffff)")
        );
        for kind in [2, 4, 7, 12, 0x11, 0x12] {
            assert!(extract(byte, kind).is_none());
        }
        assert!(extract(high, 8).is_none());
        for word in [0x13083c20, 0x53081820, 0x53087c20] {
            assert!(extract(word, 8).is_none()); // signed, wrapped or full shift
        }
    }

    #[test]
    fn enum_argument_uses_the_literal_range_in_checked_contexts() {
        for (raw, kind, expected) in [
            ("127", 4, "(Mode)127"),
            ("128", 4, "unchecked((Mode)128)"),
            ("128", 5, "(Mode)128"),
            ("-1", 6, "(Mode)(-1)"),
            ("-1", 7, "unchecked((Mode)(-1))"),
            ("0xffffffff", 8, "unchecked((Mode)0xffffffff)"),
            ("0xffffffff", 9, "(Mode)0xffffffff"),
            (
                "0xffffffffffffffff",
                10,
                "unchecked((Mode)0xffffffffffffffff)",
            ),
            ("0xffffffffffffffff", 11, "(Mode)0xffffffffffffffff"),
        ] {
            assert_eq!(
                integer_argument("Mode", raw, imm(raw).unwrap(), kind),
                expected
            );
        }
    }

    fn scalar_example() -> Inputs {
        let mut elf = crate::native::tests::example();
        elf[0x480..0x48b].copy_from_slice(b"Example.dll");
        let mut put = |p: usize, v: u64| elf[p..p + 8].copy_from_slice(&v.to_le_bytes());
        put(0x530, 20);
        put(0x538, 0x740);
        for i in 0..20 {
            put(0x740 + i * 8, 0x800 + (i as u64 % 4) * 16);
        }
        for (i, kind) in [0x00020000, 0x001c0000, 0x00080000, 0x20020000]
            .into_iter()
            .enumerate()
        {
            put(0x808 + i * 16, kind);
        }
        put(0x760, 0x840);
        put(0x848, 0x8011_0000);
        put(0x6e0, 20);
        Inputs {
            elf,
            metadata: crate::metadata::tests::fixture(31, 4),
        }
    }

    #[test]
    fn branch_logic_requires_managed_booleans_and_a_single_bit_test() {
        let pair = scalar_example();
        let check = |right: i32, op: u32, other: u32, branch: u32, expected: bool| {
            let mut m = Model::load(&pair).unwrap();
            let f = &mut m.md.methods[0];
            f.flags = 0x16;
            f.generic_container = -1;
            f.parameters = [("left", 0), ("right", right)]
                .into_iter()
                .map(|(name, type_index)| crate::metadata::Parameter {
                    name: name.into(),
                    token: 0,
                    type_index,
                })
                .collect();
            f.return_type = 2;
            let bytes: Vec<_> = [
                op, other, branch, 0x52800020, 0xd65f03c0, 0x52800000, 0xd65f03c0,
            ]
            .into_iter()
            .flat_map(u32::to_le_bytes)
            .collect();
            let g = Graph::build(0x1000, &bytes, |_| 0, m.return_mask(0)).unwrap();
            let facts = Facts::default();
            let a = Analysis::new(&g, &m, 0, &facts);
            let w = Writer::new(&m, &g, 0, facts, a);
            assert_eq!(
                w.boolean_branch(&g.steps[0]),
                expected,
                "{op:#x} {branch:#x}"
            );
            if expected {
                let facts = Facts::default();
                let a = Analysis::new(&g, &m, 0, &facts);
                let body = crate::emit::render(&m, &g, 0, facts, a).unwrap().0;
                let symbol = match op {
                    0x0a010008 => "&",
                    0x2a010008 => "|",
                    _ => "^",
                };
                assert!(
                    body.contains(&format!("(left) {symbol} (right)")) && !body.contains("ulong"),
                    "{body}"
                );
            }
        };
        let nop = 0xd503201f;
        let and = 0x0a010008; // AND W8,W0,W1
        let tbz = 0x36000068;
        for op in [and, 0x2a010008, 0x4a010008] {
            for branch in [tbz, 0x37000068, 0x34000068, 0x35000068] {
                check(0, op, nop, branch, true);
            }
        }
        check(2, and, nop, tbz, false); // integer operand
        check(0, and, nop, 0x36080068, false); // bit 1
        check(0, and, 0x2a0803e9, tbz, false); // second user
        check(0, 0x0a010408, nop, tbz, false); // shifted
        check(0, 0x32000008, nop, tbz, false); // ORR #1
    }

    #[test]
    fn scalar_projections_require_the_same_width_at_every_use() {
        let pair = scalar_example();
        let m = Model::load(&pair).unwrap();
        // LDP s0,s1,[x10,#8] followed by arithmetic on s0/s1, d0/d1 or
        // a scalar copy. No return operands contribute to the demand.
        let view = |ops: &[u32]| {
            let data: Vec<_> = [0x2d410540u32]
                .into_iter()
                .chain(ops.iter().copied())
                .chain([0xd65f03c0])
                .flat_map(u32::to_le_bytes)
                .collect();
            let g = Graph::build(0x1000, &data, |_| 0, 0).unwrap();
            let views = scalar_views(&g, &m, 0);
            let first = g.steps[0].written(V0).unwrap();
            views.get(&first).copied()
        };
        let single = 0x1e212802; // fadd s2,s0,s1
        let double = 0x1e612802; // fadd d2,d0,d1
        let copy = 0x4ea01c03; // mov v3.16b,v0.16b
        assert_eq!(view(&[copy, 0x1e212862]), Some(32));
        assert_eq!(view(&[copy, 0x1e612862]), Some(64));
        assert_eq!(view(&[copy, 0x1e212862, 0x3d800143]), None); // str q3
        assert_eq!(view(&[0x4ea11c03, 0x1e212862]), None); // ORR distinct sources
        assert_eq!(view(&[single]), Some(32));
        assert_eq!(view(&[double]), Some(64));
        assert_eq!(view(&[single, double]), None);
        assert_eq!(view(&[0x1e204003, 0x1e612862]), None); // fmov s3,s0 then use d3
        assert_eq!(view(&[single, 0x3d800140]), None); // str q0,[x10]
    }

    #[test]
    fn bound_argument_literals_respect_references_integers_and_byrefs() {
        let pair = scalar_example();
        let mut m = Model::load(&pair).unwrap();
        m.md.types[0].name = "Wrapper".to_owned();
        m.md.types[0].bitfield = 1;
        m.md.types[0].generic_container = -1;
        m.md.fields[0].type_index = 2;
        let lit = |t, v| argument_literal(&m, t, v);
        assert_eq!(lit(0, "0").as_deref(), Some("false"));
        assert_eq!(lit(0, "1").as_deref(), Some("true"));
        assert_eq!(lit(1, "0").as_deref(), Some("(object)null"));
        assert_eq!(lit(4, "0").as_deref(), Some("default(global::Ns.Wrapper)"));
        assert!(lit(4, "1").is_none());
        for (t, v) in [(0, "2"), (1, "1"), (2, "0"), (3, "0"), (0, "arg")] {
            assert_eq!(lit(t, v), None);
        }
    }
}

#[test]
fn returning_a_mask_requires_the_exact_instruction_and_an_evaluated_value() {
    let value = "__x19_115";
    for op in [0x12000260, 0x92400260] {
        assert_eq!(
            returned_bit(op, value).as_deref(),
            Some(
                "((object)__x19_115 switch { null => false, bool __bit115 => __bit115, nint __bit115 => (__bit115 & 1) != 0, nuint __bit115 => (__bit115 & 1) != 0, _ => (__x19_115 & 1) != 0 })"
            )
        );
    }
    // AND #3, AND #2, EOR #1, and AND with a variable.
    for op in [0x12000660, 0x121f0260, 0x52000260, 0x0a140260] {
        assert!(returned_bit(op, value).is_none());
    }
    for operand in [
        "Read()",
        "__x0_6.Field",
        "0",
        "__x_1",
        "item",
        "__x1_0++",
        "__v0_1",
    ] {
        assert!(returned_bit(0x12000000, operand).is_none());
    }
}

// Recover the declared scalar only on a matching machine channel. A
// floating value loaded into a GPR (or a word in an FP lane) is still
// its bit representation. The declaration belongs to this SSA snapshot.
pub(super) fn snapshot(kind: u8, reg: Reg, operand: Option<(&str, i64)>) -> Option<&'static str> {
    let (ty, bank, bytes) = match kind {
        2 => ("bool", 'w', 1),
        8 => ("int", 'w', 4),
        9 => ("uint", 'w', 4),
        10 => ("long", 'x', 8),
        11 => ("ulong", 'x', 8),
        12 => ("float", 's', 4),
        13 => ("double", 'd', 8),
        _ => return None,
    };
    if (reg >= V0) != matches!(bank, 's' | 'd')
        || operand.is_some_and(|(name, n)| n != bytes || !name.starts_with(bank))
    {
        return None;
    }
    Some(ty)
}

#[test]
fn snapshots_keep_the_register_channel_and_exact_width() {
    assert_eq!(snapshot(8, 3, Some(("w3", 4))), Some("int"));
    assert_eq!(snapshot(9, 3, Some(("x3", 4))), None);
    assert_eq!(snapshot(12, 0, Some(("w0", 4))), None);
    assert_eq!(snapshot(13, V0, Some(("d0", 4))), None);
    assert_eq!(snapshot(12, V0, None), Some("float"));
    assert_eq!(snapshot(8, V0, None), None);
    assert_eq!(snapshot(0x15, 0, None), None);
}

impl Writer<'_> {
    // A managed type on the definition is insufficient. A compiler can reuse
    // the physical register as an integer, an unused receiver, or a different
    // return channel. Check every use before narrowing the SSA temporary.
    pub(super) fn local_type(
        &self,
        s: &Step,
        r: Reg,
        kind: u8,
        source: Option<(&str, i64)>,
    ) -> Option<&'static str> {
        let name = snapshot(kind, r, source)?;
        let id = s.written(r)?;
        if self.flow_types.name(id) == Some(name) {
            return Some(name);
        }
        let mut left = *self.g.uses.get(id as usize)?;
        if left == 0 || left > 16 {
            return None;
        }
        let same = |i: i32| {
            self.model
                .info(i as u32)
                .is_some_and(|t| !t.by_ref && t.kind == kind)
        };
        for (offset, op) in self.g.steps.get(self.at + 1..)?.iter().take(48).enumerate() {
            if op.read(r) != Some(id) {
                continue;
            }
            let compatible = match op.ins.flow {
                Flow::Return => {
                    same(self.model.md.methods[self.id].return_type)
                        && self.model.return_reg(self.id) == Some(r)
                }
                Flow::Call(pc) | Flow::Jump(pc) => {
                    let callee = &self.model.md.methods[self.model.unique(pc)?];
                    self.model
                        .abi_inputs(callee)
                        .any(|(reg, recv, ty)| !recv && reg == r && same(ty))
                }
                Flow::CallIndirect | Flow::JumpIndirect => {
                    let pc = op.ins.pc;
                    let method = *self.analysis.calls.get(&pc)?;
                    let raw = &self.model.md.methods[method];
                    let sig = self.analysis.specialized.get(&pc).map_or(raw, |v| &v.0);
                    // The branch register and hidden dispatch data cannot
                    // certify a parameter. Match a real ABI position only.
                    op.ins.operands.first().and_then(|v| reg(v)) != Some(r)
                        && !self.analysis.buffered_delegates.contains_key(&pc)
                        && crate::specialize::register_call(self.model, sig)
                        && self
                            .model
                            .abi_inputs(sig)
                            .any(|(reg, recv, ty)| !recv && reg == r && same(ty))
                }
                Flow::Next if op.ins.op == Op::Store => {
                    let (bytes, n) = crate::stack::layout(&op.ins)?;
                    let i = op
                        .ins
                        .operands
                        .iter()
                        .take(n)
                        .position(|x| reg(x) == Some(r))?;
                    if let crate::stack::Action::BoxInput(expected) =
                        self.stack.action(op.ins.pc, i)
                    {
                        // The proof of the stack store and the proof of the
                        // load must agree before the temporary stays unboxed.
                        expected == name
                            && snapshot(kind, r, Some((&op.ins.operands[i], bytes))) == Some(name)
                    } else {
                        matches!(self.analysis.access(self.model,op,i,bytes)?,crate::infer::Access::Member(_,f) if same(f.ty))
                    }
                }
                _ => match op.ins.mnemonic.as_str() {
                    "cbz" | "cbnz" => matches!(kind, 2 | 8..=11),
                    "tbz" | "tbnz" => {
                        kind == 2 && op.ins.operands.get(1).and_then(|s| imm(s)) == Some(0)
                    }
                    "and" | "orr" | "eor" if kind == 2 && self.managed_bool(id) => {
                        discrete::bit_reader(op) || self.boolean_branch(op)
                    }
                    "mvn" if kind == 2 && self.managed_bool(id) => {
                        accumulator::inversion(self.g, self.at + 1 + offset, id).is_some()
                    }
                    // The emitter uses the Boolean directly only when the
                    // entire NZCV live range selects EQ or NE.
                    "cmp" | "tst" if kind == 2 && self.managed_bool(id) => {
                        let [lhs, rhs] = op.ins.operands.as_slice() else {
                            return None;
                        };
                        lhs.starts_with('w')
                            && imm(rhs) == Some(i64::from(op.ins.mnemonic == "tst"))
                            && matches!(
                                self.common_test(self.at + 1 + offset, op.written(FLAGS)?),
                                Some(crate::arm64::Condition::Eq | crate::arm64::Condition::Ne)
                            )
                    }
                    "cmp" | "cmn" => matches!(kind, 8..=11),
                    "scvtf" | "ucvtf" => {
                        let signed = op.ins.mnemonic == "scvtf";
                        op.ins.operands.len() == 2
                            && op.ins.operands[0].starts_with(['s', 'd'])
                            && matches!(
                                (kind, signed, op.ins.operands[1].as_bytes().first()),
                                (8, true, Some(b'w'))
                                    | (9, false, Some(b'w'))
                                    | (10, true, Some(b'x'))
                                    | (11, false, Some(b'x'))
                            )
                    }
                    "fadd" | "fsub" | "fmul" | "fdiv" | "fneg" | "fabs" | "fsqrt" | "fcmp"
                    | "fcmpe" | "fcsel" | "fmin" | "fmax" | "fmadd" | "fmsub" => {
                        matches!(kind, 12 | 13)
                            && op.ins.operands.first()?.starts_with(if kind == 12 {
                                's'
                            } else {
                                'd'
                            })
                    }
                    _ => false,
                },
            };
            if !compatible {
                return None;
            }
            left -= 1;
            if left == 0 {
                return Some(name);
            }
        }
        (kind == 2 && self.managed_bool(id) && discrete::joined_reads(self.g, self.at, id, r, left))
            .then_some(name)
    }
}

// Array length is a managed property rather than a metadata field. Its
// width comes from the access plan, not the receiving register's name.
// In particular, loading raw bits into a SIMD lane does not make that
// lane an Int32, even if a conversion later consumes those bits.
impl Writer<'_> {
    pub(super) fn array_local(
        &self,
        s: &Step,
        n: usize,
        bytes: i64,
        r: Reg,
    ) -> Option<&'static str> {
        use crate::infer::Access;
        let operand = s.ins.operands.get(n)?.as_str();
        let kind = match self.analysis.access(self.model, s, n, bytes)? {
            Access::Length(_) => match bytes {
                4 => 8,
                8 => 10,
                _ => return None,
            },
            // Primitive arrays may have a registered element address but
            // no type-table index. Require a whole element in the right bank.
            Access::Index {
                base, member: None, ..
            } => {
                let addr = self.analysis.array_element_address(self.model, base)?;
                let t = self.model.native.type_at(addr)?;
                if t.by_ref
                    || !matches!(t.kind, 12 | 13)
                    || crate::layout::width(self.model, t) != Some(bytes)
                {
                    return None;
                }
                t.kind
            }
            _ => return None,
        };
        self.local_type(s, r, kind, Some((operand, bytes)))
    }
}
