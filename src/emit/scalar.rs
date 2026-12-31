//! Distinguish the physical word width used by the CPU from the declared
//! C# type. In particular, dynamic operators are not ordinary integer casts.
use super::*;

// For these operations an explicit S or D source reads a floating-point
// scalar. An indexed V source in the same instruction remains a vector.
pub(super) fn float_inputs(op: &str) -> bool {
    matches!(
        op,
        "fadd"
            | "fsub"
            | "fmul"
            | "fdiv"
            | "fneg"
            | "fabs"
            | "fabd"
            | "fnmul"
            | "fmadd"
            | "fmsub"
            | "fnmadd"
            | "fnmsub"
            | "fsqrt"
            | "fcsel"
            | "fmin"
            | "fmax"
            | "fminnm"
            | "fmaxnm"
            | "fcmp"
            | "fcmpe"
            | "fccmp"
            | "fccmpe"
    )
}

/// A MOVI describes bits, not an FP type. Only propagate a scalar demand
/// when every reader agrees about its width. A mixed-width read, an
/// unaccounted vector consumer or an unresolved phi cycle keeps the vector.
pub(super) fn scalar_views(
    g: &Graph,
    m: &Model<'_>,
    method: usize,
) -> std::collections::HashMap<Id, u8> {
    use std::collections::HashMap;
    let shape = |ty: i32| {
        let t = m.info(ty as u32)?;
        if t.by_ref {
            return None;
        }
        match t.kind {
            12 => Some((32, 1)),
            13 => Some((64, 1)),
            _ => m.hfa(ty),
        }
    };
    let ret = shape(m.md.methods[method].return_type);
    let mut pending = Vec::new();
    let mut copies = HashMap::new();
    for step in &g.steps {
        let observe = |start: Reg, (bits, n): (u8, u8), todo: &mut Vec<(Id, u8)>| {
            for r in start..start + n {
                if let Some(id) = step.read(r) {
                    todo.push((id, bits));
                }
            }
        };
        if step.ins.flow == Flow::Return {
            if let Some(fp) = ret {
                observe(V0, fp, &mut pending);
            }
        } else if let Flow::Call(addr) | Flow::Jump(addr) = step.ins.flow {
            if step.inputs.iter().any(|&(r, _)| (V0..V0 + 8).contains(&r))
                && !g.index.contains_key(&addr)
                && !m.helpers.contains_key(&addr)
                && let Some(id) = m.unique(addr)
                && m.outgoing_stack(addr) == Some(0)
            {
                let sig = &m.md.methods[id];
                m.layout(sig, |i, r| {
                    if (V0..V0 + 8).contains(&r)
                        && let Some(fp) = shape(sig.parameters[i].type_index)
                    {
                        observe(r, fp, &mut pending);
                    }
                });
            }
        } else if step.ins.mnemonic == "fmov" {
            // A same-width scalar FMOV propagates an observed scalar use.
            // A copy with any wider, narrower or vector reader does not.
            let [dst, src] = step.ins.operands.as_slice() else {
                continue;
            };
            let bits = match (dst.as_bytes().first(), src.as_bytes().first()) {
                (Some(b's'), Some(b's')) => 32,
                (Some(b'd'), Some(b'd')) => 64,
                _ => continue,
            };
            if let Some(out) = reg(dst).and_then(|r| step.written(r))
                && let Some(input) = reg(src).and_then(|r| step.read(r))
            {
                copies.insert(out, (input, bits));
            }
        } else if matches!(
            step.ins.mnemonic.as_str(),
            "fcvt"
                | "frintn"
                | "frinta"
                | "frintm"
                | "frintp"
                | "frintz"
                | "fcvtns"
                | "fcvtnu"
                | "fcvtas"
                | "fcvtau"
                | "fcvtms"
                | "fcvtmu"
                | "fcvtps"
                | "fcvtpu"
                | "fcvtzs"
                | "fcvtzu"
        ) {
            let Some(src) = step.ins.operands.get(1) else {
                continue;
            };
            let Some(dst) = step.ins.operands.first() else {
                continue;
            };
            let fp = step.ins.mnemonic == "fcvt" || step.ins.mnemonic.starts_with("frint");
            if (fp && !dst.starts_with(['s', 'd'])) || (!fp && !dst.starts_with(['w', 'x'])) {
                continue;
            }
            let bits = match src.as_bytes().first() {
                Some(b's') => 32,
                Some(b'd') => 64,
                _ => continue,
            };
            if let Some(input) = reg(src).and_then(|r| step.read(r)) {
                pending.push((input, bits));
            }
        } else if float_inputs(&step.ins.mnemonic) {
            let Some(dst) = step.ins.operands.first() else {
                continue;
            };
            let bits = match dst.as_bytes().first() {
                Some(b's') => 32,
                Some(b'd') => 64,
                _ => continue,
            };
            for &(src, v) in &step.inputs {
                // A scalar FMUL may still address an arbitrary lane of
                // another vector. Check each actual source occurrence.
                if (V0..V0 + 32).contains(&src)
                    && step.ins.operands.iter().all(|op| {
                        reg(op) != Some(src) || op.starts_with(if bits == 32 { 's' } else { 'd' })
                    })
                {
                    pending.push((v, bits));
                }
            }
        }
    }
    let mut widths = HashMap::new();
    if pending.is_empty() {
        return widths;
    }
    let joins: HashMap<_, _> = g
        .blocks
        .iter()
        .flat_map(|b| &b.phis)
        .filter(|p| (V0..V0 + 32).contains(&p.reg))
        .map(|p| (p.id, p))
        .collect();
    // Count recognized uses before propagating a width. An unaccounted
    // use conflicts with both widths. On a phi backedge, propagate each
    // bit at most once instead of waiting for a vote from the cycle.
    const CONFLICT: u8 = 32 | 64;
    let mut seen = HashMap::<Id, u32>::new();
    for &(id, _) in &pending {
        *seen.entry(id).or_default() += 1;
    }
    for (&out, &(input, _)) in &copies {
        seen.entry(out).or_default();
        *seen.entry(input).or_default() += 1;
    }
    for (&out, phi) in &joins {
        seen.entry(out).or_default();
        for &(_, arg) in &phi.args {
            *seen.entry(arg).or_default() += 1;
        }
    }
    for (id, count) in seen {
        if count == 0 || count != g.uses[id as usize] {
            pending.push((id, CONFLICT));
        }
    }
    while let Some((id, width)) = pending.pop() {
        let mask = widths.entry(id).or_insert(0u8);
        if *mask & width == width {
            continue;
        }
        *mask |= width;
        if let Some(&(input, bits)) = copies.get(&id) {
            pending.push((input, if bits == width { width } else { CONFLICT }));
        }
        if let Some(phi) = joins.get(&id) {
            pending.extend(phi.args.iter().map(|&(_, src)| (src, width)));
        }
    }
    widths.retain(|_, mask| matches!(*mask, 32 | 64));
    widths
}

/// Use the scalar operation at the physical operand width. Number forms
/// select the numeric operand for a quiet NaN, unlike ordinary Min/Max.
/// The pseudocode models numeric results, not FPCR or exception flags.
pub(super) fn extrema(ins: &crate::arm64::Instruction, a: &str, b: &str) -> Option<String> {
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
    Some(format!("{ty}.{op}(({ty})({a}), ({ty})({b}))"))
}

/// Only scalar S/D instructions with an explicit rounding rule. Fixed-point
/// scales, FPCR-selected modes and vector lane conversions are distinct.
/// ConvertToInteger saturates at the destination width and maps NaN to zero.
pub(super) fn rounding(ins: &crate::arm64::Instruction, value: &str) -> Option<String> {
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
        "frintn" | "fcvtns" | "fcvtnu" => format!("{fp}.Round({v})"),
        "frinta" | "fcvtas" | "fcvtau" => {
            format!("{fp}.Round({v}, System.MidpointRounding.AwayFromZero)")
        }
        "frintm" | "fcvtms" | "fcvtmu" => format!("{fp}.Floor({v})"),
        "frintp" | "fcvtps" | "fcvtpu" => format!("{fp}.Ceiling({v})"),
        "frintz" => format!("{fp}.Truncate({v})"),
        "fcvtzs" | "fcvtzu" => v,
        _ => return None,
    };
    Some(match integer {
        Some(ty) => format!("{fp}.ConvertToInteger<{ty}>({rounded})"),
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

pub(super) fn logical_right(value: &str, count: &str, wide: bool) -> String {
    let ty = if wide { "ulong" } else { "uint" };
    // C# masks shift counts by the width of the left operand. Variable
    // counts must have type int even when the count register is 64 bits.
    let count = if imm(count).is_some() {
        count.to_string()
    } else {
        format!("unchecked((int)({count}))")
    };
    format!("(unchecked(({ty})({value})) >> {count})")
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
        let name = model.ty(ty);
        if name != "nint" && !name.is_empty() {
            return Some(format!("({name})null"));
        }
    }
    if number == 0 && crate::layout::single_gpr_fields(model, t).is_some() {
        return Some(format!("default({})", model.ty(ty)));
    }
    let backing = crate::infer::enum_storage(model, ty)?;
    let kind = model.info(backing as u32)?.kind;
    Some(integer_argument(&model.ty(ty), value, number, kind))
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

impl Writer<'_> {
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

    // Keep the physical integer for arbitrary users. A proven Boolean
    // consumer may reuse its predicate, or test the saved word if assign()
    // has already materialized it. Never expand a saved expression twice.
    pub(super) fn assign_bit(&mut self, s: &Step, r: Reg, dst: Id, expr: String, c: &mut Code) {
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
            Some(format!("({})({v})", self.model.ty(p.type_index)))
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
    use crate::input::Inputs;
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
        assert_eq!(lit(4, "0").as_deref(), Some("default(Wrapper)"));
        assert!(lit(4, "1").is_none());
        for (t, v) in [(0, "2"), (1, "1"), (2, "0"), (3, "0"), (0, "arg")] {
            assert_eq!(lit(t, v), None);
        }
    }
}
