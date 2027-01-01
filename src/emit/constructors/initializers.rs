//! Class export can express effects before the base call on the actual
//! field declarations. Keep the method body intact unless the complete
//! block consists of proven field values whose evaluation order can be preserved.
use super::*;

// Do not allow a general C# expression here. In particular an identifier
// or cast could capture a parameter, a temporary or another instance.
fn constant(kind: u8, value: &str) -> Option<String> {
    if crate::named::is_named(kind, value) {
        return Some(value.to_owned());
    }
    // Keep the exact payload (including non-canonical NaNs). Only admit
    // the emitter's fixed bit conversion on an unsigned hex literal.
    if kind == 13
        && let Some(hex) =
            value.strip_prefix("System.BitConverter.Int64BitsToDouble(unchecked((long)(0x")
    {
        let raw = hex.strip_suffix(")))")?;
        if raw.len() > 16 || !raw.bytes().all(|c| c.is_ascii_hexdigit()) {
            return None;
        }
        let bits = u64::from_str_radix(raw, 16).ok()?;
        return Some(format!(
            "global::System.BitConverter.Int64BitsToDouble(unchecked((long)0x{bits:x}UL))"
        ));
    }
    match kind {
        2 if matches!(value, "true" | "false") => Some(value.to_owned()),
        14 if value
            .strip_prefix('"')?
            .strip_suffix('"')?
            .bytes()
            .all(|c| c.is_ascii_alphanumeric() || b" _-.".contains(&c)) =>
        {
            Some(value.to_owned())
        }
        4..=11 => {
            let bits = 8u32 << ((kind - 4) / 2);
            let unsigned = kind & 1 == 1;
            let n = if let Some(hex) = value.strip_prefix("0x") {
                let raw = i128::from_str_radix(hex, 16).ok()?;
                if raw < 0 || raw >= (1i128 << bits) {
                    return None;
                }
                if !unsigned && raw >= 1i128 << (bits - 1) {
                    raw - (1i128 << bits)
                } else {
                    raw
                }
            } else {
                value.parse::<i128>().ok()?
            };
            let limit = 1i128 << (bits - u32::from(!unsigned));
            let lower = if unsigned { 0 } else { -limit };
            (lower..limit).contains(&n).then(|| {
                crate::named::integer(kind, n as i64).map_or_else(|| n.to_string(), String::from)
            })
        }
        12 if value
            .strip_suffix(['f', 'F'])?
            .parse::<f32>()
            .ok()?
            .is_finite() =>
        {
            Some(value.to_owned())
        }
        13 if value
            .strip_suffix(['d', 'D'])?
            .parse::<f64>()
            .ok()?
            .is_finite() =>
        {
            Some(value.to_owned())
        }
        _ => None,
    }
}

// The optimizer may group independent scalar stores out of declaration
// order. Never move a store across a reference initialization, allocation
// or literal resolution. Track physical overlap separately from ordinals.
#[derive(Default)]
struct StoreOrder {
    ranges: std::collections::BTreeMap<i64, i64>,
    last_effect: Option<u32>,
    highest: Option<u32>,
}

impl StoreOrder {
    fn record(&mut self, field: u32, start: i64, end: i64, scalar: bool) -> Option<()> {
        if start < 16
            || end <= start
            || self.last_effect.is_some_and(|i| field <= i)
            || !scalar && self.highest.is_some_and(|i| field <= i)
            || self
                .ranges
                .range(..end)
                .next_back()
                .is_some_and(|(_, &e)| start < e)
        {
            return None;
        }
        if !scalar {
            self.last_effect = Some(field);
        }
        self.highest = self.highest.max(Some(field));
        self.ranges.insert(start, end);
        Some(())
    }
}

// Keep declaration staging when the native jump bypassed a forwarding
// parent to reach the final RET. A direct RET alone is not a forwarder.
pub(super) fn has_empty_forwarder(m: &Model<'_>, child: u32, target: usize, addr: u64) -> bool {
    match empty_chain(m, target, addr) {
        None => false,
        Some(0) => inlined_parent(m, child, &m.md.methods[target], addr, true).is_some(),
        Some(_) => true,
    }
}

fn literal_argument(ty: &str, value: &str) -> Option<u32> {
    let arg = value
        .strip_prefix("new ")?
        .strip_prefix(ty)?
        .strip_prefix('(')?
        .strip_suffix(')')?;
    let n = if arg == "int.MaxValue" {
        i32::MAX as u32
    } else if let Some(hex) = arg.strip_prefix("0x") {
        if !hex.bytes().all(|c| c.is_ascii_hexdigit()) {
            return None;
        }
        u32::from_str_radix(hex, 16).ok()?
    } else {
        if !arg.bytes().all(|c| c.is_ascii_digit()) {
            return None;
        }
        arg.parse().ok()?
    };
    (n <= i32::MAX as u32).then_some(n)
}

impl Writer<'_> {
    // Reuse the already bound allocation expression, with no references
    // that could escape the constructor scope. Check against the actual
    // Int32 argument in SSA, not just the printed literal.
    pub(super) fn literal_allocation(
        &self,
        steps: &mut &[Step],
        allocated: Id,
        info: crate::native::TypeInfo,
        ty: &str,
        value: &str,
    ) -> Option<()> {
        let n = literal_argument(ty, value)?;
        let m = self.model;
        // Consume the block in store order. MethodInfo (X2) must be
        // established after allocation with no intervening clobber.
        let allocation = steps.iter().position(|s| s.written(0) == Some(allocated))?;
        let rest = &steps[allocation + 1..];
        let i = rest
            .iter()
            .position(|s| matches!(s.ins.flow, Flow::Call(_) | Flow::CallIndirect))?;
        let call = &rest[i];
        *steps = &rest[i + 1..];
        let Flow::Call(pc) = call.ins.flow else {
            return None;
        };
        if self.analysis.root(call.read(0)?) != allocated {
            return None;
        }
        let target = m.unique(pc)?;
        let context = rest[..i].iter().rev().find(|s| s.written(2).is_some())?;
        let f = if info.kind == 0x15 {
            let id = context.written(2)?;
            if !self.facts.fixed_specs.contains(&id) {
                return None;
            }
            self.closed_constructor(info, target, *self.facts.specs.get(&id)?)?
        } else {
            if info.kind != 0x12
                || !null_context((context.ins.word & !31) | 1)
                || m.addresses[target] != Some(pc)
            {
                return None;
            }
            m.md.methods.get(target)?
        };
        let [p] = f.parameters.as_slice() else {
            return None;
        };
        let t = m.info(p.type_index as u32)?;
        (instance(m, f)
            && f.flags & 7 == 6
            && info.definition == Some(f.declaring_type)
            && !t.by_ref
            && t.kind == 8
            && self.constants.bits(call.read(1)?)? == u128::from(n))
        .then_some(())
    }

    pub(in crate::emit) fn pre_base_initializers(&self, codes: &[Code]) -> Option<Initializers> {
        let m = self.model;
        let ctor = m.md.methods.get(self.id)?;
        if !instance(m, ctor)
            || !ctor.parameters.is_empty()
            || self.opaque != 0
            || self.calls != 0
            || self.g.steps.len() > 1024
            || self.g.steps.iter().any(|s| s.ins.mnemonic == ".word")
        {
            return None;
        }
        let code = match codes {
            [body] => body,
            [head, _, body]
                if head.metadata_guard
                    && head.body.len() == 1
                    && self.g.blocks[2].preds.len() == 2 =>
            {
                body
            }
            _ => return None,
        };
        let [(addr, tail)] = code.external.as_slice() else {
            return None;
        };
        let last = self.g.steps.last()?;
        let target_id = m.unique(*addr)?;
        // Prefer verified field declarations even when a parent's
        // entire forwarding chain has already been reduced to RET.
        if !(tail == "Native.Constructor(this); return;"
            || tail == "return;" && has_empty_forwarder(m, ctor.declaring_type, target_id, *addr))
            || last.ins.flow != Flow::Jump(*addr)
            || last.read(0).map(|v| self.analysis.root(v)) != Some(0)
            || code.exit.is_some()
            || code.condition.is_some()
            || code.switch.is_some()
        {
            return None;
        }
        let target = m.md.methods.get(target_id)?;
        if !target.parameters.is_empty() {
            return None;
        }
        // The same hidden argument must reach the branch on every path.
        let block = self.g.blocks.last()?;
        let x1 = self.g.steps[block.ops.start..block.ops.end - 1]
            .iter()
            .rev()
            .find(|s| s.written(1).is_some())?;
        if null_context(x1.ins.word) {
            direct_base(m, ctor.declaring_type, target)
                .or_else(|| inlined_parent(m, ctor.declaring_type, target, *addr, false))?;
        } else {
            // A generic constructor may be shared by unrelated classes.
            // Match both its method and the full closed parent arguments.
            let id = x1.written(1)?;
            if !self.facts.fixed_specs.contains(&id) || self.g.uses[id as usize] != 0 {
                return None;
            }
            self.closed_parent(ctor.declaring_type, *addr, *self.facts.specs.get(&id)?)?;
        }

        let ty = m.typedef(ctor.declaring_type);
        if ty.generic_container >= 0
            || ty.flags & 0x18 == 0x10
            || ty.field_count == 0
            || ty.field_count > 4096
        {
            return None;
        }
        let mut names = std::collections::HashMap::new();
        for n in 0..ty.field_count {
            let f = m.md.fields.get(ty.field_start.checked_add(n)? as usize)?;
            if names.insert(ident(&f.name), (n, f)).is_some() {
                return None;
            }
        }
        // Walk native stores independently from the member names. A
        // shadowed field must never match a different declaration. One
        // wide store may cover multiple fields, but no holes or overlap.
        let mut stores = self.g.steps[block.ops.clone()].iter().filter(|s| {
            s.ins.op == Op::Store && s.ins.memory.as_ref().is_none_or(|mem| mem.base != "sp")
        });
        let mut steps = &self.g.steps[block.ops.clone()];
        let mut remaining = 0;
        let mut values = Initializers::new();
        let mut declarations = self.decls.lines();
        let mut lines = code.body.iter();
        let mut order = StoreOrder::default();
        let mut end = 16i64;
        let mut record = |name: &str, value: &str, allocated: Option<Id>| {
            let &(n, f) = names.get(name)?;
            let info = m.info(f.type_index as u32)?;
            if info.by_ref || info.attributes & 0x50 != 0 || values.contains_key(&n) {
                return None;
            }
            let offset = m.native.field_offset(ctor.declaring_type, n)? as i64;
            if remaining == 0 {
                let store = stores.next()?;
                let (width, count) = crate::stack::layout(&store.ins)?;
                remaining = width.checked_mul(count as i64)?;
                if self.analysis.receiver_offset(store)? != offset {
                    return None;
                }
            } else if offset != end {
                return None;
            }
            let width = crate::layout::width(m, info)?;
            if width <= 0 || width > remaining {
                return None;
            }
            remaining -= width;
            end = offset.checked_add(width)?;
            order.record(
                n,
                offset,
                end,
                allocated.is_none() && matches!(info.kind, 2 | 4..=13),
            )?;
            let text = if let Some(id) = allocated {
                let actual = m.info(self.analysis.ty(id)? as u32)?;
                if !crate::infer::reference(m, actual)
                    || actual.kind != info.kind
                    || actual.data != info.data
                {
                    return None;
                }
                let ty = self.construction_name(f.type_index);
                if self.constructed.contains(&id)
                    && (value == format!("new {ty}()")
                        || self
                            .literal_allocation(&mut steps, id, actual, &ty, value)
                            .is_some())
                {
                    value.to_owned()
                } else {
                    let element = ty.strip_suffix("[]")?;
                    let (base, ranks) = crate::emit::arrays::allocation_parts(element);
                    let count = value
                        .strip_suffix(ranks)?
                        .strip_prefix(&format!("new {base}[(uint)("))?
                        .strip_suffix(")]")?
                        .parse::<u32>()
                        .ok()?;
                    format!("new {base}[{count}]{ranks}")
                }
            } else {
                constant(info.kind, value)?
            };
            if text.contains("Native.") {
                return None;
            }
            values.insert(n, text);
            Some(())
        };
        while let Some(statement) = lines.next() {
            let (lhs, rhs) = statement.strip_suffix(';')?.split_once(" = ")?;
            if let Some(member) = lhs.strip_prefix("this.") {
                record(member, rhs, None)?;
            } else if let Some(tuple) = lhs.strip_prefix('(') {
                let mut right = rhs.strip_prefix('(')?.strip_suffix(')')?.split(", ");
                for member in tuple.strip_suffix(')')?.split(", ") {
                    record(member.strip_prefix("this.")?, right.next()?, None)?;
                }
                if right.next().is_some() {
                    return None;
                }
            } else {
                // Accept only a single freshly constructed reference used
                // immediately by its own store, never a parameter or alias.
                let id = lhs.strip_prefix("__x0_")?.parse::<Id>().ok()?;
                if self.values.get(id as usize)? != lhs {
                    return None;
                }
                let declared = declarations
                    .next()?
                    .trim()
                    .strip_suffix(&format!(" {lhs};"))?;
                if declared != "dynamic"
                    && declared != self.result_name(m.info(self.analysis.ty(id)? as u32)?)?
                {
                    return None;
                }
                let (store, local) = lines.next()?.strip_suffix(';')?.split_once(" = ")?;
                if local != lhs {
                    return None;
                }
                record(store.strip_prefix("this.")?, rhs, Some(id))?;
            }
        }
        (!values.is_empty()
            && remaining == 0
            && stores.next().is_none()
            && declarations.next().is_none())
        .then_some(values)
    }
}

#[cfg(test)]
mod tests {
    use super::{StoreOrder, constant, literal_argument};

    #[test]
    fn staged_allocations_require_one_closed_int32_literal() {
        assert_eq!(literal_argument("A<int>", "new A<int>(14)"), Some(14));
        assert_eq!(literal_argument("A", "new A(0x100)"), Some(256));
        for bad in [
            "new A(0x80000000)",
            "new A(-1)",
            "new A(+1)",
            "new A(0x+1)",
            "new A(arg)",
            "new A(1,2)",
            "new B(1)",
            "new A(1) + f(2)",
        ] {
            assert_eq!(literal_argument("A", bad), None);
        }
    }
    #[test]
    fn staged_conversions_preserve_float_bits_without_capturing_any_locals() {
        let make =
            |s: &str| format!("System.BitConverter.Int64BitsToDouble(unchecked((long)(0x{s})))");
        assert_eq!(
            constant(13, &make("fff8123456789abc")).unwrap(),
            "global::System.BitConverter.Int64BitsToDouble(unchecked((long)0xfff8123456789abcUL))"
        );
        assert!(constant(12, &make("0")).is_none());
        for bad in ["+1", "11111111111111111", "1 + x", "2) + f(3", ""] {
            assert!(constant(13, &make(bad)).is_none());
        }
    }

    #[test]
    fn reordered_scalars_cannot_cross_effects_or_overlap() {
        let mut order = StoreOrder::default();
        assert!(order.record(1, 20, 24, true).is_some());
        assert!(order.record(0, 16, 20, false).is_none());
        assert!(order.record(0, 16, 20, true).is_some());
        assert!(order.record(3, 24, 32, false).is_some());
        assert!(order.record(2, 32, 36, true).is_none());
        assert!(order.record(6, 40, 44, true).is_some());
        assert!(order.record(5, 36, 42, true).is_none());
        assert!(order.record(5, 42, 46, true).is_none());
        assert!(order.record(5, 36, 40, true).is_some());
        assert!(order.record(4, 32, 36, true).is_some());
        assert!(order.record(7, 44, 48, false).is_some());
    }

    #[test]
    fn initializer_constants_are_width_checked_and_cannot_capture_locals() {
        assert_eq!(
            constant(12, "float.MinValue").as_deref(),
            Some("float.MinValue")
        );
        assert_eq!(
            constant(13, "double.Epsilon").as_deref(),
            Some("double.Epsilon")
        );
        assert_eq!(constant(13, "float.MaxValue"), None);
        assert_eq!(constant(12, "float.MinValue + a"), None);
        assert_eq!(constant(8, "0xffffffff").as_deref(), Some("-1"));
        assert_eq!(constant(9, "0xffffffff").as_deref(), Some("uint.MaxValue"));
        assert_eq!(constant(14, "\"en\"").as_deref(), Some("\"en\""));
        for (kind, value) in [
            (8, "0x100000000"),
            (8, "2147483648"),
            (5, "-1"),
            (2, "1"),
            (14, "\"a\" + local + \"b\""),
            (12, "NaNF"),
            (13, "1e999D"),
            (8, "x"),
        ] {
            assert!(constant(kind, value).is_none(), "{value}");
        }
    }
}
