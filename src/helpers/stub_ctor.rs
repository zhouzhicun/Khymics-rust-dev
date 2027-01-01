//! MethodInfo predicates and the ArgumentException factory used by
//! generated delegate constructors. Identify runtime operations, never a
//! particular managed target. An ELF export may share its VM getter with
//! unrelated types, so do not publish the individual getters as helpers.
use super::{
    BARRIER, Helper, Native,
    sites::{Body, Known, POP_LR, PUSH_LR, RET, Sites},
};
use object::{Object, ObjectSymbol, SymbolKind};
use std::collections::HashMap;

const STATIC: Helper = Helper::new("MethodIsStatic", 1, true);
const GENERIC: Helper = Helper::new("il2cpp_codegen_method_is_generic_instance_method", 1, true);
const INTERFACE: Helper = Helper::new("il2cpp_codegen_method_is_interface_method", 1, true);
const ARGUMENT: Helper = Helper::new("il2cpp_codegen_get_argument_exception", 2, true);

pub(super) fn candidate(a: u32, b: u32, c: u32) -> bool {
    matches!(
        (a, b, c),
        (PUSH_LR, _, 0x2a2003e8 | 0x39446008)
            | (0x39414c08, 0x12000508, 0x7100091f)
            | (0xa9be57fe, 0xa9014ff4, 0xaa0103f4)
    )
}

fn frame(n: &Native<'_>, pc: u64, max: usize) -> Option<Body> {
    let f = n.function_frame(pc)?;
    if f.start != pc || f.has_lsda() {
        return None;
    }
    let b = Body::read(n, pc, max)?;
    // Require the exact prologue and epilogue, including LR behavior.
    (b.pc == pc).then_some(b)
}

#[derive(Default)]
struct Layout {
    instance: Option<u64>,
    declaring_class: Option<u64>,
    generic_flags: bool,
}

impl Layout {
    fn read(n: &Native<'_>, file: &object::File<'_>) -> Self {
        let mut exports = HashMap::new();
        for sym in file.dynamic_symbols() {
            if sym.kind() != SymbolKind::Text || sym.is_undefined() || !sym.is_global() {
                continue;
            }
            let Ok(name) = sym.name() else {
                continue;
            };
            if !matches!(
                name,
                "il2cpp_method_is_instance"
                    | "il2cpp_method_get_class"
                    | "il2cpp_method_is_generic"
                    | "il2cpp_method_is_inflated"
                    | "il2cpp_method_get_param_count"
                    | "il2cpp_class_get_flags"
                    | "il2cpp_class_get_type"
                    | "il2cpp_type_get_type"
            ) {
                continue;
            }
            exports
                .entry(name)
                .and_modify(|v| *v = None)
                .or_insert(Some((sym.address(), sym.size())));
        }
        let getter = |name: &str, ops: &[u32]| -> Option<u64> {
            let (pc, len) = exports.get(name).copied()??;
            let b = frame(n, pc, 4)?;
            if b.ops.len() as u64 * 4 != len {
                return None;
            }
            let target = if b.ops.len() == 1 {
                frame(n, b.jump(n, 0)?, 4)?
            } else {
                b
            };
            (target.ops == ops).then_some(target.pc)
        };
        let instance = getter(
            "il2cpp_method_is_instance",
            &[0x39413008, 0x721c011f, 0x1a9f17e0, RET],
        );
        // Derive the declared class, flags and embedded byval_arg.type
        // displacements independently from their own exported accessors.
        let declaring_class = getter("il2cpp_method_get_class", &[0xf9401000, RET]).filter(|_| {
            getter("il2cpp_class_get_flags", &[0xb9411800, RET]).is_some()
                && getter("il2cpp_class_get_type", &[0x91008000, RET]).is_some()
                && getter("il2cpp_type_get_type", &[0x39402800, RET]).is_some()
        });
        let generic_flags = getter("il2cpp_method_is_generic", &[0x39414c08, 0x12000100, RET])
            .is_some()
            && getter("il2cpp_method_is_inflated", &[0x39414c08, 0x53010500, RET]).is_some()
            && getter("il2cpp_method_get_param_count", &[0x39414800, RET]).is_some();
        Self {
            instance,
            declaring_class,
            generic_flags,
        }
    }
}

fn predicate(ops: &[u32], layout: &Layout, call: Option<u64>) -> Option<Helper> {
    match ops {
        // Negate IsInstance(method). A true result says only "static".
        [PUSH_LR, _, 0x2a2003e8, 0x12000100, POP_LR, RET]
            if call.is_some() && call == layout.instance =>
        {
            Some(STATIC)
        }
        // is_inflated && !is_generic && genericMethod->context.method_inst.
        [
            0x39414c08,
            0x12000508,
            0x7100091f,
            0x540000c1,
            0xf9402008,
            0xf9400908,
            0xf100011f,
            0x1a9f07e0,
            RET,
            0x2a1f03e0,
            RET,
        ] if layout.generic_flags => Some(GENERIC),
        // GetClass(method)->flags has INTERFACE, or byval_arg.type is
        // VAR or MVAR. Preserve the parameter-type alternatives.
        [
            PUSH_LR,
            _,
            0x39446008,
            0x37280108,
            0x3940a808,
            0x71004d1f,
            0x1a9f17e9,
            0x7100791f,
            0x1a9f17e8,
            0x2a080120,
            0x14000002,
            0x52800020,
            POP_LR,
            RET,
        ] if call.is_some() && call == layout.declaring_class => Some(INTERFACE),
        _ => None,
    }
}

// Both char* arguments remain explicit. The factory returns an exception;
// any subsequent throw (and its control flow) belongs to the caller.
fn factory(
    b: &Body,
    load: impl Fn(u64, &[u8]) -> bool,
    leaf: impl Fn(usize) -> Option<Helper>,
) -> Option<Helper> {
    let [
        0xa9be57fe,
        0xa9014ff4,
        0xaa0103f4,
        0xaa0003f3,
        _,
        ns,
        name,
        add_ns,
        add_name,
        0xaa1403e3,
        _,
        0xaa0003f4,
        0xb40000f3,
        0xaa1303e0,
        0x91024295,
        _,
        0xaa0003e1,
        0xaa1503e0,
        _,
        0xaa1403e0,
        0xa9414ff4,
        0xa8c257fe,
        RET,
    ] = *b.ops
    else {
        return None;
    };
    let literal = |i: u64, p: u32, add: u32, r: u32| {
        if p & 0x9f00001f != 0x90000000 | r || add & 0xffc003ff != 0x91000000 | (33 * r) {
            return None;
        }
        super::page(b.pc.checked_add(4 * i)?, p)?.checked_add(u64::from(add >> 10 & 4095))
    };
    if !load(literal(5, ns, add_ns, 1)?, b"System\0")
        || !load(literal(6, name, add_name, 2)?, b"ArgumentException\0")
        || leaf(4)? != Helper::new("il2cpp_get_corlib", 0, true)
        || leaf(10)? != Helper::new("il2cpp_exception_from_name_msg", 4, true)
        || leaf(15)? != Helper::new("il2cpp_string_new", 1, true)
        || leaf(18)? != BARRIER
    {
        return None;
    }
    Some(ARGUMENT)
}

pub(super) fn collect(n: &Native<'_>, file: &object::File<'_>, sites: &Sites, known: &mut Known) {
    if sites.stub_ctor.is_empty() {
        return;
    }
    let layout = Layout::read(n, file);
    for &pc in &sites.stub_ctor {
        if known.contains_key(&pc) {
            continue;
        }
        let Some(b) = frame(n, pc, 23) else {
            continue;
        };
        let helper = predicate(&b.ops, &layout, b.call(n, 1)).or_else(|| {
            factory(
                &b,
                |addr, s| n.readonly(addr, s.len()) == Some(s),
                |i| known.get(&b.call(n, i)?).copied(),
            )
        });
        if let Some(h) = helper {
            known.insert(pc, h);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn predicates_need_complete_paths_and_independent_layout() {
        let layout = Layout {
            instance: Some(0x2000),
            declaring_class: Some(0x3000),
            generic_flags: true,
        };
        let check = |ops: &[u32], target, kind| {
            assert!(candidate(ops[0], ops[1], ops[2]));
            assert_eq!(predicate(ops, &layout, target), Some(kind));
            assert_eq!(predicate(ops, &Layout::default(), target), None);
            assert_eq!(predicate(&ops[..ops.len() - 1], &layout, target), None);
            if target.is_some() {
                assert_eq!(predicate(ops, &layout, None), None);
                assert_eq!(predicate(ops, &layout, Some(0x5000)), None);
            }
            for i in 0..ops.len() {
                if i == 1 && target.is_some() {
                    continue;
                } // caller provides resolved BL
                let mut wrong = ops.to_vec();
                wrong[i] ^= 1;
                assert_eq!(predicate(&wrong, &layout, target), None);
            }
        };
        check(
            &[PUSH_LR, 0x94000100, 0x2a2003e8, 0x12000100, POP_LR, RET],
            layout.instance,
            STATIC,
        );
        check(
            &[
                PUSH_LR, 0x94000100, 0x39446008, 0x37280108, 0x3940a808, 0x71004d1f, 0x1a9f17e9,
                0x7100791f, 0x1a9f17e8, 0x2a080120, 0x14000002, 0x52800020, POP_LR, RET,
            ],
            layout.declaring_class,
            INTERFACE,
        );
        check(
            &[
                0x39414c08, 0x12000508, 0x7100091f, 0x540000c1, 0xf9402008, 0xf9400908, 0xf100011f,
                0x1a9f07e0, RET, 0x2a1f03e0, RET,
            ],
            None,
            GENERIC,
        );
    }

    #[test]
    fn factory_requires_both_exact_names_and_the_conditional_parameter_write() {
        let b = Body {
            pc: 0x4180,
            ops: vec![
                0xa9be57fe, 0xa9014ff4, 0xaa0103f4, 0xaa0003f3, 0x94000001, 0x90000001, 0x90000002,
                0x91004021, 0x91008042, 0xaa1403e3, 0x94000002, 0xaa0003f4, 0xb40000f3, 0xaa1303e0,
                0x91024295, 0x94000003, 0xaa0003e1, 0xaa1503e0, 0x94000004, 0xaa1403e0, 0xa9414ff4,
                0xa8c257fe, RET,
            ],
        };
        let leaf = |i| match i {
            4 => Some(Helper::new("il2cpp_get_corlib", 0, true)),
            10 => Some(Helper::new("il2cpp_exception_from_name_msg", 4, true)),
            15 => Some(Helper::new("il2cpp_string_new", 1, true)),
            18 => Some(BARRIER),
            _ => None,
        };
        let literal = |address, text: &[u8]| match address {
            0x4010 => text == b"System\0",
            0x4020 => text == b"ArgumentException\0",
            _ => false,
        };
        assert_eq!(factory(&b, literal, leaf), Some(ARGUMENT));
        assert!(!ARGUMENT.noreturn() && ARGUMENT.returns && ARGUMENT.args == 2);
        for i in 0..b.ops.len() {
            if leaf(i).is_some() {
                assert_eq!(
                    factory(&b, literal, |j| if j == i { None } else { leaf(j) }),
                    None
                );
            } else {
                let mut ops = b.ops.clone();
                ops[i] ^= 1;
                assert_eq!(factory(&Body { pc: b.pc, ops }, literal, leaf), None);
            }
        }
        for address in [0x4010, 0x4020] {
            assert_eq!(
                factory(&b, |a, s| a != address && literal(a, s), leaf),
                None
            );
        }
    }
}
