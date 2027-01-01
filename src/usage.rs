//! Follow address-producing SSA values into IL2CPP usage slots. A relocated
//! pointer, the address of a slot and the value loaded from it are distinct.
use crate::{
    arm64::Flow,
    graph::{Graph, Id, Reg, Step, reg},
    model::Model,
};
use std::collections::{HashMap, HashSet};

pub(crate) mod defaults;

pub(crate) fn unpack(word: u64, version: u32) -> Option<(u32, u32)> {
    let token = u32::try_from(word).ok()?;
    if version < 27 || token & 1 == 0 {
        return None;
    }
    let tag = token >> 29;
    if tag == 0 {
        return None;
    }
    Some((
        if version >= 108 && tag >= 2 {
            tag + 1
        } else {
            tag
        },
        (token & 0x1ffffffe) >> 1,
    ))
}

fn usage(model: &Model<'_>, va: u64) -> Option<(u32, u32, String)> {
    if !model.native.writable_slot(va) {
        return None;
    }
    let (kind, index) = unpack(model.native.pointer(va)?, model.md.version)?;
    let id = index as usize;
    let text = match kind {
        1 | 2 if index < model.native.type_count() => {
            let t = model.source_type(index as i32);
            Some(if kind == 1 {
                format!("Native.TypeInfo(typeof({t}))")
            } else {
                format!("typeof({t})")
            })
        }
        3 | 6 => {
            let method = if kind == 3 {
                id
            } else {
                model.native.method_spec(index)? as usize
            };
            model.md.methods.get(method)?;
            let name = serde_json::to_string(&model.label(method)).ok()?;
            Some(if kind == 3 {
                format!("Native.Method({method}, {name})")
            } else {
                format!("Native.GenericMethod({index}, {name})")
            })
        }
        4 | 7 if id < model.md.field_ref_count() => Some(format!(
            "Native.{}({index})",
            if kind == 4 { "FieldRef" } else { "FieldData" }
        )),
        5 => {
            let text = model.md.literal(index)?;
            Some(if text.len() > 256 {
                format!("Native.StringLiteral({index})")
            } else {
                serde_json::to_string(text).ok()?
            })
        }
        _ => None,
    }?;
    Some((kind, index, text))
}

#[derive(Default)]
pub(crate) struct Facts {
    pub default_classes: Vec<(Id, Option<Id>, &'static str)>,
    // labels consumed by the emitter, keyed by the exact definition
    pub slots: HashMap<Id, String>,
    // A slot address fetched via a fixed, read-only relocation. The
    // metadata *in* the slot remains mutable and is never implied here.
    pub fixed_slot_addresses: HashSet<Id>,
    // Dereferenced Il2CppType* tokens only. Slot addresses and class pointers differ.
    pub type_handles: HashSet<Id>,
    // String publication is keyed by the slot VA, never by text equality.
    // Values loaded from string slots. A slot address itself is not a string.
    pub literal_values: HashSet<Id>,
    pub literal_slots: HashMap<Id, u64>,
    pub selected_strings: HashSet<Id>,
    pub derefs: HashMap<Id, String>,
    // Uninterpreted register bits for coalesced stores. A single D load
    // can contain two floats, or even a non-finite double hiding two ints.
    pub literals: crate::fold::Constants,
    // Indexed data accesses still need an independent proof of the
    // subscript domain and the actual read-only extent in the image.
    pub indexed_data: HashMap<Id, u64>,
    pub classes: HashMap<Id, i32>,
    // The address of the TypeInfo slot is fixed, not its runtime contents.
    pub class_slots: HashMap<Id, u64>,
    // A resolver has a call effect in addition to its typed result.
    // Keep these separate from removable TypeInfo loads.
    pub resolved_classes: HashMap<Id, i32>,
    // Unlike a MethodSpec this denotes one concrete MethodDef.
    pub resolved_methods: HashMap<Id, usize>,
    // TypeInfo read through a proven loop-carried metadata slot.
    pub joined_classes: HashMap<Id, i32>,
    pub methods: HashMap<Id, usize>,
    // Exact MethodDef usages, reached directly or via an immutable GOT entry.
    pub fixed_methods: HashSet<Id>,
    pub specs: HashMap<Id, u32>,
    pub fixed_specs: HashSet<Id>,
    // Addresses of MethodSpec slots, not loaded method pointers.
    pub spec_slots: HashMap<Id, u64>,
    pub fixed_fields: HashMap<Id, u32>,
    pub init: HashSet<u64>,
}
fn input(s: &Step, n: usize) -> Option<Id> {
    s.read(reg(s.ins.operands.get(n)?)?)
}
// A mutable slot may suggest a metadata pointer, but does not prove a
// constant load address. Keep that distinction through all address arithmetic.
#[derive(Clone, Copy)]
struct Address {
    va: u64,
    fixed: bool,
    via_relro: bool,
}

// The ids are assigned by the SSA renamer. Keep one small index per id,
// not a full Address for every unused call clobber. A definition can be
// recorded at most once. Large methods keep the sparse representation.
enum Addresses {
    Indexed {
        slots: Vec<u16>,
        facts: Vec<Address>,
    },
    Sparse(HashMap<Id, Address>),
}

impl Addresses {
    fn new(count: usize) -> Self {
        if count <= u16::MAX as usize {
            Self::Indexed {
                slots: vec![u16::MAX; count],
                facts: Vec::new(),
            }
        } else {
            Self::Sparse(HashMap::new())
        }
    }
    fn get(&self, id: &Id) -> Option<&Address> {
        match self {
            Self::Indexed { slots, facts } => facts.get(slots[*id as usize] as usize),
            Self::Sparse(map) => map.get(id),
        }
    }
    fn insert(&mut self, id: Id, value: Address) {
        match self {
            Self::Indexed { slots, facts } => {
                let index = &mut slots[id as usize];
                debug_assert_eq!(*index, u16::MAX);
                *index = facts.len() as u16;
                facts.push(value);
            }
            Self::Sparse(map) => {
                map.insert(id, value);
            }
        }
    }
}

fn address(s: &Step, values: &Addresses, model: &Model<'_>) -> Option<(Reg, Address)> {
    let i = &s.ins;
    let dst = i.operands.first()?;
    if !dst.starts_with('x') {
        return None;
    }
    let r = reg(dst)?;
    let v = match i.mnemonic.as_str() {
        "adr" | "adrp" => Address {
            va: u64::from_str_radix(i.operands.get(1)?.strip_prefix("#0x")?, 16).ok()?,
            fixed: true,
            via_relro: false,
        },
        "mov" => *values.get(&input(s, 1)?)?,
        "add" | "sub" if i.word & 0x1f000000 == 0x11000000 => {
            let delta =
                u64::from((i.word >> 10) & 0xfff) << if i.word & (1 << 22) != 0 { 12 } else { 0 };
            let a = *values.get(&input(s, 1)?)?;
            let va = if i.mnemonic == "add" {
                a.va.checked_add(delta)?
            } else {
                a.va.checked_sub(delta)?
            };
            Address { va, ..a }
        }
        "ldr" | "ldur" => {
            let m = i.memory.as_ref()?;
            if m.index.is_some() || m.writeback {
                return None;
            }
            let base = s.read(reg(&m.base)?)?;
            let base = values.get(&base)?;
            let slot = base.va.checked_add_signed(m.offset)?;
            let pointer = model.native.pointer(slot)?;
            if !model.native.writable_slot(pointer)
                && !(model.defaults.as_ref().is_some_and(|t| t.base == pointer)
                    && i.word & 0xffc0_0000 == 0xf940_0000
                    && base.fixed
                    && model.native.fixed_pointer(slot))
            {
                return None;
            }
            Address {
                va: pointer,
                fixed: false,
                via_relro: base.fixed && model.native.fixed_pointer(slot),
            }
        }
        _ => return None,
    };
    Some((r, v))
}

fn literal_bits(native: &crate::native::Native<'_>, va: u64, dst: &str) -> Option<u128> {
    let count = match dst.as_bytes().first()? {
        b's' => 4,
        b'd' => 8,
        b'q' => 16,
        _ => return None,
    };
    let mut bytes = [0; 16];
    bytes[..count].copy_from_slice(native.readonly(va, count)?);
    Some(u128::from_le_bytes(bytes))
}

// Scalar presentation is separate from the exact register contents.
fn float_literal(bits: u128, dst: &str) -> Option<String> {
    let width = crate::arm64::register_bits(dst)?;
    crate::fold::Constants::float_literal(bits, i64::from(width) / 8)
}

// The compiler can hoist a metadata slot address above a loop and carry it
// through several phi nodes. Check all external inputs, including backedges.
// A cycle on its own proves nothing. Callers supply the fact to compare
// (for example, the address of a slot, never just a rendered type name).
pub(crate) fn joined_value<T: Copy + Eq>(
    root: Id,
    phis: &HashMap<Id, &crate::graph::Phi>,
    normalize: impl Fn(Id) -> Id,
    input_value: impl Fn(Id) -> Option<T>,
) -> Option<T> {
    let mut pending = vec![root];
    let mut visited = HashSet::new();
    let mut common = None;
    let mut users = HashMap::<Id, Vec<Id>>::new();
    let mut anchored = Vec::new();
    let mut budget = 512usize;
    while let Some(id) = pending.pop() {
        if !visited.insert(id) {
            continue;
        }
        let phi = phis.get(&id)?;
        budget = budget.checked_sub(phi.args.len())?;
        for &(_, input) in &phi.args {
            let input = normalize(input);
            if phis.contains_key(&input) {
                users.entry(input).or_default().push(id);
                pending.push(input);
            } else {
                let fact = input_value(input)?;
                if common.is_some_and(|v| v != fact) {
                    return None;
                }
                common = Some(fact);
                anchored.push(id);
            }
        }
    }
    // A separate ungrounded cycle must not borrow a sibling's evidence.
    while let Some(id) = anchored.pop() {
        if visited.remove(&id)
            && let Some(mut next) = users.remove(&id)
        {
            anchored.append(&mut next);
        }
    }
    if visited.is_empty() { common } else { None }
}

// Keep the actual loads visible. Use the extra evidence for interface lookup
// and allocation results independently of removable class loads.
fn joined_classes(g: &Graph, model: &Model<'_>, values: &Addresses, f: &mut Facts) {
    let lookup = |s: &Step| {
        let Flow::Call(pc) = s.ins.flow else {
            return false;
        };
        model.helpers.get(&pc).is_some_and(|h| {
            h.returns
                && matches!(
                    (h.name, h.args),
                    ("il2cpp_codegen_get_interface_invoke_data", 3) | ("il2cpp_object_new", 1)
                )
        })
    };
    if f.slots.is_empty()
        || !g.blocks.iter().any(|b| !b.phis.is_empty())
        || !g.steps.iter().any(lookup)
    {
        return;
    }
    let phis: HashMap<_, _> = g
        .blocks
        .iter()
        .flat_map(|b| &b.phis)
        .filter(|p| p.reg < 31)
        .map(|p| (p.id, p))
        .collect();
    // A loop latch may save a slot in a different callee-saved X
    // register. Follow only exact 64-bit MOV aliases, never W writes.
    let mut copies = HashMap::new();
    for step in &g.steps {
        let word = step.ins.word;
        if word & 0xffe0_ffe0 == 0xaa00_03e0
            && let Some(src) = step.read(((word >> 16) & 31) as u8)
            && let Some(dst) = step.written((word & 31) as u8)
        {
            copies.insert(dst, copies.get(&src).copied().unwrap_or(src));
        }
    }
    let canonical = |id| copies.get(&id).copied().unwrap_or(id);
    let mut slots = HashMap::new();
    for s in &g.steps {
        if matches!(s.ins.mnemonic.as_str(), "ldr" | "ldur")
            && let Some(mem) = s.ins.memory.as_ref()
            && !mem.writeback
            && !mem.post_index
            && mem.index.is_none()
            && mem.offset == 0
            && let Some(src) = reg(&mem.base).and_then(|r| s.read(r))
            && let src = canonical(src)
            && phis.contains_key(&src)
            && let Some(dst) = s
                .ins
                .operands
                .first()
                .filter(|t| t.starts_with('x'))
                .and_then(|t| reg(t))
                .and_then(|r| s.written(r))
            && let Some(slot) = *slots.entry(src).or_insert_with(|| {
                joined_value(src, &phis, canonical, |id| {
                    f.slots.get(&id)?;
                    let va = values.get(&id)?;
                    (va.fixed || va.via_relro).then_some(va.va)
                })
            })
            && let Some((1, ty)) = model
                .native
                .pointer(slot)
                .and_then(|v| unpack(v, model.md.version))
        {
            f.joined_classes.insert(dst, ty as i32);
        }
    }
}

pub(crate) fn analyze(g: &Graph, model: &Model<'_>) -> Facts {
    let mut f = Facts::default();
    // Every slot is rooted in ADR/ADRP. Do not skip any earlier calls
    // when a root exists: they can conflict with an initializer candidate.
    if !g
        .steps
        .iter()
        .any(|s| s.ins.op == crate::arm64::Op::Address)
    {
        return f;
    }
    let mut values = Addresses::new(g.uses.len());
    let mut evidence: HashMap<u64, HashSet<u64>> = HashMap::new();
    let mut conflicts = HashSet::new();
    for s in &g.steps {
        if let Flow::Call(t) = s.ins.flow
            && !model.address_map.contains_key(&t)
            && model.unique(t).is_none()
        {
            if let Some(id) = s.read(0)
                && f.slots.contains_key(&id)
            {
                let slot = *values.get(&id).expect("known slot address");
                evidence.entry(t).or_default().insert(slot.va);
                if (slot.fixed || slot.via_relro)
                    && let Some(out) = s.written(0)
                    && model.helpers.get(&t).is_some_and(|h| {
                        h.returns
                            && h.args == 1
                            && matches!(
                                h.name,
                                "il2cpp_codegen_initialize_runtime_metadata_inline"
                                    | "il2cpp_codegen_initialize_runtime_metadata"
                            )
                    })
                    && let Some((tag, index)) = model
                        .native
                        .pointer(slot.va)
                        .and_then(|w| unpack(w, model.md.version))
                {
                    if tag == 1 && model.info(index).is_some() {
                        f.resolved_classes.insert(out, index as i32);
                    } else if tag == 3 && (index as usize) < model.md.methods.len() {
                        f.resolved_methods.insert(out, index as usize);
                    }
                }
            } else {
                conflicts.insert(t);
            }
        }
        if let Some((r, v)) = address(s, &values, model)
            && let Some(id) = s.written(r)
        {
            values.insert(id, v);
            if let Some((kind, index, text)) = usage(model, v.va) {
                if kind == 6 && (v.fixed || v.via_relro) {
                    f.spec_slots.insert(id, v.va);
                }
                if kind == 5
                    && (v.fixed || v.via_relro)
                    && model.md.literal(index).is_some_and(|s| s.len() <= 256)
                {
                    f.literal_slots.insert(id, v.va);
                }
                if v.via_relro && matches!(s.ins.mnemonic.as_str(), "ldr" | "ldur") {
                    f.fixed_slot_addresses.insert(id);
                }
                f.slots.insert(id, text);
            }
        }
        if s.ins.mnemonic == "ldr"
            && let Some(m) = s.ins.memory.as_ref()
            && m.index.is_some()
            && m.offset == 0
            && !m.writeback
            && !m.post_index
            && let Some(src) = reg(&m.base).and_then(|r| s.read(r))
            && let Some(addr) = values.get(&src).filter(|a| a.fixed)
            && let Some(dst) = s
                .ins
                .operands
                .first()
                .and_then(|v| reg(v))
                .and_then(|r| s.written(r))
        {
            f.indexed_data.insert(dst, addr.va);
        }
        if matches!(s.ins.mnemonic.as_str(), "ldr" | "ldur")
            && let Some(m) = s.ins.memory.as_ref()
            && m.index.is_none()
            && !m.writeback
            && !m.post_index
            && let Some(src) = reg(&m.base).and_then(|r| s.read(r))
            && let Some(addr) = values.get(&src)
            && let Some(va) = addr.va.checked_add_signed(m.offset)
            && let Some(target) = s.ins.operands.first()
            && let Some(dst) = reg(target).and_then(|r| s.written(r))
        {
            if !target.starts_with('x') {
                if addr.fixed
                    && let Some(bits) = literal_bits(&model.native, va, target)
                {
                    f.literals.literal(dst, bits);
                    if let Some(value) = float_literal(bits, target) {
                        f.derefs.insert(dst, value);
                    }
                }
                continue;
            }
            if (addr.fixed || addr.via_relro)
                && s.ins.word & 0xffc0_0000 == 0xf940_0000
                && let Some(ty) = model.defaults.as_ref().and_then(|t| t.class(va))
            {
                f.default_classes
                    .push((dst, addr.via_relro.then_some(src), ty));
                continue;
            }
            let Some((kind, idx, label)) = usage(model, va) else {
                continue;
            };
            match kind {
                1 => {
                    f.classes.insert(dst, idx as i32);
                    if addr.fixed || addr.via_relro {
                        f.class_slots.insert(dst, va);
                    }
                }
                2 if addr.fixed || addr.via_relro => {
                    f.type_handles.insert(dst);
                }
                3 => {
                    f.methods.insert(dst, idx as usize);
                    if addr.fixed || addr.via_relro {
                        f.fixed_methods.insert(dst);
                    }
                }
                4 if (addr.fixed || addr.via_relro) && s.ins.word & 0xffc0_0000 == 0xf940_0000 => {
                    f.fixed_fields.insert(dst, idx);
                }
                5 if (addr.fixed || addr.via_relro)
                    && model.md.literal(idx).is_some_and(|v| v.len() <= 256) =>
                {
                    f.literal_values.insert(dst);
                }
                6 => {
                    if let Some(method) = model.native.method_spec(idx) {
                        f.methods.insert(dst, method as usize);
                        f.specs.insert(dst, idx);
                        if addr.fixed || addr.via_relro {
                            f.fixed_specs.insert(dst);
                        }
                    }
                }
                _ => {}
            }
            f.derefs.insert(dst, label);
        }
    }
    joined_classes(g, model, &values, &mut f);
    // Keep this a visible native effect. Repeated calls to the same target
    // with distinct validated usage slots are needed to name the operation.
    for (target, slots) in evidence {
        if slots.len() >= 2 && !conflicts.contains(&target) {
            f.init.insert(target);
        }
    }
    f
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn indexed_addresses_reserve_a_distinct_missing_slot() {
        for count in [65535u32, 65536] {
            let mut map = Addresses::new(count as usize);
            for id in (0..count).rev() {
                assert!(map.get(&id).is_none());
                map.insert(
                    id,
                    Address {
                        va: u64::from(id) * 8,
                        fixed: true,
                        via_relro: false,
                    },
                );
            }
            for id in 0..count {
                assert_eq!(map.get(&id).unwrap().va, u64::from(id) * 8);
            }
        }
    }

    #[test]
    fn loop_carried_slot_requires_a_single_proven_address() {
        use crate::graph::Phi;
        let check = |a: &[Id], b: &[Id]| {
            let phi = |id, args: &[Id]| Phi {
                reg: 20,
                id,
                args: args.iter().map(|&id| (None, id)).collect(),
            };
            let first = phi(3, a);
            let second = phi(4, b);
            let phis = HashMap::from([(3, &first), (4, &second)]);
            joined_value(
                3,
                &phis,
                |id| id,
                |v| match v {
                    0 | 1 => Some(0x1010),
                    2 => Some(0x2020),
                    _ => None,
                },
            )
        };
        assert_eq!(check(&[0, 4], &[1, 3]), Some(0x1010));
        assert_eq!(check(&[0, 4], &[3, 2]), None); // conflict on a backedge
        assert_eq!(check(&[0, 4], &[3, 5]), None); // unknown source
        assert_eq!(check(&[4], &[3]), None); // no external definition
        assert_eq!(check(&[0, 4], &[4]), None); // separate cycle
        assert_eq!(check(&[0, 4], &[]), None);
        assert_eq!(check(&[0; 513], &[1]), None);
    }

    #[test]
    fn method_slot_may_cross_full_width_copies_but_not_a_different_backedge() {
        use crate::graph::Phi;
        let header = Phi {
            reg: 25,
            id: 72,
            args: vec![(Some(1), 70), (Some(4), 75)],
        };
        let latch = Phi {
            reg: 26,
            id: 74,
            args: vec![(Some(2), 72), (Some(3), 73)],
        };
        let phis = HashMap::from([(72, &header), (74, &latch)]);
        let check = |source| {
            joined_value(
                72,
                &phis,
                |id| match id {
                    75 => 74,
                    73 => source,
                    _ => id,
                },
                |v| match v {
                    70 => Some(0x1010),
                    71 => Some(0x1020),
                    _ => None,
                },
            )
        };
        assert_eq!(check(72), Some(0x1010));
        assert_eq!(check(70), Some(0x1010));
        assert_eq!(check(71), None);
        assert_eq!(check(82), None);
    }
    #[test]
    fn tags_are_versioned_and_bounded() {
        assert_eq!(unpack(0xa0000011, 39), Some((5, 8)));
        assert_eq!(unpack(0xa0000011, 108), Some((6, 8)));
        for word in [0x100000001, 0xa0000002, 1] {
            assert_eq!(unpack(word, 31), None);
        }
        assert_eq!(unpack(0x20000001, 24), None);
    }
    #[test]
    fn finite_literals_roundtrip_and_preserve_zero_sign() {
        let mut b = crate::native::tests::readonly_example();
        for (s, d) in [
            (0.0f32, -0.0f64),
            (-0.0, 0.0),
            (f32::MAX, f64::MAX),
            (f32::from_bits(1), f64::from_bits(1)),
            (1.1, -9.012345678901234),
        ] {
            b[0x900..0x904].copy_from_slice(&s.to_le_bytes());
            b[0x908..0x910].copy_from_slice(&d.to_le_bytes());
            let n = crate::native::Native::parse(&b, &[]).unwrap();
            let literal = float_literal(literal_bits(&n, 0x2000, "s0").unwrap(), "s0").unwrap();
            assert_eq!(
                match literal.as_str() {
                    "float.MaxValue" => f32::MAX.to_bits(),
                    "float.Epsilon" => 1,
                    _ => literal
                        .strip_suffix('F')
                        .unwrap()
                        .parse::<f32>()
                        .unwrap()
                        .to_bits(),
                },
                s.to_bits()
            );
            let literal = float_literal(literal_bits(&n, 0x2008, "d1").unwrap(), "d1").unwrap();
            assert_eq!(
                match literal.as_str() {
                    "double.MaxValue" => f64::MAX.to_bits(),
                    "double.Epsilon" => 1,
                    _ => literal
                        .strip_suffix('D')
                        .unwrap()
                        .parse::<f64>()
                        .unwrap()
                        .to_bits(),
                },
                d.to_bits()
            );
        }
        b[0x900..0x904].copy_from_slice(&f32::NAN.to_le_bytes());
        b[0x908..0x910].copy_from_slice(&f64::NEG_INFINITY.to_le_bytes());
        let n = crate::native::Native::parse(&b, &[]).unwrap();
        assert!(float_literal(literal_bits(&n, 0x2000, "s0").unwrap(), "s0").is_none());
        assert!(float_literal(literal_bits(&n, 0x2008, "d1").unwrap(), "d1").is_none());
    }

    #[test]
    fn fold_scalar_addressed_loads_without_index_or_writeback() {
        let mut elf = crate::native::tests::readonly_example();
        elf[0x480..0x48b].copy_from_slice(b"Example.dll");
        elf[0x900..0x904].copy_from_slice(&(-0.0f32).to_le_bytes());
        elf[0x908..0x910].copy_from_slice(&1.25f64.to_le_bytes());
        let pair = crate::input::Inputs {
            elf,
            metadata: crate::metadata::tests::fixture(31, 4),
        };
        let model = Model::load(&pair).unwrap();
        for (load, expected) in [
            (0xbd400100, Some("-0.0F")), // ldr s0, [x8]
            (0xfc408101, Some("1.25D")), // ldur d1, [x8, #8]
            (0xbc404501, None),          // ldr s1,[x8],#4
            (0xbc696901, None),          // ldr s1,[x8,x9]
            (0x3dc00100, None),          // ldr q0,[x8]
        ] {
            let words = [0xd0ffffe8u32, load, 0xd65f03c0];
            let bytes: Vec<_> = words.into_iter().flat_map(u32::to_le_bytes).collect();
            let g = Graph::build(0x4000, &bytes, |_| 0, 0).unwrap();
            assert!(g.steps[1].ins.memory.is_some(), "{}", g.dump());
            let facts = analyze(&g, &model);
            let dst = g.steps[1]
                .written(crate::graph::V0 + (load & 31) as u8)
                .unwrap();
            assert_eq!(
                facts.literals.vector_bits(dst).is_some(),
                expected.is_some() || load == 0x3dc00100
            );
            assert_eq!(
                facts.derefs.values().next().map(String::as_str),
                expected,
                "{}",
                g.dump()
            );
        }
    }
}
