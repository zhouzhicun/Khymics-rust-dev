//! Follow address-producing SSA values into IL2CPP usage slots. A relocated
//! pointer, the address of a slot and the value loaded from it are distinct.
use crate::{
    arm64::Flow,
    graph::{Graph, Id, Reg, Step, reg},
    model::Model,
};
use std::collections::{HashMap, HashSet};

fn unpack(word: u64, version: u32) -> Option<(u32, u32)> {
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

fn usage(model: &Model<'_>, va: u64) -> Option<String> {
    if !model.native.writable_slot(va) {
        return None;
    }
    let (kind, index) = unpack(model.native.pointer(va)?, model.md.version)?;
    let id = index as usize;
    match kind {
        1 | 2 if index < model.native.type_count() => {
            let t = model.ty(index as i32);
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
    }
}

#[derive(Default)]
pub(crate) struct Facts {
    // labels consumed by the emitter, keyed by the exact definition
    pub slots: HashMap<Id, String>,
    pub derefs: HashMap<Id, String>,
    pub classes: HashMap<Id, i32>,
    pub init: HashSet<u64>,
}
fn input(s: &Step, n: usize) -> Option<Id> {
    s.read(reg(s.ins.operands.get(n)?)?)
}
fn address(s: &Step, values: &HashMap<Id, u64>, model: &Model<'_>) -> Option<(Reg, u64)> {
    let i = &s.ins;
    let dst = i.operands.first()?;
    if !dst.starts_with('x') {
        return None;
    }
    let r = reg(dst)?;
    let v = match i.mnemonic.as_str() {
        "adr" | "adrp" => u64::from_str_radix(i.operands.get(1)?.strip_prefix("#0x")?, 16).ok()?,
        "mov" => *values.get(&input(s, 1)?)?,
        "add" | "sub" if i.word & 0x1f000000 == 0x11000000 => {
            let delta =
                u64::from((i.word >> 10) & 0xfff) << if i.word & (1 << 22) != 0 { 12 } else { 0 };
            let a = *values.get(&input(s, 1)?)?;
            if i.mnemonic == "add" {
                a.checked_add(delta)?
            } else {
                a.checked_sub(delta)?
            }
        }
        "ldr" | "ldur" => {
            let m = i.memory.as_ref()?;
            if m.index.is_some() || m.writeback {
                return None;
            }
            let base = s.read(reg(&m.base)?)?;
            let slot = values.get(&base)?.checked_add_signed(m.offset)?;
            let pointer = model.native.pointer(slot)?;
            if !model.native.writable_slot(pointer) {
                return None;
            }
            pointer
        }
        _ => return None,
    };
    Some((r, v))
}

pub(crate) fn analyze(g: &Graph, model: &Model<'_>) -> Facts {
    let mut f = Facts::default();
    let mut values = HashMap::new();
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
                evidence.entry(t).or_default().insert(values[&id]);
            } else {
                conflicts.insert(t);
            }
        }
        if let Some((r, v)) = address(s, &values, model)
            && let Some(id) = s.written(r)
        {
            values.insert(id, v);
            if let Some(text) = usage(model, v) {
                f.slots.insert(id, text);
            }
        }
        if matches!(s.ins.mnemonic.as_str(), "ldr" | "ldur")
            && let Some(m) = s.ins.memory.as_ref()
            && m.index.is_none()
            && !m.writeback
            && let Some(src) = reg(&m.base).and_then(|r| s.read(r))
            && let Some(va) = values
                .get(&src)
                .and_then(|a| a.checked_add_signed(m.offset))
            && let Some(dst) = s
                .ins
                .operands
                .first()
                .filter(|x| x.starts_with('x'))
                .and_then(|x| reg(x))
                .and_then(|r| s.written(r))
            && let Some(label) = usage(model, va)
        {
            if let Some((1, ty)) = model
                .native
                .pointer(va)
                .and_then(|word| unpack(word, model.md.version))
            {
                f.classes.insert(dst, ty as i32);
            }
            f.derefs.insert(dst, label);
        }
    }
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
    fn tags_are_versioned_and_bounded() {
        assert_eq!(unpack(0xa0000011, 39), Some((5, 8)));
        assert_eq!(unpack(0xa0000011, 108), Some((6, 8)));
        for word in [0x100000001, 0xa0000002, 1] {
            assert_eq!(unpack(word, 31), None);
        }
        assert_eq!(unpack(0x20000001, 24), None);
    }
}
