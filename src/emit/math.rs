//! Select framework spellings at the last step, after decoding the S/D
//! lane or identifying the libm import. Never infer a lane from a name.
use super::{FLAGS, Id, Model, Step, Writer, reg};
use std::collections::{HashMap, HashSet};

pub(crate) struct Unity {
    owner: usize,
    images: HashSet<usize>,
    signatures: HashMap<String, usize>,
}

impl Unity {
    fn has(&self, name: &str, arity: usize) -> bool {
        self.signatures
            .get(name)
            .is_some_and(|mask| mask & (1 << arity) != 0)
    }

    pub(crate) fn discover(model: &Model<'_>) -> Option<Self> {
        let md = &model.md;
        let mut types = md.types.iter().enumerate().filter(|(_, t)| {
            t.name == "Mathf" && t.namespace == "UnityEngine" && t.declaring_type < 0
        });
        let (owner, ty) = types.next()?;
        if types.next().is_some() || ty.flags & 7 != 1 {
            return None;
        }
        let image = md.images.get(*model.image_of_type.get(owner)?)?;
        let assembly = md.assemblies.get(image.assembly_index as usize)?;
        if image.name != "UnityEngine.CoreModule.dll" || assembly.name != "UnityEngine.CoreModule" {
            return None;
        }
        let mut images = HashSet::new();
        for a in &md.assemblies {
            let first = a.referenced_start as usize;
            let refs = md
                .referenced_assemblies
                .get(first..first + a.referenced_count as usize)?;
            if a.image_index == assembly.image_index
                || refs.contains(&(image.assembly_index as u32))
            {
                images.insert(a.image_index as usize);
            }
        }
        let start = ty.method_start as usize;
        let methods = md.methods.get(start..start + ty.method_count as usize)?;
        let single = |idx: i32| {
            model
                .info(idx as u32)
                .is_some_and(|t| t.kind == 12 && !t.by_ref)
        };
        let mut signatures = HashMap::new();
        for m in methods {
            if m.declaring_type as usize == owner
                && m.flags & 0x17 == 0x16
                && m.generic_container < 0
                && single(m.return_type)
                && (1..=3).contains(&m.parameters.len())
                && m.parameters.iter().all(|p| single(p.type_index))
            {
                *signatures.entry(m.name.to_string()).or_default() |= 1 << m.parameters.len();
            }
        }
        Some(Self {
            owner,
            images,
            signatures,
        })
    }
}

#[derive(Clone, Copy)]
pub(super) struct Api<'a>(Option<&'a Unity>);

impl Writer<'_> {
    pub(super) fn math_api(&self) -> Api<'_> {
        let m = self.model;
        let owner = m.md.methods[self.id].declaring_type as usize;
        let api = m.unity_math.get_or_init(|| Unity::discover(m)).as_ref();
        // Do not re-enter a wrapper while recovering that same wrapper.
        Api(api.filter(|u| {
            owner != u.owner
                && m.image_of_type
                    .get(owner)
                    .is_some_and(|i| u.images.contains(i))
        }))
    }
}

impl Api<'_> {
    pub(super) fn call(self, fp: &str, name: &str, args: &[&str]) -> String {
        let joined = args.join(", ");
        if let Some(api) = self.0 {
            let managed = match (name, args.len()) {
                (
                    "Sin" | "Cos" | "Tan" | "Asin" | "Acos" | "Atan" | "Exp" | "Log" | "Log10"
                    | "Sqrt" | "Abs" | "Floor" | "Round",
                    1,
                )
                | ("Pow" | "Atan2", 2) => Some(name),
                ("Ceiling", 1) => Some("Ceil"),
                // LLVM can specialize powf(2, x) to exp2f(x). In a Unity
                // profile prefer the public wrapper's double intermediate.
                ("Exp2", 1) if fp == "float" => Some("Pow"),
                _ => None,
            };
            if fp == "float"
                && let Some(method) = managed
            {
                let base = if name == "Exp2" { "2.0F, " } else { "" };
                let arity = args.len() + usize::from(!base.is_empty());
                if api.has(method, arity) {
                    return format!("global::UnityEngine.Mathf.{method}({base}{joined})");
                }
            }
            // Unity's older BCL predates the primitive static math API.
            // Only widen single inputs for exact integral operations and
            // sqrt, where the intermediate can represent enough guard bits.
            if managed.is_some() || name == "Truncate" {
                if fp == "double" || name == "Abs" {
                    return format!("global::System.Math.{name}({joined})");
                }
                if matches!(name, "Sqrt" | "Floor" | "Ceiling" | "Truncate" | "Round") {
                    return format!("((float)global::System.Math.{name}({joined}))");
                }
            }
        }
        format!("{fp}.{name}({joined})")
    }
}

impl Writer<'_> {
    // Follow exact definitions, never the name or current contents of a register.
    // Only look back over a short straight-line interval.
    fn float_def(&self, id: Id) -> Option<&Step> {
        self.g.steps[..self.at]
            .iter()
            .rev()
            .take(16)
            .take_while(|s| s.ins.flow == super::Flow::Next)
            .find(|s| s.outputs.iter().any(|&(_, v)| v == id))
    }

    fn bound(&self, id: Id) -> Option<f32> {
        if let Some(bits) = self.constants.bits(id) {
            return Some(f32::from_bits(bits as u32));
        }
        let step = self.float_def(id)?;
        let [dst, src] = step.ins.operands.as_slice() else {
            return None;
        };
        if step.ins.mnemonic != "fmov" || !dst.starts_with('s') {
            return None;
        }
        // A scalar FMOV immediate has only four fraction bits.
        src.strip_prefix('#')?.parse().ok()
    }

    // (x < lo) ? lo : FMIN(x, hi). ARM FMIN propagates NaNs, so GE
    // cannot stand in for PL. A zero cap could change the sign of -0.
    pub(super) fn clamp(&self, s: &Step) -> Option<String> {
        use crate::arm64::Condition::*;
        let api = self.math_api().0?;
        let a = &s.ins.operands;
        if !a.get(..3)?.iter().all(|r| r.starts_with('s')) {
            return None;
        }
        let (min, low) = match s.ins.condition? {
            Pl | Hs => (1, 2),
            Mi | Lo => (2, 1),
            _ => return None,
        };
        let min_reg = reg(&a[min])?;
        let min_id = s.read(min_reg)?;
        // Do not bypass a materialized operation or introduce a second
        // evaluation of an expression used by another predicate.
        if self.values[min_id as usize] == super::ident_of(min_reg, min_id)
            || self.g.uses[s.read(FLAGS)? as usize] != 1
        {
            return None;
        }
        let low_id = s.read(reg(&a[low])?)?;
        let lo = self.bound(low_id)?;
        let cmp = self.float_def(s.read(FLAGS)?)?;
        let min = self.float_def(min_id)?;
        if cmp.ins.mnemonic != "fcmp"
            || min.ins.mnemonic != "fmin"
            || self.g.uses[min_id as usize] != 1
            || !min.ins.operands.iter().all(|x| x.starts_with('s'))
        {
            return None;
        }
        let [x, threshold] = cmp.ins.operands.as_slice() else {
            return None;
        };
        if !x.starts_with('s') {
            return None;
        }
        let threshold = if threshold == "#0.0" {
            0.0
        } else if threshold.starts_with('s') {
            self.bound(cmp.read(reg(threshold)?)?)?
        } else {
            return None;
        };
        if threshold.to_bits() != lo.to_bits() {
            return None;
        }
        let input = cmp.read(reg(x)?)?;
        let operand = |n: usize| min.read(reg(min.ins.operands.get(n)?)?);
        let (val, cap) = if operand(1)? == input {
            (1, 2)
        } else if operand(2)? == input {
            (2, 1)
        } else {
            return None;
        };
        let hi_id = operand(cap)?;
        let hi = self.bound(hi_id)?;
        if !lo.is_finite() || !hi.is_finite() || hi == 0.0 || lo >= hi {
            return None;
        }
        let value = self.arg(min, val);
        if lo.to_bits() == 0 && hi == 1.0 && api.has("Clamp01", 1) {
            Some(format!(
                "global::UnityEngine.Mathf.Clamp01((float)({value}))"
            ))
        } else if api.has("Clamp", 3) {
            let l = self.arg(s, low);
            let h = self.arg(min, cap);
            Some(format!(
                "global::UnityEngine.Mathf.Clamp((float)({value}), {l}, {h})"
            ))
        } else {
            None
        }
    }
}
