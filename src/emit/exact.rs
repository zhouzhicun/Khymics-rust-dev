use super::*;
use crate::metadata::TypeDef;

pub(super) fn public_type(d: &TypeDef) -> Option<String> {
    if d.flags & 7 != 1 {
        return None;
    }
    top_level_name(d)
}

// The caller has already established accessibility.
pub(super) fn top_level_name(d: &TypeDef) -> Option<String> {
    if d.declaring_type != -1
        || d.generic_container != -1
        || d.name.is_empty()
        || ident(&d.name) != d.name
    {
        return None;
    }
    if d.namespace.is_empty() {
        Some(format!("global::{}", d.name))
    } else if crate::model::namespace(&d.namespace) == d.namespace {
        Some(format!("global::{}.{}", d.namespace, d.name))
    } else {
        None
    }
}

impl Writer<'_> {
    // A nested class can only be named if all enclosing types are known.
    fn exact_name(&self, mut ty: i32) -> Option<String> {
        let mut name = String::new();
        for _ in 0..16 {
            let info = self.model.info(ty as u32)?;
            let d = self.model.md.types.get(info.definition? as usize)?;
            if info.by_ref || !matches!(info.kind, 0x11 | 0x12) || d.generic_container != -1 {
                return None;
            }
            name.insert_str(0, &bare(&d.name));
            if d.declaring_type == -1 {
                if !d.namespace.is_empty() {
                    name.insert(0, '.');
                    name.insert_str(0, &crate::model::namespace(&d.namespace));
                }
                return Some(format!("global::{name}"));
            }
            name.insert(0, '.');
            ty = d.declaring_type;
        }
        None
    }

    pub(super) fn exact_test(
        &mut self,
        block: usize,
        c: &mut Code,
        nulls: &mut crate::structure::EdgeValues,
    ) -> Option<()> {
        let i = self.at;
        let b = &self.g.blocks[block];
        if b.ops.end - i < 4 || self.facts.class_slots.is_empty() {
            return None;
        }
        let ops = &self.g.steps[i..i + 4];
        let (obj, ty) = self
            .analysis
            .exact_test(self.g, self.model, &self.facts, ops)?;
        if ops
            .iter()
            .flat_map(|op| &op.outputs)
            .any(|&(_, id)| self.consumed.contains(&id))
        {
            return None;
        }
        let value = &self.values[obj as usize];
        let result = &ops[3];
        let kind = result.ins.mnemonic.as_str();
        let cmp = match kind {
            "b.eq" | "csel" => "==",
            "b.ne" => "!=",
            "cset" => {
                if result.ins.word & 0x1000 != 0 {
                    "=="
                } else {
                    "!="
                }
            }
            _ => return None,
        };
        let name = self.exact_name(ty)?;
        let mut test = format!("((object)({value})).GetType() {cmp} typeof({name})");
        if matches!(kind, "b.eq" | "b.ne") {
            c.condition = Some(test);
            return Some(());
        }
        let dst = reg(result.ins.operands.first()?)?;
        let id = result.written(dst)?;
        // Only a private phi on the immediate, unconditional edge can
        // evaluate GetType at the edge instead of at the original load.
        let join = match b.edges.as_slice() {
            [to] if self.g.uses[id as usize] == 1 => self.g.index.get(to).and_then(|&j| {
                self.g.blocks[j]
                    .phis
                    .iter()
                    .find(|p| p.args.contains(&(Some(block), id)))
            }),
            _ => None,
        };
        let edge = join.is_some()
            && match &self.g.steps[i + 4..b.ops.end] {
                [] => true,
                [branch] => matches!(branch.ins.flow, Flow::Jump(_)),
                _ => false,
            };
        if kind == "csel" {
            if value.is_empty()
                || !value
                    .bytes()
                    .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'_' | b'@'))
            {
                return None;
            }
            test = format!("({test} ? (object){value} : null)");
            // A neighboring predecessor can supply XZR independently
            // of the zero arm of the select. Retype this edge only.
            if let Some(phi) = join {
                let zero = |pred: usize, input: Id| {
                    self.g.steps[self.g.blocks[pred].ops.clone()]
                        .iter()
                        .rev()
                        .take(2)
                        .any(|op| {
                            matches!(
                                op.ins.word & 0xffff_ffe0,
                                0xaa1f_03e0 | 0x2a1f_03e0 | 0x5280_0000 | 0xd280_0000
                            ) && op.written(phi.reg) == Some(input)
                        })
                };
                if self.analysis.exact_merge(phi, id, ty, zero) {
                    for &(pred, input) in &phi.args {
                        if let Some(pred) = pred
                            && zero(pred, input)
                        {
                            nulls.insert((self.g.blocks[pred].start, phi.id), "null".into());
                        }
                    }
                }
            }
        }
        self.at = i + 3;
        if kind == "cset" && !self.bool_outputs.contains(&id) {
            if edge {
                self.assign_bit(result, dst, id, test, c);
            } else {
                self.assign(result, dst, format!("({test} ? 1 : 0)"), true, c);
                let value = &self.values[id as usize];
                if !value.is_empty() {
                    self.bool_masks.insert(id, format!("{value} != 0"));
                }
            }
        } else {
            self.assign(result, dst, test, !edge, c);
        }
        Some(())
    }
}

// Global qualification avoids shadowing by System.Object, System.Random
// and project namespaces. Keep aliases and generic arguments elsewhere.
pub(super) fn external_type(d: &TypeDef) -> Option<String> {
    if matches!(d.namespace.as_str(), "UnityEngine" | "System")
        || d.namespace.starts_with("UnityEngine.")
        || d.namespace.starts_with("System.")
    {
        return public_type(d);
    }
    None
}
