use super::*;
impl Plan {
    // Limit type propagation to proven transfers. An array may have been
    // reinterpreted by another user or merged into a less specific phi.
    // Keep its old declaration whenever any consumer is unaccounted for.
    pub(super) fn type_locals(&mut self, w: &Writer<'_>) {
        use std::collections::HashSet;
        let m = w.model;
        let a = &w.analysis;
        let g = w.g;
        let mut arrays = HashMap::new();
        let mut indices = HashSet::new();
        for action in self.actions.values() {
            if let Action::Capture(e, _) | Action::Write(e, _) | Action::Result(e, _) = action {
                let ty = m.typedef(m.info(e.ty as u32).unwrap().definition.unwrap());
                self.elements
                    .entry(e.ty)
                    .or_insert_with(|| exact::public_type(ty).unwrap());
                arrays.insert(e.base, e.ty);
                if let Index::Signed(id) = e.index {
                    indices.insert(id);
                }
            }
        }
        // Retire a payload address only if every user was a consumed
        // multiply-add. Otherwise other pointer users must still see it.
        for (i, s) in g.steps.iter().enumerate() {
            if s.ins.word & 0xffff_fc00 != 0x9100_8000 {
                continue;
            }
            let Some(dst) = s.written((s.ins.word & 31) as Reg) else {
                continue;
            };
            let uses = g
                .steps
                .iter()
                .enumerate()
                .skip(i + 1)
                .take(32)
                .filter(|(k, op)| {
                    self.actions.contains_key(k)
                        && matches!(op.ins.mnemonic.as_str(), "smaddl" | "madd")
                        && op
                            .ins
                            .operands
                            .get(3)
                            .and_then(|x| reg(x))
                            .and_then(|r| op.read(r))
                            == Some(dst)
                })
                .count();
            if uses > 0 && uses == g.uses[dst as usize] as usize {
                self.actions.insert(i, Action::Skip);
            }
        }
        let mut allocated = HashSet::new();
        let mut lengths = HashMap::new();
        for (i, s) in g.steps.iter().enumerate() {
            if let Flow::Call(pc) = s.ins.flow
                && let Some(id) = s.written(0)
                && arrays.contains_key(&id)
                && m.helpers.get(&pc).is_some_and(|h| {
                    matches!(
                        h.name,
                        "il2cpp_array_new_specific" | "il2cpp_codegen_array_new_specific_u32"
                    )
                })
            {
                allocated.insert(id);
            }
            if self.actions.contains_key(&i) {
                continue;
            }
            for &(r, id) in &s.inputs {
                let base = a.root(id);
                if !arrays.contains_key(&base) {
                    continue;
                }
                if s.ins.word & 0xffe0_ffe0 == 0xaa00_03e0
                    || matches!(s.ins.mnemonic.as_str(), "cbz" | "cbnz")
                {
                    continue;
                }
                if s.ins.op == Op::Load
                    && let Some((width, 1)) = crate::stack::layout(&s.ins)
                    && matches!(width, 4 | 8)
                    && matches!(a.access(m,s,0,width),Some(crate::infer::Access::Length(v)) if v==base)
                    && let Some(out) = s.written((s.ins.word & 31) as Reg)
                {
                    lengths.insert(out, (width, i));
                    continue;
                }
                let compatible = |ty: i32| {
                    m.info(ty as u32).is_some_and(|t| {
                        !t.by_ref
                            && t.kind == 0x1d
                            && m.native.type_at(t.data).and_then(|e| e.definition)
                                == m.info(arrays[&base] as u32).and_then(|e| e.definition)
                    })
                };
                if s.ins.flow == Flow::Return
                    && r == 0
                    && compatible(m.md.methods[w.id].return_type)
                {
                    continue;
                }
                if let Flow::Call(pc) = s.ins.flow
                    && let Some(target) = m.unique(pc)
                {
                    let f = &m.md.methods[target];
                    if m.abi_inputs(f)
                        .any(|(input, recv, ty)| input == r && !recv && compatible(ty))
                    {
                        continue;
                    }
                    let owner = m.typedef(f.declaring_type);
                    if f.name == "CopyTo"
                        && r <= 1
                        && owner.namespace == "System"
                        && owner.name == "Array"
                        && matches!(
                            m.image(target),
                            "mscorlib.dll" | "System.Private.CoreLib.dll"
                        )
                    {
                        continue;
                    }
                }
                arrays.remove(&base);
            }
        }
        for b in &g.blocks {
            for p in &b.phis {
                for &(_, v) in &p.args {
                    arrays.remove(&a.root(v));
                }
            }
        }
        for (base, ty) in arrays {
            if allocated.contains(&base) {
                self.types.insert(base, format!("{}[]", self.elements[&ty]));
            }
        }
        // Lengths observed purely by integer guards and index arithmetic
        // stay primitive. Require a complete bounded use census.
        for (id, (width, i)) in lengths {
            let mut left = g.uses[id as usize];
            if left == 0 || left > 16 {
                continue;
            }
            let mut scales = Vec::new();
            for (j, op) in g.steps.iter().enumerate().skip(i + 1).take(48) {
                if !op.inputs.iter().any(|&(_, v)| v == id) {
                    continue;
                }
                let ok = match op.ins.mnemonic.as_str() {
                    "cmp" | "cbz" | "cbnz" => true,
                    "sub" => op
                        .written((op.ins.word & 31) as Reg)
                        .is_some_and(|v| indices.contains(&v)),
                    "add" if width == 4 => {
                        if let Some(product) = array_scale(m, g, j) {
                            scales.push(product);
                            true
                        } else {
                            op.ins.word & 0xffc0_001f == 0x1100_0001 && allocation_length(m, g, j)
                        }
                    }
                    _ => false,
                };
                if !ok {
                    break;
                }
                left -= 1;
                if left == 0 {
                    for scale in scales {
                        self.types.insert(scale, "int".into());
                    }
                    self.types
                        .insert(id, if width == 4 { "int" } else { "long" }.into());
                    break;
                }
            }
        }
    }
}

pub(super) fn allocation_length(m: &Model<'_>, g: &Graph, i: usize) -> bool {
    let Some(id) = g.steps[i].written(1) else {
        return false;
    };
    if g.uses[id as usize] != 1 {
        return false;
    }
    let Some(call) = g.steps[i + 1..]
        .iter()
        .take(6)
        .find(|q| q.ins.flow != Flow::Next)
    else {
        return false;
    };
    let Flow::Call(pc) = call.ins.flow else {
        return false;
    };
    call.read(1) == Some(id)
        && m.helpers
            .get(&pc)
            .is_some_and(|h| h.name == "il2cpp_codegen_array_new_specific_u32")
}

// ADD Wd,Wn,Wn,LSL ... produces the common factor for both the
// unpadded count and the final array length. Both uses observe 32 bits.
fn array_scale(m: &Model<'_>, g: &Graph, i: usize) -> Option<Id> {
    let s = &g.steps[i];
    if s.ins.word & 0xffc0_0000 != 0x0b00_0000
        || s.inputs.len() != 1
        || (s.ins.word >> 5) & 31 != (s.ins.word >> 16) & 31
    {
        return None;
    }
    let id = s.written((s.ins.word & 31) as Reg)?;
    let [insert, shift] = g.steps.get(i + 1..i + 3)? else {
        return None;
    };
    if g.uses[id as usize] != 2
        || insert.ins.mnemonic != "bfi"
        || shift.ins.mnemonic != "lsl"
        || !allocation_length(m, g, i + 1)
    {
        return None;
    }
    for op in [insert, shift] {
        if !op.ins.operands[1].starts_with('w') || op.read(reg(&op.ins.operands[1])?)? != id {
            return None;
        }
    }
    Some(id)
}
