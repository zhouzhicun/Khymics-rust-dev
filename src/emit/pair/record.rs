//! Build a writable integer aggregate only from a proven source for each
//! field. Keep masks and shifts in the SSA domain until their ranges are
//! known: C# shifts on a 32-bit operand wrap the count at 32.
mod words;
use super::*;

impl Writer<'_> {
    // Restrict producer lookups to nearby SSA definitions. No repeated
    // scans of a large method, no recursion through calls or phi nodes.
    fn recent_def(&self, id: Id) -> Option<&Step> {
        self.g.steps[..self.at]
            .iter()
            .rev()
            .take(24)
            .find(|s| s.outputs.iter().any(|&(_, out)| out == id))
    }

    pub(in crate::emit) fn low_word(&self, id: Id) -> bool {
        if imm(&self.values[id as usize]).is_some_and(|x| u32::try_from(x).is_ok()) {
            return true;
        }
        self.recent_def(id).is_some_and(|s| {
            // A W source can alias an X destination, e.g. smull x0,w0,w1.
            // Only a proven W destination clears the upper 32 bits.
            if s.ins.memory.as_ref().is_some_and(|mem| mem.writeback)
                || matches!(s.ins.op, Op::Store | Op::Opaque)
                || s.ins.flow != Flow::Next
            {
                return false;
            }
            let destinations = if matches!(s.ins.mnemonic.as_str(), "ldp" | "ldnp") {
                2
            } else {
                1
            };
            s.ins
                .operands
                .iter()
                .take(destinations)
                .any(|op| op.starts_with('w') && reg(op).and_then(|r| s.written(r)) == Some(id))
        })
    }

    // Extract one integer component. No range may straddle a join
    // between two sources. An OR needs proof the other input is zero.
    fn component(&self, id: Id, bit: u32, bits: u32, depth: u8) -> Option<String> {
        if depth >= 6 || bit + bits > 64 || !bit.is_multiple_of(8) {
            return None;
        }
        let value = self.values.get(id as usize)?;
        if value.is_empty() {
            return None;
        }
        let mask = u64::MAX >> (64 - bits);
        if let Some(n) = imm(value) {
            let shifted = (n as u64) >> bit;
            if bits == 1 && (shifted & 255) > 1 {
                return None;
            }
            return Some((shifted & mask).to_string());
        }
        if let Some(&(group, lane)) = self.parts.get(&id) {
            let (ty, value) = self.aggregates.get(&group)?;
            let offset = 16 + 8 * i64::from(lane) + i64::from(bit / 8);
            if self.model.pair_size(*ty).is_some() {
                if bits == 1 {
                    let field = crate::layout::fields(self.model, *ty)?
                        .iter()
                        .find(|f| !f.is_static && f.offset == offset)?;
                    if self.model.info(field.ty as u32)?.kind != 2 {
                        return None;
                    }
                    return member(self.model, self.id, *ty, value, field);
                }
                return slice(self.model, self.id, *ty, value, offset, i64::from(bits / 8));
            }
        }
        let def = self.recent_def(id);
        if bit >= 32 && self.low_word(id) {
            return Some("0".into());
        }
        if let Some(s) = def {
            let ops = &s.ins.operands;
            let input = |i: usize| s.read(reg(ops.get(i)?)?);
            let part = |i, pos| self.component(input(i)?, pos, bits, depth + 1);
            match s.ins.mnemonic.as_str() {
                "mov" if ops.len() == 2 && ops[0].starts_with('x') => return part(1, bit),
                "and" if ops.len() == 3 => {
                    let keep = (imm(&ops[2])? as u64 >> bit) & mask;
                    if keep == mask {
                        return part(1, bit);
                    }
                    if keep == 0 && (bits != 1 || (imm(&ops[2])? as u64 >> bit) & 255 == 0) {
                        return Some("0".into());
                    }
                    return None;
                }
                "lsl" | "orr" if ops[0].starts_with('x') => {
                    let single = s.ins.mnemonic == "lsl";
                    let shift = if single {
                        imm(ops.get(2)?)?
                    } else {
                        imm(ops.get(3)?.strip_prefix("lsl ")?)?
                    };
                    let n = u32::try_from(shift).ok()?;
                    if n == 0 || n >= 64 {
                        return None;
                    }
                    if bit + bits <= n {
                        return if single {
                            Some("0".into())
                        } else {
                            part(1, bit)
                        };
                    }
                    if bit < n || (!single && (n < 32 || !self.low_word(input(1)?))) {
                        return None;
                    }
                    return part(if single { 1 } else { 2 }, bit - n);
                }
                _ => {}
            }
        }
        if bit != 0 || bits == 1 || bits > 32 || value.starts_with("Native.") || value.len() > 120 {
            return None;
        }
        // Only the low bits of a materialized word or a scalar calculation
        // are used. Never duplicate a memory operation or invocation.
        if id < 8
            && self.argument_types[id as usize]
                .and_then(|ty| self.model.info(ty as u32))
                .is_some_and(|t| !t.by_ref && matches!(t.kind, 3..=11))
            || def.is_some_and(|s| {
                self.low_word(id)
                    && matches!(
                        s.ins.mnemonic.as_str(),
                        "add" | "sub" | "neg" | "ldrb" | "ldrh" | "ldr" | "ldp" | "mov" | "lsr"
                    )
            })
        {
            return Some(value.clone());
        }
        None
    }

    pub(super) fn integer_record(&self, s: &Step, first: Reg, ty: i32) -> Option<String> {
        let t = self.model.info(ty as u32)?;
        let d = self.model.md.types.get(t.definition? as usize)?;
        if t.kind != 0x11 || d.flags & 0x18 != 8 || !(2..=8).contains(&d.field_count) {
            return None;
        }
        if let Some(value) = self.packed_constructor(s, first, ty) {
            return Some(value);
        }
        let methods =
            self.model.md.methods.get(
                d.method_start as usize..d.method_start.checked_add(d.method_count)? as usize,
            )?;
        if methods
            .iter()
            .any(|m| m.name == ".ctor" && m.parameters.is_empty())
        {
            return None;
        }
        let members = crate::layout::fields(self.model, ty)?;
        if members.len() != d.field_count as usize {
            return None;
        }
        let mut parts = Vec::new();
        for f in members {
            let field = self.model.md.fields.get(f.number)?;
            let info = self.model.info(f.ty as u32)?;
            if f.is_static
                || info.attributes & 0x77 != 6
                || info.by_ref
                || !matches!(f.width, 1 | 2 | 4)
                || field.name.is_empty()
                || ident(&field.name) != field.name
                || members.iter().any(|p| {
                    p.number != f.number && self.model.md.fields[p.number].name == field.name
                })
            {
                return None;
            }
            let offset = u8::try_from(f.offset - 16).ok()?;
            let id = s.read(first + offset / 8)?;
            let bits = if info.kind == 2 {
                1
            } else if matches!(info.kind, 3..=9)
                || crate::infer::enum_storage(self.model, f.ty).is_some()
            {
                f.width as u32 * 8
            } else {
                return None;
            };
            let raw = self.component(id, u32::from(offset % 8) * 8, bits, 0)?;
            let v = if bits == 1 {
                match raw.as_str() {
                    "0" => "false".to_string(),
                    "1" => "true".to_string(),
                    _ => raw,
                }
            } else {
                format!("unchecked(({})({raw}))", self.model.ty(f.ty))
            };
            parts.push(format!("{} = {v}", field.name));
        }
        Some(format!(
            "new {} {{ {} }}",
            self.model.ty(ty),
            parts.join(", ")
        ))
    }
}
