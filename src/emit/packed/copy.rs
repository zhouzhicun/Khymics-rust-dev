//! Capture the source fields at the original load, before any stores.
//! A register is just a carrier when its only use is a
//! same-width store. No floating conversion or bit reinterpretation.
use super::*;

fn ordinary(s: &Step) -> bool {
    matches!(
        s.ins.mnemonic.as_str(),
        "ldr" | "ldur" | "ldp" | "str" | "stur" | "stp"
    ) && s
        .ins
        .memory
        .as_ref()
        .is_some_and(|mem| !mem.writeback && !mem.post_index && mem.index.is_none())
}

// Equal widths do not make an enum interchangeable with an integer
// or an unrelated enum. Match both the registered identity and storage.
#[derive(Debug, PartialEq, Eq)]
pub(super) enum Piece {
    Primitive(u8),
    Enumeration(u32, u8),
}

pub(super) fn copy_kind(m: &Model<'_>, f: &Field) -> Option<Piece> {
    let t = m.info(f.ty as u32)?;
    if t.by_ref {
        return None;
    }
    match t.kind {
        3..=13 => Some(Piece::Primitive(t.kind)),
        0x11 => Some(Piece::Enumeration(t.definition?, storage(m, f, t.kind)?)),
        _ => None,
    }
}

impl Writer<'_> {
    fn copy_members(&self, span: &Span, store: bool) -> Option<(Vec<String>, Vec<Piece>)> {
        if span.delta != 0 || !(2..=4).contains(&span.fields.len()) {
            return None;
        }
        let root = self.values.get(span.root as usize)?;
        if root.is_empty() || !root.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_') {
            return None;
        }
        let ty = self.model.info(self.analysis.ty(span.root)? as u32)?;
        let def = ty.definition?;
        let owner = self.model.md.types.get(def as usize)?;
        if !matches!(ty.kind, 0x11 | 0x12)
            || owner.generic_container >= 0
            || (store && owner.bitfield & 1 != 0 && root != "this")
        {
            return None;
        }
        let members = self.pieces(span)?;
        let mut kinds = Vec::new();
        for field in &span.fields {
            let info = self.model.info(field.ty as u32)?;
            if store && info.attributes & 0x20 != 0
                || info.attributes & 7 != 6 && self.model.md.methods[self.id].declaring_type != def
            {
                return None;
            }
            kinds.push(copy_kind(self.model, field)?);
        }
        Some((members.into_iter().map(|v| v.0).collect(), kinds))
    }

    pub(super) fn copy_load(
        &mut self,
        s: &Step,
        n: usize,
        bytes: i64,
        c: &mut Code,
        src: &Span,
    ) -> Option<()> {
        if !matches!(bytes, 4 | 8 | 16)
            || !ordinary(s)
            || (s.ins.mnemonic == "ldp" && s.ins.operands[0] == s.ins.operands[1])
        {
            return None;
        }
        let operand = s.ins.operands.get(n)?;
        if !operand.starts_with(['d', 'q', 'x', 'w', 's']) {
            return None;
        }
        let r = reg(operand)?;
        let id = s.written(r)?;
        if self.g.uses[id as usize] != 1 {
            return None;
        }
        let (from, kinds) = self.copy_members(src, false)?;
        // Only a direct use in the same basic block. In particular the
        // carrier cannot be reinterpreted, spilled, merged or passed on.
        for store in self.g.steps[self.at + 1..].iter().take(16) {
            if self.g.index.contains_key(&store.ins.pc) || store.ins.flow != Flow::Next {
                return None;
            }
            if store.read(r) != Some(id) {
                continue;
            }
            if !ordinary(store)
                || store.ins.op != Op::Store
                || self.stack.get(&store.ins.pc).is_some()
                || reg(&store.ins.memory.as_ref()?.base) == Some(r)
            {
                return None;
            }
            let (width, count) = crate::stack::layout(&store.ins)?;
            if width != bytes {
                return None;
            }
            let mut hits = (0..count).filter(|i| store.ins.operands[*i] == *operand);
            let lane = hits.next()?;
            if hits.next().is_some() || self.managed_access(store, lane, bytes).is_some() {
                return None;
            }
            let dst = self.analysis.span(self.model, store, lane, bytes)?;
            let (to, other) = self.copy_members(&dst, true)?;
            if kinds != other {
                return None;
            }
            let types = src
                .fields
                .iter()
                .map(|f| self.model.ty(f.ty))
                .collect::<Vec<_>>();
            let name = ident_of(r, id);
            let _ = writeln!(self.decls, "    ({}) {name};", types.join(", "));
            self.values[id as usize] = name.clone();
            c.body.push(format!("{name} = ({});", from.join(", ")));
            self.field_copies.insert(
                (store.ins.pc, lane),
                format!("({}) = {name};", to.join(", ")),
            );
            return Some(());
        }
        None
    }
}
