//! Recognize a one-parameter managed constructor inlined as
//! base(), this.field = argument, dirty(&this.field). Recover neither
//! an overload nor a write barrier from a type name alone.
use super::*;

fn mov(dst: u32, src: u32) -> u32 {
    0xaa00_03e0 | src << 16 | dst
}

// Only an aligned positive pre-indexed STR Xn, [Xm,#imm]! which
// computes the field address consumed by the following card mark.
fn field_slot(w: u32, base: u32, value: u32) -> Option<u32> {
    let offset = w >> 12 & 511;
    (w & 0xffe0_0fff == 0xf800_0c00 | base << 5 | value
        && (16..=255).contains(&offset)
        && offset.is_multiple_of(8))
    .then_some(offset)
}

fn template(m: &Model<'_>, id: usize, base: u64, dirty: u64) -> Option<u32> {
    let (pc, code) = m.body(id, 12).ok()?;
    if m.unique(pc) != Some(id) || code.len() != 48 {
        return None;
    }
    let words = code.as_chunks::<4>().0;
    let [push, save, a, b, c, call, store, x, y, restore, pop, tail] =
        std::array::from_fn(|i| u32::from_le_bytes(words[i]));
    let object = store >> 5 & 31;
    let value = store & 31;
    // Both values survive the call, both original registers and the
    // return address are restored in their own slots before the tail.
    if !(19..=28).contains(&object)
        || !(19..=28).contains(&value)
        || object == value
        || push != 0xf81e_0ffe
        || pop != 0xf842_07fe
        || save & !0x7c1f != 0xa901_03e0
        || restore != save | 0x0040_0000
        || ![(object, value), (value, object)].contains(&(save & 31, save >> 10 & 31))
        || crate::arm64::decode(call, pc + 20).flow != Flow::Call(base)
        || crate::arm64::decode(tail, pc + 44).flow != Flow::Jump(dirty)
    {
        return None;
    }
    let moves = [a, b, c];
    let arg = moves.iter().position(|&w| w == mov(value, 1))?;
    let clear = moves.iter().position(|&w| null_context(w))?;
    if arg >= clear
        || !moves.contains(&mov(object, 0))
        || ![x, y].contains(&mov(0, object))
        || ![x, y].contains(&mov(1, value))
    {
        return None;
    }
    field_slot(store, object, value)
}

impl Writer<'_> {
    pub(super) fn reference_initializer(
        &self,
        allocated: Id,
        ty: i32,
        owner: u32,
        base: u64,
        parent: &Step,
    ) -> Option<Forward> {
        let m = self.model;
        let site = self.at;
        let [a, b, store, barrier] = self.g.steps.get(site + 1..site + 5)? else {
            return None;
        };
        let Flow::Call(dirty) = barrier.ins.flow else {
            return None;
        };
        let value = store.ins.word & 31;
        let offset = field_slot(store.ins.word, 0, value)?;
        if !(19..=28).contains(&value)
            || [a, b, store, barrier]
                .iter()
                .any(|s| self.g.index.contains_key(&s.ins.pc))
            || !m.helpers.get(&dirty).is_some_and(|h| {
                h.name == "il2cpp_codegen_write_barrier_dirty" && h.args == 1 && !h.returns
            })
            || self.g.index.contains_key(&dirty)
            || store.read(MEM)? != parent.written(MEM)?
            || barrier.read(MEM)? != store.written(MEM)?
            || barrier.read(0)? != store.written(0)?
            || self.g.uses[store.written(0)? as usize] != 1
            || [parent, barrier].iter().any(|s| {
                s.outputs
                    .iter()
                    .any(|&(r, id)| r != MEM && self.g.uses[id as usize] != 0)
            })
        {
            return None;
        }
        let (obj, arg) = if a.ins.word == mov(1, value) {
            (b, a)
        } else {
            (a, b)
        };
        let src = obj.ins.word >> 16 & 31;
        if !(19..=28).contains(&src)
            || value == src
            || obj.ins.word != mov(0, src)
            || arg.ins.word != mov(1, value)
            || self.analysis.root(obj.read(src as Reg)?) != allocated
            || store.read(0)? != obj.written(0)?
            || store.read(value as Reg)? != arg.read(value as Reg)?
        {
            return None;
        }
        let argument = self.analysis.root(store.read(value as Reg)?);
        // The argument must already exist before allocation. Only use
        // a local or parameter, never re-evaluate a load in the expression.
        let name = self.values.get(argument as usize)?;
        if argument >= allocated
            || name.is_empty()
            || !name
                .trim_start_matches('@')
                .chars()
                .all(|x| x == '_' || x.is_alphanumeric())
        {
            return None;
        }
        let t = m.info(self.analysis.ty(argument)? as u32)?;
        if !crate::infer::reference(m, t) || !crate::layout::closed_element(m, t) {
            return None;
        }
        let same = |idx: i32| {
            m.info(idx as u32)
                .is_some_and(|v| !v.by_ref && v.kind == t.kind && v.data == t.data)
        };
        let caller = m.md.methods.get(self.id)?.declaring_type;
        inline::visible(m, owner, caller)?;
        let d = m.typedef(owner);
        if d.flags & 0x10 != 0 {
            return None;
        }
        let members = crate::layout::fields(m, ty)?;
        if members.iter().any(|f| !f.is_static && f.width <= 0) {
            return None;
        }
        let mut fields = members.iter().filter(|f| {
            !f.is_static
                && f.offset < i64::from(offset) + 8
                && f.offset + f.width > i64::from(offset)
        });
        let field = fields.next()?;
        let crate::infer::Access::Member(object, member) = self.analysis.access(m, store, 0, 8)?
        else {
            return None;
        };
        if self.analysis.root(object) != allocated
            || member.number != field.number
            || fields.next().is_some()
            || field.offset != i64::from(offset)
            || field.width != 8
            || !same(field.ty)
        {
            return None;
        }
        let mut ctors =
            m.md.methods
                .get(d.method_start as usize..d.method_start.checked_add(d.method_count)? as usize)?
                .iter()
                .enumerate()
                .filter(|(_, f)| {
                    f.name == ".ctor" && matches!(&f.parameters[..],[p] if same(p.type_index))
                });
        let (n, ctor) = ctors.next()?;
        let id = n + d.method_start as usize;
        if ctors.next().is_some()
            || ctor.declaring_type != owner
            || !instance(m, ctor)
            || !(owner == caller
                || ctor.flags & 7 == 6
                || matches!(ctor.flags & 7, 3 | 5)
                    && m.image_of_type.get(owner as usize)?
                        == m.image_of_type.get(caller as usize)?)
            || template(m, id, base, dirty)? != offset
        {
            return None;
        }
        let ty = m.ty(ctor.parameters[0].type_index);
        Some(Forward::Inline {
            argument: format!("({ty})(object){name}"),
            steps: [site + 1, site + 2, site + 3, site + 4],
        })
    }
}
