//! An immediately preceding 16-byte shape write proves both lengths for a
//! rank-two array. Keep the original write: other frame aliases can still
//! observe the buffer after allocation, including on an exceptional path.
use super::*;
use crate::graph::SP;
use crate::stack::Action;

#[derive(Clone, Copy, Debug, PartialEq)]
enum Shape {
    Pair,
    Vector,
}

fn shape(g: &Graph, at: usize, rank: u8) -> Option<Shape> {
    let first = at.checked_sub(1)?;
    let [addr, store, call] = g.steps.get(first..=at + 1)? else {
        return None;
    };
    let mem = store.ins.memory.as_ref()?;
    if rank != 2
        || !matches!(call.ins.flow, Flow::Call(_))
        || addr.ins.pc.checked_add(4)? != store.ins.pc
        || store.ins.pc.checked_add(4)? != call.ins.pc
        || g.index.contains_key(&store.ins.pc)
        || g.index.contains_key(&call.ins.pc)
        || store.written(MEM)? != call.read(MEM)?
        || addr.written(1)? != call.read(1)?
        || addr.read(SP)? != store.read(SP)?
        || addr.ins.word & 0xffc003ff != 0x910003e1
        || mem.base != "sp"
        || mem.index.is_some()
        || mem.writeback
        || mem.post_index
        || mem.offset != i64::from((addr.ins.word >> 10) & 4095)
        || mem.offset % 8 != 0
    {
        return None;
    }
    match (
        store.ins.mnemonic.as_str(),
        crate::stack::layout(&store.ins)?,
    ) {
        ("stp", (8, 2))
            if store.ins.operands[0].starts_with('x') && store.ins.operands[1].starts_with('x') =>
        {
            Some(Shape::Pair)
        }
        ("str", (16, 1)) if store.ins.operands[0].starts_with('q') => Some(Shape::Vector),
        _ => None,
    }
}

fn lengths(raw: u128) -> Option<[String; 2]> {
    Some([
        i32::try_from(raw as u64).ok()?.to_string(),
        i32::try_from(raw >> 64).ok()?.to_string(),
    ])
}

// The native index is a physical offset. A non-zero lower bound
// must be added to obtain the corresponding managed subscript.
pub(super) fn first_row(id: Id, column: i64) -> String {
    let v = format!("__shape{id}");
    let delta = if column == 0 {
        String::new()
    } else {
        format!(" + {column}")
    };
    format!("{v}[{v}.GetLowerBound(0), {v}.GetLowerBound(1){delta}]")
}
impl Writer<'_> {
    pub(super) fn dimension(&mut self, s: &Step, c: &mut Code) -> Option<()> {
        use crate::semantic::array::dimensions::Dimension;
        match *self.analysis.dimensions.ops.get(&s.ins.pc)? {
            Dimension::Bounds { array, shape, ty } => {
                let name = self.model.source_type(ty);
                let v = guarded(self.values.get(array as usize)?);
                let _ = writeln!(self.decls, "    {name}[,] __shape{shape};");
                c.body.push(format!("__shape{shape} = ({name}[,])(object){v} ?? throw new System.NullReferenceException();"));
            }
            Dimension::Length { shape, axis } => {
                self.assign_value(
                    s,
                    (s.ins.word & 31) as Reg,
                    format!("__shape{shape}.GetLength({axis})"),
                    Some("int"),
                    c,
                );
            }
        }
        Some(())
    }

    pub(super) fn write_dimensions(&mut self, s: &Step, c: &mut Code) -> Option<()> {
        let call = self.g.steps.get(self.at + 1)?;
        let Flow::Call(addr) = call.ins.flow else {
            return None;
        };
        if *self.model.helpers.get(&addr)? != crate::helpers::RECTANGULAR
            || self.g.steps[self.at].ins.pc != s.ins.pc
        {
            return None;
        }
        let t = self.fixed_class(call.read(0)?)?;
        let ty = self.model.info(u32::try_from(t).ok()?)?;
        if ty.kind != 0x14 || ty.by_ref {
            return None;
        }
        let rank = self.model.native.bytes_at(ty.data.checked_add(8)?, 1)?[0];
        let kind = shape(self.g, self.at, rank)?;
        let element = self
            .model
            .native
            .type_at(self.model.native.pointer(ty.data)?)?;
        let name = self.model.public_name(element)?;
        let (base, ranks) = arrays::allocation_parts(&name);
        let offset = *self.stack.get(&s.ins.pc)?;
        if offset > -16
            || offset % 8 != 0
            || self.stack.action(s.ins.pc, 0) != Action::Keep
            || kind == Shape::Pair && self.stack.action(s.ins.pc, 1) != Action::Keep
        {
            return None;
        }
        let mut dim = [String::new(), String::new()];
        match kind {
            Shape::Vector => {
                dim = if let Some(raw) = self.constants.stored_bits(s, 0) {
                    lengths(raw)?
                } else {
                    // An opaque NEON producer is not necessarily represented
                    // by UInt128. Read its two stored native words in order.
                    [offset, offset + 8]
                        .map(|o| format!("checked((int)Native.StackRead_ldr8({o}))"))
                };
                c.body.push(format!(
                    "Native.StackWrite16({offset}, {});",
                    self.stored_value(s, 0, 16)
                ));
            }
            Shape::Pair => {
                for (n, length) in dim.iter_mut().enumerate() {
                    let value = self.stored_value(s, n, 8);
                    let saved = if let Some(raw) = self
                        .constants
                        .stored_bits(s, n)
                        .filter(|v| *v <= i32::MAX as u128)
                    {
                        *length = raw.to_string();
                        value
                    } else {
                        // Freeze each non-constant at its original store so no
                        // load, conversion or call is evaluated a second time.
                        let local = format!("__dimension_{}_{n}", s.ins.pc);
                        let _ = writeln!(self.decls, "    long {local};");
                        c.body
                            .push(format!("{local} = unchecked((long)({value}));"));
                        *length = format!("checked((int){local})");
                        local
                    };
                    c.body.push(format!(
                        "Native.StackWrite8({}, {saved});",
                        offset + n as i64 * 8
                    ));
                }
            }
        }
        self.rectangular = Some((
            call.ins.pc,
            t,
            format!("new {base}[{}, {}]{ranks}", dim[0], dim[1]),
        ));
        Some(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    fn candidate(ins: &[u32], rank: u8) -> Option<Shape> {
        let bytes = ins
            .iter()
            .copied()
            .chain([0x94000040, 0xd65f03c0])
            .flat_map(u32::to_le_bytes)
            .collect::<Vec<_>>();
        let g = Graph::build(0x1000, &bytes, |_| 3, 1).unwrap();
        shape(&g, ins.len() - 1, rank)
    }
    #[test]
    fn exact_two_word_shape_is_tied_to_one_frame_version() {
        let a = 0x910083e1;
        let p = 0xa90227e8;
        let q = 0x3d800be0;
        assert_eq!(candidate(&[a, p], 2), Some(Shape::Pair));
        assert_eq!(candidate(&[a, q], 2), Some(Shape::Vector));
        for rank in [0, 1, 3, 33] {
            assert_eq!(candidate(&[a, p], rank), None);
        }
        for other in [a + 4, a + 32, a + 8192] {
            assert_eq!(candidate(&[other, p], 2), None);
        }
        for store in [
            0x290427e8, 0x3d800fe0, 0xf90013e8, 0xa90227c8, 0xad0127e8, 0x6d0227e8,
        ] {
            assert_eq!(candidate(&[a, store], 2), None);
        }
        for middle in [0x390087e8, 0xd10043ff, 0x94000030, 0x14000001] {
            assert_eq!(candidate(&[a, p, middle], 2), None);
        }
        assert_eq!(lengths(8u128 << 64 | 5), Some(["5".into(), "8".into()]));
        for bad in [1 << 31, 1 << 95, u128::MAX] {
            assert!(lengths(bad).is_none());
        }
    }
}
