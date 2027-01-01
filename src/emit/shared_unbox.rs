//! Recover an unbox.any *value* only when the ensuing pointer copy has
//! the exact MVAR width. Path-sensitive state keeps slot identity through
//! joins. No closure of an unknown T or type guess from the consumer.
use super::*;
use crate::graph::SP;
use crate::helpers::shared::UNBOX_ANY;
use std::collections::{HashMap, HashSet};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Action {
    Cast,
    Ignore,
    Write,
    Result,
}
pub(super) struct Plan {
    local: String,
    ty: String,
    actions: HashMap<u64, Action>,
}

#[derive(Clone, Copy, Default, Debug, Hash, PartialEq, Eq)]
enum Tag {
    #[default]
    Other,
    Method,
    Table,
    Class,
    Width,
    Added,
    Aligned,
    Zero,
    Output,
    Slot(u8),
    Payload,
    Committed,
}
use Tag::*;
#[derive(Clone, Copy, Default, Debug, Hash, PartialEq, Eq)]
enum Value {
    #[default]
    Unknown,
    Default,
    Cast,
}

#[derive(Clone, Copy, Default, Debug, Hash, PartialEq, Eq)]
struct State {
    regs: [Tag; 32],
    depth: u8,
    frame: Option<u32>,
    restored: bool,
    slots: [Value; 5],
    cast: bool,
    pending: bool,
    committed: bool,
}

struct Context<'a> {
    m: &'a Model<'a>,
    method: usize,
    variable: u32,
    returning: bool,
}

impl<'a> Context<'a> {
    // Only reference inputs, no owner type arguments, one method
    // parameter. A variable return adds its hidden result before MethodInfo.
    fn new(g: &Graph, m: &'a Model<'a>, id: usize) -> Option<(Self, State, String)> {
        let f = m.md.methods.get(id)?;
        let c = m.md.generic_containers.get(f.generic_container as usize)?;
        let p = m.md.generic_parameters.get(c.parameter_start as usize)?;
        if m.fully_shared_methods.get(id) != Some(&(0, 1))
            || !matches!(m.md.version, 29 | 31)
            || m.addresses.get(id)?.as_ref()? != &g.blocks.first()?.start
            || f.flags & 16 == 0
            || m.typedef(f.declaring_type).generic_container != -1
            || !c.is_method
            || c.owner as usize != id
            || c.parameter_count != 1
            || p.owner != f.generic_container as u32
            || p.number != 0
            || f.parameters.len() > 6
            || p.name.is_empty()
            || ident(&p.name) != p.name
            || !f.parameters.iter().all(|p| {
                m.info(p.type_index as u32)
                    .is_some_and(|t| !t.by_ref && crate::infer::reference(m, t))
            })
        {
            return None;
        }
        let t = m.info(f.return_type as u32)?;
        if t.by_ref {
            return None;
        }
        let returning = match t.kind {
            0x1e if t.data == u64::from(c.parameter_start) => true,
            _ if crate::infer::reference(m, t) => false,
            _ => return None,
        };
        let mut state = State::default();
        let mut r = f.parameters.len();
        if returning {
            state.regs[r] = Output;
            r += 1;
        }
        state.regs[r] = Method;
        Some((
            Self {
                m,
                method: id,
                variable: c.parameter_start,
                returning,
            },
            state,
            p.name.to_string(),
        ))
    }

    fn is_class(&self, slot: u32) -> bool {
        let m = self.m;
        m.native
            .method_context_class(m.image(self.method), m.md.methods[self.method].token, slot)
            .and_then(|i| m.info(i))
            .is_some_and(|t| !t.by_ref && t.kind == 0x1e && t.data == u64::from(self.variable))
    }
}

fn private(t: Tag, returning: bool) -> bool {
    matches!(t, Payload | Output | Slot(0..=1) | Committed) || returning && matches!(t, Slot(2..))
}

impl State {
    fn call(
        &mut self,
        s: &Step,
        returning: bool,
        h: Option<crate::helpers::Helper>,
    ) -> Option<Option<Action>> {
        let [x, y, z, ..] = self.regs;
        let observed = s
            .inputs
            .iter()
            .any(|&(r, _)| r < SP && private(self.regs[r as usize], returning));
        for &(r, _) in &s.outputs {
            if r < SP {
                self.regs[r as usize] = Other;
            }
        }
        if self.committed && !h.is_some_and(|h| h.name == "__stack_chk_fail") {
            return None;
        }
        if h == Some(UNBOX_ANY) {
            if y != Class
                || z != Slot(1)
                || self.depth < 1
                || private(x, returning)
                || self.pending
                || self.committed
                || self.cast && returning
            {
                return None;
            }
            self.cast = true;
            self.pending = true;
            self.slots[1] = Value::Unknown;
            self.regs[0] = Payload;
            return Some(Some(Action::Cast));
        }
        let name = h.map(|h| h.name);
        if observed && matches!(name, Some("memcpy" | "memset")) {
            if z != Width {
                return None;
            }
            let source = match (name, y) {
                (Some("memset"), Zero) if !self.pending => Value::Default,
                (Some("memcpy"), Payload) if self.pending => {
                    self.pending = false;
                    Value::Cast
                }
                (Some("memcpy"), Slot(n)) if n > 0 && returning && !self.pending => {
                    self.slots[n as usize]
                }
                _ => return None,
            };
            if source == Value::Unknown {
                return None;
            }
            let action = match x {
                Output
                    if returning
                        && !self.committed
                        && source
                            == if self.cast {
                                Value::Cast
                            } else {
                                Value::Default
                            } =>
                {
                    self.regs[0] = Committed;
                    self.committed = true;
                    Action::Result
                }
                Slot(n) if n > 0 && n <= self.depth => {
                    self.slots[n as usize] = source;
                    self.regs[0] = Slot(n);
                    if returning {
                        Action::Ignore
                    } else if n > 1 && y == Payload {
                        Action::Write
                    } else {
                        return None;
                    }
                }
                _ => return None,
            };
            return Some(Some(action));
        }
        if observed || self.pending {
            return None;
        }
        if name == Some("il2cpp_codegen_init_class") && x == Class {
            self.regs[0] = Class;
        }
        Some(None)
    }

    // Never let frame-relative addressing alias an erased dynamic slot.
    // Accept only the conventional fixed prologue before alloca and
    // frame accesses within the part reserved above the dynamic buffers.
    fn frame_access(&mut self, s: &Step) -> Option<()> {
        let w = s.ins.word;
        if w == 0x910003fd && self.frame.is_none() && self.depth == 0 {
            self.frame = Some(0);
        } else if w & 0xffc003ff == 0xd10003ff && self.frame == Some(0) && self.depth == 0 {
            self.frame = Some((w >> 10) & 0xfff);
        } else if w == 0x910003bf {
            self.restored = true;
        } else if self.frame.is_some() && s.read(29).is_some() {
            if let Some(m) = &s.ins.memory {
                if m.base != "x29"
                    || m.index.is_some()
                    || m.writeback
                    || m.offset < -i64::from(self.frame?)
                {
                    return None;
                }
            } else if w & 0xffc003e0 != 0xd10003a0 || (w >> 10) & 0xfff > self.frame? {
                return None;
            }
        } else if self.frame.is_some()
            && !self.restored
            && (s.written(29).is_some() || s.read(SP).is_some() && w & !31 != 0x910003e0)
        {
            return None;
        }
        Some(())
    }

    fn step(&mut self, s: &Step, ctx: &Context<'_>) -> Option<Option<Action>> {
        let w = s.ins.word;
        let old = self.regs;
        if matches!(s.ins.flow, Flow::Call(_) | Flow::CallIndirect) {
            let h = if let Flow::Call(pc) = s.ins.flow {
                ctx.m.helpers.get(&pc).copied()
            } else {
                None
            };
            return self.call(s, ctx.returning, h);
        }
        if s.ins.flow == Flow::Return {
            return (!self.pending && (!ctx.returning || self.committed && old[0] == Committed))
                .then_some(None);
        }
        if matches!(s.ins.flow, Flow::JumpIndirect | Flow::Trap)
            || s.ins.op == Op::Opaque && w & !31 != 0xd53bd040
        {
            return None;
        }
        self.frame_access(s)?;
        if self.pending && !matches!(s.ins.mnemonic.as_str(), "mov" | "b") {
            return None;
        }
        for &(r, _) in &s.outputs {
            if r <= SP {
                self.regs[r as usize] = Other;
            }
        }
        let d = (w & 31) as usize;
        let a = old[((w >> 5) & 31) as usize];
        let b = old[((w >> 16) & 31) as usize];
        if w & 0xffe0ffe0 == 0xaa0003e0 {
            if b == Committed {
                return None;
            }
            if d != 31 {
                self.regs[d] = if w >> 16 & 31 == 31 { Zero } else { b };
            }
        } else if w & !31 == 0x2a1f03e0 && d < 31 {
            self.regs[d] = Zero;
        } else if w & !31 == 0x910003e0 && d < 31 && d != 29 {
            if self.frame.is_none() || self.restored {
                return None;
            }
            self.regs[d] = Slot(self.depth);
        } else if w & 0xfffffc1f == 0x9100001f && matches!(a, Slot(_)) {
            if a != Slot(self.depth + 1) || self.depth >= 4 {
                return None;
            }
            self.depth += 1;
        } else if w & 0xffe0fc00 == 0xcb000000
            && d < 31
            && a == Slot(self.depth)
            && b == Aligned
            && self.depth < 4
        {
            self.regs[d] = Slot(self.depth + 1);
        } else if s
            .inputs
            .iter()
            .any(|&(r, _)| r < SP && private(old[r as usize], ctx.returning))
        {
            return None;
        } else if w & 0xfffffc00 == 0xf9401c00 && d < 31 && a == Method {
            self.regs[d] = Table;
        } else if w & 0xffc00000 == 0xf9400000
            && d < 31
            && a == Table
            && ctx.is_class(w >> 10 & 4095)
        {
            self.regs[d] = Class;
        } else if w & 0xfffffc00 == 0xb940fc00 && d < 31 && a == Class {
            self.regs[d] = Width;
        } else if w & 0xfffffc00 == 0x91003c00 && d < 31 && a == Width {
            self.regs[d] = Added;
        } else if w & 0xfffffc00 == 0x927c7000 && d < 31 && a == Added {
            self.regs[d] = Aligned;
        } else if self.depth != 0 && s.read(SP).is_some() {
            return None;
        } else if self.depth != 0 && s.written(SP).is_some() {
            if w != 0x910003bf {
                return None;
            }
            self.depth = 0;
        }
        Some(None)
    }
}

impl Plan {
    pub(super) fn prove(g: &Graph, m: &Model<'_>, id: usize, decls: &mut String) -> Option<Self> {
        if g.blocks.len() > 512
            || g.steps.len() > 4096
            || !g
                .steps
                .iter()
                .any(|s| matches!(s.ins.flow,Flow::Call(pc)if m.helpers.get(&pc)==Some(&UNBOX_ANY)))
        {
            return None;
        }
        let (ctx, init, ty) = Context::new(g, m, id)?;
        let mut visited = HashSet::new();
        let mut actions = HashMap::new();
        let mut pending = vec![(0usize, init)];
        let mut returns = false;
        while let Some((b, mut state)) = pending.pop() {
            if !visited.insert((b, state)) {
                continue;
            }
            if visited.len() > 2048 {
                return None;
            }
            let block = &g.blocks[b];
            for step in &g.steps[block.ops.clone()] {
                let act = state.step(step, &ctx)?;
                if matches!(act, Some(Action::Ignore | Action::Write))
                    && step.written(0).is_some_and(|x| g.uses[x as usize] != 0)
                {
                    return None;
                }
                if matches!(step.ins.flow, Flow::Call(_))
                    && actions
                        .insert(step.ins.pc, act)
                        .is_some_and(|prev| prev != act)
                {
                    return None;
                }
                returns |= step.ins.flow == Flow::Return;
            }
            for e in &block.edges {
                pending.push((*g.index.get(e)?, state));
            }
        }
        let actions: HashMap<_, _> = actions
            .into_iter()
            .filter_map(|(pc, a)| Some((pc, a?)))
            .collect();
        if !returns || !actions.values().any(|&a| a == Action::Cast) {
            return None;
        }
        let mut local = "__unboxed".to_string();
        while m.signature(id).contains(&local) {
            local.push('_');
        }
        let _ = writeln!(decls, "    {ty} {local} = default;");
        Some(Self { local, ty, actions })
    }
}

impl Writer<'_> {
    pub(super) fn shared_value(&mut self, s: &Step, c: &mut Code) -> Option<()> {
        let p = self.shared_unbox.as_ref()?;
        let action = *p.actions.get(&s.ins.pc)?;
        let local = p.local.clone();
        match action {
            Action::Cast => {
                let value = self.get(s, 0);
                c.body
                    .push(format!("{local} = ({})(object)({value});", p.ty));
                self.values[s.written(0)? as usize] = local;
            }
            Action::Write => {
                let dest = self.get(s, 0);
                let ty = &p.ty;
                c.body
                    .push(format!("Native.ByRef<{ty}>((nint)({dest})) = {local};"));
            }
            Action::Result => {
                let ty = p.ty.clone();
                self.assign_value(s, 0, local, Some(&ty), c);
            }
            Action::Ignore => {}
        }
        Some(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::helpers::Helper;
    const COPY: Helper = Helper::new("memcpy", 3, true);
    const CLEAR: Helper = Helper::new("memset", 3, true);
    fn call(
        s: &mut State,
        returning: bool,
        h: Option<Helper>,
        args: [Tag; 3],
    ) -> Option<Option<Action>> {
        let bytes = [0x94000040_u32, 0xd65f03c0]
            .into_iter()
            .flat_map(u32::to_le_bytes)
            .collect::<Vec<_>>();
        let g = Graph::build(0x1000, &bytes, |_| 7, 1).unwrap();
        s.regs[..3].copy_from_slice(&args);
        s.call(&g.steps[0], returning, h)
    }
    #[test]
    fn fixed_frame_cannot_reach_dynamic_slot() {
        let bytes = [
            0x910003fd_u32,
            0xd10043ff,
            0xf85f83a9,
            0xf85e83a8,
            0xd65f03c0,
        ]
        .into_iter()
        .flat_map(u32::to_le_bytes)
        .collect::<Vec<_>>();
        let g = Graph::build(0x1000, &bytes, |_| 7, 1).unwrap();
        let mut s = State::default();
        for step in &g.steps[..3] {
            assert_eq!(s.frame_access(step), Some(()));
        }
        assert_eq!(s.frame_access(&g.steps[3]), None);
    }

    #[test]
    fn typed_copy_preserves_paths_and_width() {
        let mut s = State {
            depth: 2,
            ..State::default()
        };
        assert_eq!(
            call(&mut s, true, Some(CLEAR), [Slot(2), Zero, Width]),
            Some(Some(Action::Ignore))
        );
        let mut fallback = s;
        assert_eq!(
            call(&mut fallback, true, Some(COPY), [Output, Slot(2), Width]),
            Some(Some(Action::Result))
        );
        assert_eq!(
            call(&mut s, true, Some(UNBOX_ANY), [Other, Class, Slot(1)]),
            Some(Some(Action::Cast))
        );
        let mut wrong = s;
        assert_eq!(
            call(&mut wrong, true, Some(COPY), [Output, Payload, Aligned]),
            None
        );
        assert_eq!(call(&mut wrong, true, None, [Other; 3]), None);
        assert_eq!(
            call(&mut s, true, Some(COPY), [Output, Payload, Width]),
            Some(Some(Action::Result))
        );
        assert!(s.committed);
    }
    #[test]
    fn scratch_cannot_escape_or_alias_live_generic() {
        let mut s = State {
            depth: 2,
            ..State::default()
        };
        for args in [
            [Other, Class, Slot(2)],
            [Other, Table, Slot(1)],
            [Slot(1), Class, Slot(1)],
        ] {
            assert_eq!(call(&mut s, false, Some(UNBOX_ANY), args), None);
        }
        assert_eq!(call(&mut s, false, None, [Other, Slot(1), Other]), None);
        assert_eq!(
            call(&mut s, true, Some(COPY), [Output, Slot(2), Width]),
            None
        );
        assert_eq!(
            call(&mut s, false, Some(UNBOX_ANY), [Other, Class, Slot(1)]),
            Some(Some(Action::Cast))
        );
        assert_eq!(
            call(&mut s, false, Some(COPY), [Slot(2), Payload, Width]),
            Some(Some(Action::Write))
        );
        assert_eq!(
            call(&mut s, false, Some(COPY), [Slot(2), Payload, Width]),
            None
        );
    }
}
