//! Inline reads of proven readonly floating aggregates can be scattered or
//! packed into a D/Q register. Keep the original load and store positions.
//! An unobserved carrier is only a copy when it reaches a single store of
//! the same width and field layout in this block.
mod setter;
use super::*;
use crate::graph::{MEM, V0};

#[derive(Clone, Copy)]
pub(crate) struct Transfer {
    pub pc: u64,
    destination: Destination,
}

#[derive(Clone, Copy)]
enum Destination {
    Parameter(Id),
    Property(usize),
    Field { receiver: Option<i32>, field: usize },
}

impl Transfer {
    // The destination object may have been loaded between the source
    // read and the store. Resolve it at the store, even for a partial copy.
    pub(crate) fn destination(
        self,
        m: &Model<'_>,
        object: impl FnOnce() -> String,
        param: impl FnOnce(Id) -> String,
    ) -> String {
        match self.destination {
            Destination::Parameter(id) => param(id),
            Destination::Property(p) => format!("this.{}", m.md.properties[p].name),
            Destination::Field { receiver, field } => {
                let field = crate::model::ident(&m.md.fields[field].name);
                if let Some(ty) = receiver {
                    let name = m.source_type(ty);
                    format!("(({name})(object)({})).{field}", object())
                } else {
                    format!("this.{field}")
                }
            }
        }
    }
}

fn writable_parameter(t: crate::native::TypeInfo, owner: u32) -> bool {
    t.by_ref && t.attributes & 1 == 0 && t.kind == 0x11 && t.definition == Some(owner)
}

// A snapshot is scoped to adjacent, disjoint pieces of the same static
// field. Never forward across another access, block or memory version.
#[derive(Clone, Copy)]
struct Snapshot {
    step: usize,
    base: Id,
    property: usize,
    memory: Id,
    mask: u8,
    pc: u64,
    first: Id,
}

impl Snapshot {
    fn join(mut self, previous: Option<Self>) -> Self {
        if let Some(p) = previous
            && p.step + 1 == self.step
            && self.base == p.base
            && self.property == p.property
            && self.memory == p.memory
            && self.mask & p.mask == 0
        {
            self.pc = p.pc;
            self.first = p.first;
            self.mask |= p.mask;
        }
        self
    }
}

fn footprint(offset: i64, bytes: i64, count: usize, size: u8) -> Option<(u8, u8)> {
    if !(2..=4).contains(&size)
        || !matches!((bytes, count), (4, 1 | 2) | (8 | 16, 1))
        || offset < 0
        || offset % 4 != 0
    {
        return None;
    }
    let first = u8::try_from(offset / 4).ok()?;
    let n = (bytes / 4) as u8 * count as u8;
    (first.checked_add(n)? <= size).then(|| (first, ((1u8 << n) - 1) << first))
}

fn plain(s: &Step) -> bool {
    s.ins
        .memory
        .as_ref()
        .is_some_and(|mem| !mem.writeback && !mem.post_index && mem.index.is_none())
}

fn transfer<'a>(g: &Graph, load: &Step, rest: &'a [Step]) -> Option<&'a Step> {
    let operand = load.ins.operands.first()?;
    let r = reg(operand)?;
    let value = load.written(r)?;
    if !plain(load)
        || !operand.starts_with(['d', 'q'])
        || !matches!(load.ins.mnemonic.as_str(), "ldr" | "ldur")
        || g.uses[value as usize] != 1
    {
        return None;
    }
    for store in rest.iter().take(20) {
        if store.ins.flow != Flow::Next || g.index.contains_key(&store.ins.pc) {
            return None;
        }
        if store.read(r) == Some(value) {
            return (matches!(store.ins.mnemonic.as_str(), "str" | "stur")
                && plain(store)
                && store.ins.operands.first()? == operand)
                .then_some(store);
        }
    }
    None
}

// Additional demands are local to static snapshots. An S store observes
// precisely the low 32 bits. For calls, never duplicate a vote that the
// general scalar census can already derive from a direct prototype.
fn scalar_consumers(a: &Analysis, g: &Graph, m: &Model<'_>, method: usize) -> HashMap<Id, u8> {
    let mut uses = Vec::new();
    for s in &g.steps {
        if matches!(s.ins.mnemonic.as_str(), "str" | "stur" | "stp") {
            if let Some((4, count)) = stack::layout(&s.ins) {
                let mut seen = None;
                for op in s.ins.operands.iter().take(count) {
                    if op.starts_with('s')
                        && let Some(id) = reg(op).and_then(|r| s.read(r))
                        && Some(id) != seen
                    {
                        uses.push((id, 32));
                        seen = Some(id);
                    }
                }
            }
            continue;
        }
        match s.ins.flow {
            Flow::Call(pc) | Flow::Jump(pc)
                if !g.index.contains_key(&pc)
                    && (m.unique(pc).is_none() || m.outgoing_stack(pc) != Some(0)) => {}
            Flow::CallIndirect | Flow::JumpIndirect => {}
            _ => continue,
        }
        // A spill later in the signature does not invalidate earlier HFA
        // registers. Conversely, an open argument that might occupy FP
        // lanes invalidates every subsequent position in the signature.
        let specialized = a.specialized.get(&s.ins.pc).map(|(sig, _)| sig);
        let direct = match s.ins.flow {
            Flow::Call(pc) | Flow::Jump(pc) if !m.helpers.contains_key(&pc) => m.unique(pc),
            _ => None,
        };
        let bound = direct
            .or_else(|| a.calls.get(&s.ins.pc).copied())
            .and_then(|i| m.md.methods.get(i));
        let Some(sig) = specialized.or(bound) else {
            continue;
        };
        if specialized.is_none()
            && !sig.parameters.iter().all(|p| {
                let ty = p.type_index;
                m.info(ty as u32).is_some_and(|t| {
                    t.by_ref
                        || reference(m, t)
                        || matches!(t.kind, 2..=13 | 0x18 | 0x19)
                        || m.hfa(ty).is_some()
                        || crate::layout::method_reference(m, sig.generic_container, t)
                            == Some(true)
                })
            })
        {
            continue;
        }
        m.layout(sig, |i, r| {
            let ty = sig.parameters[i].type_index;
            if !(V0..V0 + 8).contains(&r) || m.info(ty as u32).is_none_or(|v| v.by_ref) {
                return;
            }
            if let Some((32, n)) = m.hfa(ty)
                && r + n <= V0 + 8
            {
                for lane in r..r + n {
                    if let Some(id) = s.read(lane) {
                        uses.push((id, 32));
                    }
                }
            }
        });
    }
    if uses.is_empty() {
        return HashMap::new();
    }
    crate::graph::scalar::scalar_views_with(g, m, method, uses)
}

impl Analysis {
    fn snapshot_store(
        &self,
        m: &Model<'_>,
        method: usize,
        s: &Step,
        owner: u32,
        lane: u8,
        bytes: i64,
    ) -> Option<Transfer> {
        let f = m.md.methods.get(method)?;
        let (root, off) = self.fixed_location(s)?;
        let direct = self.root(s.read(reg(&s.ins.memory.as_ref()?.base)?)?) == root;
        let own = root == 0 && f.flags & 16 == 0;
        if !own
            && root < 8
            && direct
            && off == 4 * i64::from(lane)
            && crate::specialize::register_call(m, f)
            && m.abi_inputs(f).any(|(r, recv, ty)| {
                !recv
                    && Id::from(r) == root
                    && m.info(ty as u32)
                        .is_some_and(|t| writable_parameter(t, owner))
            })
        {
            return Some(Transfer {
                pc: s.ins.pc,
                destination: Destination::Parameter(root),
            });
        }
        let ty = self.ty(root)?;
        let t = m.info(ty as u32)?;
        let def = t.definition?;
        let d = m.typedef(def);
        if !reference(m, t)
            || d.generic_container >= 0
            || d.flags & 0x30 != 0
            || d.byval_type != ty && own
            || own && def != f.declaring_type
            || !own
                && (!direct
                    || t.kind != 0x12
                    || m.closed_type(ty).is_none()
                    || self.spilled_values.contains(&root))
            || off < 16
            || off.checked_add(bytes)? > i64::from(m.boxed_size(def)?)
        {
            return None;
        }
        let part = container(fields(m, ty)?, off, bytes)?;
        let meta = m.md.fields.get(part.number)?;
        let info = m.info(meta.type_index as u32)?;
        if part.number < d.field_start as usize
            || part.number >= d.field_start.checked_add(d.field_count)? as usize
            || meta.name.is_empty()
            || part.ty != meta.type_index
            || info.attributes & 0x70 != 0
            || !own && info.attributes & 7 != 6
            || info.kind != 0x11
            || info.by_ref
            || info.definition != Some(owner)
            || part.offset.checked_add(4 * i64::from(lane))? != off
            || !crate::layout::complete_value(m, info, part.width)
        {
            return None;
        }
        let destination = if crate::model::ident(&meta.name) == meta.name {
            Destination::Field {
                receiver: (!own).then_some(ty),
                field: part.number,
            }
        } else if own && lane == 0 && part.width == bytes {
            Destination::Property(setter::property(m, method, part)?)
        } else {
            return None;
        };
        Some(Transfer {
            pc: s.ins.pc,
            destination,
        })
    }

    pub(super) fn track_fragments(
        &mut self,
        g: &Graph,
        m: &Model<'_>,
        method: usize,
        facts: &Facts,
        compatible: impl Fn(Id, u8) -> bool,
    ) {
        let views = std::cell::OnceCell::new();
        let caller = m.md.methods[method].declaring_type;
        for block in &g.blocks {
            let mut prev = None;
            for i in block.ops.clone() {
                let s = &g.steps[i];
                if s.ins.op != Op::Load
                    || !matches!(s.ins.mnemonic.as_str(), "ldr" | "ldur" | "ldp")
                    || !s
                        .ins
                        .operands
                        .first()
                        .is_some_and(|v| v.starts_with(['s', 'd', 'q']))
                    || self.static_reads.contains_key(&s.ins.pc)
                    || !plain(s)
                {
                    continue;
                }
                let Some((bytes, count @ 1..=2)) = stack::layout(&s.ins) else {
                    continue;
                };
                let Some((base, offset)) = self.fixed_location(s) else {
                    continue;
                };
                let Tag::Statics(ty) = self.tags[base as usize] else {
                    continue;
                };
                let Some(src) = self.loads.get(&base) else {
                    continue;
                };
                if src.index.is_some()
                    || Some(src.offset) != statics_offset(m.md.version)
                    || facts.classes.get(&src.root) != Some(&ty)
                {
                    continue;
                }
                let Some(&slot) = facts.class_slots.get(&src.root) else {
                    continue;
                };
                let Some(f) = fields(m, ty).and_then(|fs| {
                    super::super::nested::enclosing(fs, offset, bytes * count as i64, true)
                }) else {
                    continue;
                };
                let Some((owner, property, parts, lanes)) =
                    Self::static_projection(m, ty, slot, f.offset, 4, caller)
                else {
                    continue;
                };
                let Some((lane, mask)) = offset
                    .checked_sub(f.offset)
                    .and_then(|start| footprint(start, bytes, count, lanes))
                else {
                    continue;
                };
                let Some(group) = reg(&s.ins.operands[0]).and_then(|r| s.written(r)) else {
                    continue;
                };
                let Some(memory) = s.read(MEM) else { continue };
                let mut read = Read {
                    owner,
                    property,
                    pc: s.ins.pc,
                    group,
                    lane,
                    first: parts[lane as usize],
                    second: None,
                    transfer: None,
                };
                if bytes == 4 {
                    if count == 2 && s.ins.operands[0] == s.ins.operands[1]
                        || !s.ins.operands[..count].iter().all(|v| {
                            v.starts_with('s')
                                && reg(v).and_then(|r| s.written(r)).is_some_and(|id| {
                                    compatible(id, 32)
                                        || views
                                            .get_or_init(|| scalar_consumers(self, g, m, method))
                                            .get(&id)
                                            == Some(&32)
                                })
                        })
                    {
                        continue;
                    }
                    if count == 2 {
                        read.second = Some(parts[lane as usize + 1]);
                    }
                } else {
                    let Some(store) = transfer(g, s, &g.steps[i + 1..block.ops.end]) else {
                        continue;
                    };
                    let Some(copy) = self.snapshot_store(m, method, store, owner, lane, bytes)
                    else {
                        continue;
                    };
                    read.transfer = Some(copy);
                    if bytes != i64::from(lanes) * 4 {
                        // A whole value may have readonly members. A partial
                        // store must be allowed to update each touched leaf.
                        let second = parts[lane as usize + 1];
                        if [read.first, second].iter().any(|leaf| {
                            m.info(leaf.ty as u32)
                                .is_none_or(|t| t.attributes & 0x77 != 6)
                        }) {
                            continue;
                        }
                        read.second = Some(second);
                    }
                }
                let snapshot = Snapshot {
                    step: i,
                    base,
                    property,
                    memory,
                    mask,
                    pc: read.pc,
                    first: read.group,
                }
                .join(prev);
                read.pc = snapshot.pc;
                read.group = snapshot.first;
                prev = Some(snapshot);
                self.static_reads.insert(s.ins.pc, read);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn footprint_is_aligned_and_inside_a_single_record() {
        assert_eq!(footprint(0, 16, 1, 4), Some((0, 15)));
        assert_eq!(footprint(4, 8, 1, 3), Some((1, 6)));
        assert_eq!(footprint(8, 4, 1, 3), Some((2, 4)));
        assert_eq!(footprint(4, 4, 2, 3), Some((1, 6)));
        for (offset, bytes, count, size) in [
            (-4, 4, 1, 4),
            (2, 4, 1, 4),
            (4, 16, 1, 4),
            (4, 8, 1, 2),
            (0, 16, 1, 3),
            (4, 4, 2, 2),
            (0, 8, 2, 4),
            (i64::MAX - 3, 4, 1, 4),
            (0, 4, 1, 1),
        ] {
            assert_eq!(footprint(offset, bytes, count, size), None);
        }
    }

    #[test]
    fn adjacent_fragments_share_only_disjoint_lanes_of_one_snapshot() {
        let original = Snapshot {
            step: 3,
            base: 42,
            property: 7,
            memory: 65,
            mask: 3,
            pc: 0xc,
            first: 90,
        };
        let next = Snapshot {
            step: 4,
            mask: 4,
            pc: 0x10,
            first: 91,
            ..original
        };
        let merged = next.join(Some(original));
        assert_eq!((merged.mask, merged.first, merged.pc), (7, 90, 0xc));
        for changed in [
            Snapshot { step: 5, ..next },
            Snapshot { base: 2, ..next },
            Snapshot {
                property: 9,
                ..next
            },
            Snapshot { memory: 99, ..next },
            Snapshot { mask: 2, ..next },
        ] {
            let separate = changed.join(Some(original));
            assert_eq!((separate.first, separate.pc), (91, 0x10));
        }
    }

    #[test]
    fn packed_transfer_needs_one_store_of_the_exact_width_and_register() {
        fn accepts(words: &[u32]) -> bool {
            let bytes = words
                .iter()
                .flat_map(|w| w.to_le_bytes())
                .collect::<Vec<_>>();
            let g = Graph::build(0x1000, &bytes, |_| 0, 0).unwrap();
            transfer(&g, &g.steps[0], &g.steps[1..]).is_some()
        }
        let d = 0xfd400100; // ldr d0,[x8]
        let q = 0x3dc00100; // ldr q0,[x8]
        let store = 0xfd000800; // str d0,[x0,#16]
        let wide = 0x3d800400; // str q0,[x0,#16]
        let ret = 0xd65f03c0;
        assert!(accepts(&[d, store, ret]));
        assert!(accepts(&[q, wide, ret]));
        assert!(accepts(&[d, 0xb9001409, store, ret])); // another independent store
        for words in [
            vec![q, store, ret],
            vec![d, wide, ret],
            vec![d, store | 1, ret],
            vec![d, store, store, ret],
            vec![d, 0x94000004, store, ret],
            vec![d, 0x14000001, store, ret],
            vec![d, 0x1e202801, store, ret],
            vec![d, 0xfc008400, ret],     // str d0, [x0],#8
            vec![0xfc408500, store, ret], // ldr d0,[x8],#8
        ] {
            assert!(!accepts(&words), "{words:x?}");
        }
    }
}

#[test]
fn mutable_snapshot_target_requires_exact_managed_parameter() {
    use crate::native::TypeInfo;
    let mut t = TypeInfo {
        kind: 0x11,
        by_ref: true,
        attributes: 0,
        definition: Some(5),
        data: 5,
    };
    assert!(writable_parameter(t, 5));
    t.attributes = 2;
    assert!(writable_parameter(t, 5));
    t.attributes = 1;
    assert!(!writable_parameter(t, 5));
    t.attributes = 0;
    t.by_ref = false;
    assert!(!writable_parameter(t, 5));
    t.by_ref = true;
    assert!(!writable_parameter(t, 6));
    t.kind = 0x15;
    assert!(!writable_parameter(t, 5));
}
