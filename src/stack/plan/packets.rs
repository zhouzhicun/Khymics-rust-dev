//! Recover complete floating-point arguments that overflow AAPCS64's SIMD
//! bank. A separate local captures each lane at its original store. This
//! keeps argument evaluations ordered even across repeated uses of [SP].
use super::*;
use crate::graph::Step;

struct Spill {
    index: usize,
    ty: i32,
    offset: i64,
    width: i64,
    fields: Vec<String>,
}

// Only a fully known overflow layout can bound the stack area the call
// may observe. Even when an individual lane is unknown, unrelated local
// spills above this window can still be promoted by the footprint pass.
pub(super) fn window(m: &Model<'_>, a: &Analysis, step: &Step) -> Option<i64> {
    let spills = signature(m, a, step)?;
    let last = spills.last()?;
    Some(last.offset + ((last.width * last.fields.len().max(1) as i64 + 7) & !7))
}

// Exclude generic, unresolved, and partially measured signatures.
// Reserve a general-purpose register for IL2CPP's trailing MethodInfo.
fn signature(m: &Model<'_>, a: &Analysis, step: &Step) -> Option<Vec<Spill>> {
    let Flow::Call(t) = step.ins.flow else {
        return None;
    };
    let id = m.unique(t)?;
    let f = &m.md.methods[id];
    if m.helpers.contains_key(&t)
        || a.specialized.contains_key(&step.ins.pc)
        || f.generic_container >= 0
        || m.typedef(f.declaring_type).generic_container >= 0
        || f.name.starts_with('.')
        || f.parameters.len() > 64
        || m.param_mask(f) & (1 << 7) != 0
        || m.addresses.get(id) != Some(&Some(t))
        || f.flags & 0x2400 != 0
    {
        return None;
    }
    let mut spills = Vec::new();
    let mut offset = 0;
    for (index, (r, _, ty)) in m
        .abi_inputs(f)
        .filter(|(_, receiver, _)| !*receiver)
        .enumerate()
    {
        let info = m.info(ty as u32)?;
        if info.by_ref {
            return None;
        }
        if r != u8::MAX {
            if !(matches!(info.kind, 2..=14 | 0x1c)
                || crate::infer::reference(m, info) && crate::layout::closed_element(m, info)
                || crate::infer::enum_storage(m, ty).is_some()
                || m.hfa(ty).is_some())
            {
                return None;
            }
            continue;
        }
        let (width, fields) = match info.kind {
            12 => (4, Vec::new()),
            13 => (8, Vec::new()),
            0x11 => {
                let (bits, _) = m.hfa(ty)?;
                (i64::from(bits / 8), m.writable_hfa_members(ty, true)?)
            }
            _ => return None,
        };
        let bytes = width * fields.len().max(1) as i64;
        spills.push(Spill {
            index,
            ty,
            offset,
            width,
            fields,
        });
        offset += (bytes + 7) & !7;
    }
    Some(spills)
}

// Only integer immediates, vector immediates and their SSA-preserving
// copies may be split into multiple FP lanes. Never reinterpret a live
// integer argument numerically, or move a memory read to the call.
fn constants(g: &Graph) -> crate::fold::Constants {
    let mut db = crate::fold::Constants::default();
    for s in &g.steps {
        if matches!(
            s.ins.mnemonic.as_str(),
            "mov" | "movz" | "movn" | "movk" | "movi" | "fmov"
        ) && let Some(r) = s.ins.operands.first().and_then(|v| reg(v))
        {
            db.fold(s, r);
        }
    }
    db
}

impl Scan {
    // No escape and no unknown consumer of the outgoing area. For every
    // call, each reaching write must be found in the same block and
    // occur in the exact memory-SSA chain ending at the call.
    pub(super) fn float_packets(
        &self,
        g: &Graph,
        m: &Model<'_>,
        a: &Analysis,
        p: &mut Plan,
        views: &views::Views,
        sp: i64,
    ) -> Option<()> {
        if self.outgoing_end.is_some() || self.unbounded.len() > 512 {
            return None;
        }
        let mut checked = HashMap::new();
        let mut captures = Vec::new();
        let mut literals = Vec::new();
        let bits = std::cell::OnceCell::new();
        let mut args = Vec::new();
        for &i in &self.unbounded {
            let call = &g.steps[i];
            if borrow::register_only(call, m, a) {
                continue;
            }
            let block = g.blocks.partition_point(|b| b.ops.end <= i);
            for spill in signature(m, a, call)? {
                let key = (call.ins.pc, spill.index);
                if p.arguments.contains_key(&key) {
                    return None;
                }
                let mut members = Vec::new();
                let count = spill.fields.len().max(1);
                let mut n = 0;
                while n < count {
                    let offset = spill.offset + spill.width * n as i64;
                    // Only the low D half of V8..V15 is preserved by calls.
                    // Never turn an earlier Q value into a packed constant.
                    let (site, lanes) = [1, 2]
                        .into_iter()
                        .filter(|&k| k <= count - n && k as i64 * spill.width <= 8)
                        .find_map(|k| {
                            Some((
                                outgoing::producer(g, block, i, offset, spill.width * k as i64)?,
                                k,
                            ))
                        })?;
                    let width = spill.width * lanes as i64;
                    let store = &g.steps[site.i];
                    let pc = store.ins.pc;
                    let start = sp + offset;
                    let slot = self.slots.get(&start)?;
                    let scalar = if spill.width == 4 { "float" } else { "double" };
                    if slot.blocked
                        || slot.end != start + width
                        || p.get(&pc)?.checked_add(site.n as i64 * width)? != start
                        || !matches!(p.action(pc, site.n), Action::Keep | Action::Argument { .. })
                    {
                        return None;
                    }
                    // The same outgoing slot may serve many distinct calls.
                    // Inspect all its readers and SSA producers just once.
                    let (read, typed) = *checked.entry(start).or_insert_with(|| {
                        let read = slot.sites.iter().any(|s| s.load(g));
                        let ty = if views.matches(g, slot) {
                            views.scalar(g, slot)
                        } else {
                            None
                        };
                        (read, ty)
                    });
                    if read {
                        return None;
                    }
                    if lanes == 1 && typed == Some(scalar) {
                        let k = p.locals + captures.len();
                        captures.push(((pc, site.n), scalar));
                        members.push(format!("__stack{k}"));
                    } else {
                        let bits = bits
                            .get_or_init(|| constants(g))
                            .stored_bits(store, site.n)?;
                        for lane in 0..lanes {
                            members.push(crate::fold::Constants::float_literal(
                                bits >> (spill.width * 8 * lane as i64),
                                spill.width,
                            )?);
                        }
                        literals.push((pc, site.n));
                    }
                    n += lanes;
                }
                for (value, name) in members.iter_mut().zip(&spill.fields) {
                    *value = format!("{name} = {value}");
                }
                let value = if spill.fields.is_empty() {
                    members.pop()?
                } else {
                    format!("new {} {{ {} }}", m.ty(spill.ty), members.join(", "))
                };
                args.push((key, value));
            }
        }
        // Commit only after all aliases and reads have been accounted for.
        for (key, scalar) in captures {
            p.actions.insert(key, Action::Save(p.locals));
            p.scalar_slots.insert(p.locals, scalar);
            p.locals += 1;
        }
        p.actions
            .extend(literals.into_iter().map(|key| (key, Action::Drop)));
        p.arguments.extend(args);
        Some(())
    }
}
