//! Recover caller-owned argument slots. The entry SP is the base, even
//! after a split prologue or a frame-pointer copy. This is deliberately
//! independent of local spills and the outgoing window at the current SP.
use super::*;

struct Formal {
    offset: i64,
    name: String,
    bank: u8,
    bytes: i64,
}

// The model assigns vector and integer registers independently. A spilled
// scalar occupies an eight-byte slot even when its payload is narrower.
// Stop at the first unsupported argument layout; its size or alignment can
// move every following formal.
fn formals(m: &Model<'_>, id: usize) -> Option<Vec<Formal>> {
    let method = m.md.methods.get(id)?;
    if method.generic_container >= 0
        || m.typedef(method.declaring_type).generic_container >= 0
        || method.parameters.len() > 128
    {
        return None;
    }
    let mut out = Vec::new();
    let mut offset = 0;
    for (r, name, ty) in m.params(method) {
        if name == "this" {
            continue;
        }
        let info = m.info(ty as u32)?;
        if info.by_ref {
            break;
        }
        // An HFA that does not fit in the remaining SIMD bank is passed
        // wholly on the stack. Its fields are contiguous. Only the end of
        // the aggregate rounds up to the next AAPCS64 argument slot.
        if r == u8::MAX
            && info.kind == 0x11
            && let Some((bits, n)) = m.hfa(ty)
        {
            let Some(fields) = m.hfa_members(ty) else {
                break;
            };
            let bytes = i64::from(bits / 8);
            let bank = if bits == 32 { b's' } else { b'd' };
            for (i, field) in fields.iter().enumerate() {
                out.push(Formal {
                    offset: offset + bytes * i as i64,
                    name: format!("{name}.{field}"),
                    bank,
                    bytes,
                });
            }
            offset += (i64::from(n) * bytes + 7) & !7;
            continue;
        }
        let (bank, bytes) = match info.kind {
            2 | 4 | 5 => (b'w', 1),
            3 | 6 | 7 => (b'w', 2),
            8 | 9 => (b'w', 4),
            10 | 11 => (b'x', 8),
            12 => (b's', 4),
            13 => (b'd', 8),
            _ if crate::infer::reference(m, info) && crate::layout::closed_element(m, info) => {
                (b'x', 8)
            }
            0x11 if r != u8::MAX
                && (m.hfa(ty).is_some()
                    || m.pair_size(ty).is_some()
                    || crate::infer::enum_storage(m, ty).is_some()) =>
            {
                continue;
            }
            _ => break,
        };
        if r == u8::MAX {
            out.push(Formal {
                offset,
                name,
                bank,
                bytes,
            });
            offset += 8;
        }
    }
    Some(out)
}

impl Scan {
    pub(super) fn incoming_arguments(
        &mut self,
        g: &Graph,
        p: &mut Plan,
        managed: Option<(&Model<'_>, usize)>,
    ) {
        let disjoint_calls =
            self.unbounded.is_empty() && self.outgoing_end.is_none_or(|end| end <= 0);
        let proven = !self.indexed
            && self.arguments.is_empty()
            && self.pointer_slots.is_empty()
            && self.pops.iter().all(|&(_, pos)| pos <= 0);
        // Tail calls may reuse the incoming window. In this case only
        // accept loads in the entry prefix preceding any incoming write.
        let first_write = self
            .incoming
            .iter()
            .filter(|(site, _, _)| !site.load(g))
            .map(|(site, _, _)| site.i)
            .min();
        let fields = if proven {
            managed
                .and_then(|(m, id)| formals(m, id))
                .unwrap_or_default()
        } else {
            vec![]
        };
        for &(site, start, base) in &self.incoming {
            let step = &g.steps[site.i];
            let matched = (|| {
                // An unknown call later on cannot affect the unique entry
                // prefix. A predecessor, even a backedge, defeats that proof.
                if (!disjoint_calls || first_write.is_some())
                    && !(site.block == 0
                        && g.blocks[0].preds.is_empty()
                        && site.i < self.first_call.unwrap_or(usize::MAX)
                        && site.i < first_write.unwrap_or(usize::MAX))
                {
                    return None;
                }
                let mem = step.ins.memory.as_ref()?;
                let (width, count) = layout(&step.ins)?;
                if mem.writeback
                    || mem.post_index
                    || mem.index.is_some()
                    || !matches!(step.ins.mnemonic.as_str(), "ldr" | "ldur" | "ldp")
                    || !matches!(width, 4 | 8)
                    || start % width != 0
                {
                    return None;
                }
                let mut lanes = [None; 2];
                for (n, place) in lanes.iter_mut().enumerate().take(count) {
                    let offset = start.checked_add(n as i64 * width)?;
                    let arg =
                        fields.get(fields.binary_search_by_key(&offset, |v| v.offset).ok()?)?;
                    let dest = &step.ins.operands[n];
                    let id = step.written(reg(dest)?)?;
                    if arg.bytes != width || !dest.starts_with(arg.bank as char) {
                        return None;
                    }
                    *place = Some((id, &arg.name));
                }
                if let [Some((left, _)), Some((right, _))] = lanes
                    && left == right
                {
                    return None;
                }
                Some(lanes)
            })();
            if let Some(lanes) = matched {
                for (id, name) in lanes.into_iter().flatten() {
                    p.incoming.insert(id, name.clone());
                }
            } else {
                self.live.insert(base);
            }
        }
    }
}
