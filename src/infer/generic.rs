//! A generic interface slot can be selected by loading MethodInfo.klass
//! and MethodInfo.slot. Resolve the method type arguments only after
//! corroborating the receiver, the lookup and the final hidden argument.
use super::*;

#[derive(Clone, Copy)]
struct Lookup {
    object: Id,
    spec: Id,
    slot: Id,
    interface: Id,
}

// A target reused as a managed argument must remain visible. SSA input
// edges are unique by register and cannot distinguish these two uses.
pub(super) fn private_target(s: &Step, hidden: u8) -> bool {
    matches!(s.ins.mnemonic.as_str(), "blr" | "br")
        && s.ins.operands.len() == 1
        && reg(&s.ins.operands[0]).is_some_and(|r| r > hidden)
}

impl Analysis {
    fn generic_lookups(&self, g: &Graph, m: &Model<'_>, f: &Facts) -> HashMap<Id, Lookup> {
        let mut lookups = HashMap::new();
        // These MethodInfo layouts have virtualMethodPointer at +8, klass
        // at +32 and slot at +80. Earlier profiles use different offsets.
        if !matches!(m.md.version, 29 | 31 | 39) || f.specs.is_empty() {
            return lookups;
        }
        let mut slots = HashMap::new();
        for s in &g.steps {
            let ops = &s.ins.operands;
            if matches!(s.ins.mnemonic.as_str(), "ldrh" | "ldurh")
                && let Some(a) = self.memory(s, 0, 2)
                && a.index.is_none()
                && a.offset == 80
                && f.specs.contains_key(&a.root)
                && let Some(id) = ops.first().and_then(|r| reg(r)).and_then(|r| s.written(r))
            {
                slots.insert(id, a.root);
            }
            if let Flow::Call(pc) = s.ins.flow
                && m.helpers
                    .get(&pc)
                    .is_some_and(|h| h.name == "il2cpp_codegen_get_interface_invoke_data")
                && let (Some(rx), Some(klass), Some(slot), Some(out)) =
                    (s.read(0), s.read(1), s.read(2), s.written(0))
                && let Some(&spec) = slots.get(&slot)
                && let Some(a) = self.loads.get(&self.root(klass))
                && a.root == spec
                && a.offset == 32
                && a.index.is_none()
                && let Some(&mid) = f.methods.get(&spec)
                && let Some(method) = m.md.methods.get(mid)
                && method.flags & 0x50 == 0x40
                && method.slot != u16::MAX
                && m.typedef(method.declaring_type).flags & 0x20 != 0
            {
                lookups.insert(
                    out,
                    Lookup {
                        object: self.root(rx),
                        spec,
                        slot,
                        interface: self.root(klass),
                    },
                );
            }
        }
        let Some(layout) = layout(m.md.version) else {
            return HashMap::new();
        };
        for phi in g.blocks.iter().flat_map(|b| &b.phis) {
            let [(lp, a), (rp, b)] = phi.args[..] else {
                continue;
            };
            for (slow, fast, from) in [(a, b, rp), (b, a, lp)] {
                let Some(&p) = lookups.get(&self.root(slow)) else {
                    continue;
                };
                let addr = self.origin(fast);
                if let Some((subscript, 4, Some(true))) = addr.index
                    && addr.offset == layout.vtable
                    && let Some(base) = self.loads.get(&addr.root)
                    && base.offset == 0
                    && base.index.is_none()
                    && base.root == p.object
                    && from.is_some_and(|b| {
                        self.indexed_slot(
                            g,
                            b,
                            subscript,
                            indirect::Slot::Loaded(p.slot),
                            p.interface,
                            addr.root,
                        )
                        .is_some()
                    })
                {
                    lookups.insert(phi.id, p);
                    break;
                }
            }
        }
        lookups
    }
    pub(super) fn generic_calls(&mut self, g: &Graph, m: &Model<'_>, f: &Facts) {
        if f.specs.is_empty() || !g.steps.iter().any(|s| s.ins.flow == Flow::CallIndirect) {
            return;
        }
        let lookups = self.generic_lookups(g, m, f);
        let mut resolved = HashMap::new();
        for s in &g.steps {
            if let Flow::Call(pc) = s.ins.flow
                && m.helpers
                    .get(&pc)
                    .is_some_and(|h| h.name == "il2cpp_codegen_get_generic_virtual_method")
                && let (Some(v), Some(info), Some(out)) = (s.read(0), s.read(1), s.written(0))
                && let Some(src) = self.loads.get(&self.root(v))
                && src.index.is_none()
                && src.offset == 8
                && let Some(&lookup) = lookups.get(&src.root)
                && lookup.spec == self.root(info)
            {
                resolved.insert(out, lookup);
            }
            if s.ins.flow != Flow::CallIndirect {
                continue;
            }
            let Some(a) = op_id(s, 0).and_then(|v| self.loads.get(&self.root(v))) else {
                continue;
            };
            if a.index.is_some() {
                continue;
            }
            let spec = match a.offset {
                0 => a.root,
                8 if let Some(p) = resolved.get(&a.root)
                    && s.read(0).map(|v| self.root(v)) == Some(p.object) =>
                {
                    p.spec
                }
                _ => continue,
            };
            let Some(&idx) = f.specs.get(&spec) else {
                continue;
            };
            let Some((mid, signature, suffix)) = crate::specialize::resolve(m, idx) else {
                continue;
            };
            let hidden = (m.param_mask(&signature) & 255).count_ones() as u8;
            if hidden >= 8
                || !private_target(s, hidden)
                || s.read(hidden).map(|v| self.root(v)) != Some(a.root)
            {
                continue;
            }
            self.calls.insert(s.ins.pc, mid);
            self.specialized.insert(s.ins.pc, (signature, suffix));
        }
    }
}
