//! Project a private IL2CPP interface search onto its already bound call.
//! The machine graph and memory SSA remain intact. No part of an unproved
//! lookup is removed merely because it resembles an interface loop.
mod generic;
use super::*;
use crate::graph::{Block, FLAGS, MEM};
use generic::Dynamic;
use std::collections::HashSet;

#[derive(Default)]
pub(crate) struct LookupPlan {
    pub skip: Vec<bool>,
    pub fallthrough: Vec<bool>,
    pub redirect: HashMap<usize, usize>,
    pub silent: HashSet<usize>,
    pub guards: HashSet<Id>,
    pub retired: HashSet<Id>,
}

struct Evidence<'a> {
    reads: &'a HashSet<Id>,
    facts: &'a Facts,
    vtable: i64,
    count_offset: i64,
    accepts: &'a dyn Fn(u64, i32, u16, u64) -> bool,
    generic: &'a dyn Fn(u64, u64, u32, &Step) -> bool,
}

struct Region {
    inner: [usize; 5],
    join: usize,
    count: usize,
    class: Option<usize>,
    guard: Option<Id>,
    pair: Id,
    interface: Option<Id>,
    extra: Vec<Id>,
}

fn dst(s: &Step) -> Option<Id> {
    s.written(reg(s.ins.operands.first()?)?)
}
fn read(s: &Step, bytes: i64, offset: i64) -> Option<Id> {
    let a = s.ins.memory.as_ref()?;
    if !matches!(
        s.ins.mnemonic.as_str(),
        "ldr" | "ldur" | "ldrh" | "ldrsw" | "ldursw"
    ) || stack::layout(&s.ins) != Some((bytes, 1))
        || a.writeback
        || a.post_index
        || a.index.is_some()
        || a.offset != offset
    {
        return None;
    }
    s.read(reg(&a.base)?)
}
fn add(s: &Step, source: Id, n: i64) -> bool {
    let args = &s.ins.operands;
    s.ins.mnemonic == "add"
        && args.len() == 3
        && op_id(s, 1) == Some(source)
        && literal(&args[2]) == Some(n)
}
fn private(block: &Block, a: usize, b: usize) -> bool {
    block.preds.len() == 2 && block.preds.contains(&a) && block.preds.contains(&b)
}
fn arg(p: &crate::graph::Phi, from: usize) -> Option<Id> {
    p.args
        .iter()
        .find(|(pred, _)| *pred == Some(from))
        .map(|(_, v)| *v)
}
impl Analysis {
    pub(crate) fn folded_lookups(
        &self,
        g: &Graph,
        m: &Model<'_>,
        facts: &Facts,
        reads: &HashSet<Id>,
    ) -> LookupPlan {
        let (Some(l), Some(count_offset)) = (layout(m.md.version), m.interface_count_offset) else {
            return LookupPlan::default();
        };
        self.lookup_plan(
            g,
            &Evidence {
                reads,
                facts,
                vtable: l.vtable,
                count_offset,
                generic: &|helper, resolver, idx, call| {
                    let pc = call.ins.pc;
                    let Some(&mid) = self.calls.get(&pc) else {
                        return false;
                    };
                    let Some((signature, suffix)) = self.specialized.get(&pc) else {
                        return false;
                    };
                    let Some(owner) = m.md.types.get(signature.declaring_type as usize) else {
                        return false;
                    };
                    // The binder has already checked the hidden argument before
                    // register refinement. A named specialization is required.
                    matches!(m.md.version, 29 | 31 | 39)
                        && super::generic::private_target(
                            call,
                            (m.param_mask(signature) & 255).count_ones() as u8,
                        )
                        && !suffix.is_empty()
                        && owner.flags & 0x20 != 0
                        && m.native.method_spec(idx).map(|n| n as usize) == Some(mid)
                        && signature.slot != u16::MAX
                        && Self::virtual_method(m, owner.byval_type, u32::from(signature.slot))
                            == Some(mid)
                        && indirect::register_call(m, signature)
                        && m.helpers.get(&helper).is_some_and(|h| {
                            h.name == "il2cpp_codegen_get_interface_invoke_data"
                                && h.args == 3
                                && h.returns
                        })
                        && m.helpers.get(&resolver).is_some_and(|h| {
                            h.name == "il2cpp_codegen_get_generic_virtual_method"
                                && h.args == 2
                                && h.returns
                        })
                },
                accepts: &|helper, ty, slot, pc| {
                    let Some(&mid) = self.calls.get(&pc) else {
                        return false;
                    };
                    let Some(method) = m.md.methods.get(mid) else {
                        return false;
                    };
                    let signature = self.specialized.get(&pc).map(|v| &v.0).unwrap_or(method);
                    m.helpers.get(&helper).is_some_and(|h| {
                        h.name == "il2cpp_codegen_get_interface_invoke_data"
                            && h.args == 3
                            && h.returns
                    }) && m
                        .md
                        .types
                        .get(method.declaring_type as usize)
                        .is_some_and(|d| d.flags & 0x20 != 0)
                        && Self::virtual_method(m, ty, u32::from(slot)) == Some(mid)
                        && (indirect::register_call(m, signature)
                            || self.forwarded_interfaces.contains_key(&pc))
                },
            },
        )
    }
    fn lookup_plan(&self, g: &Graph, proof: &Evidence<'_>) -> LookupPlan {
        let mut plan = LookupPlan::default();
        if (self.dispatch_reads.is_empty() || proof.reads.is_empty())
            && (proof.facts.specs.is_empty() || self.calls.is_empty())
        {
            return plan;
        }
        for (h, block) in g.blocks.iter().enumerate() {
            if block.edges.len() != 2 || g.steps[block.ops.end - 1].ins.mnemonic != "cbz" {
                continue;
            }
            let Some(region) = self.lookup(g, h, proof) else {
                continue;
            };
            if plan.skip.is_empty() {
                plan.skip.resize(g.blocks.len(), false);
            }
            if plan.skip[h]
                || plan.skip[region.join]
                || region
                    .inner
                    .iter()
                    .any(|&b| plan.skip[b] || plan.redirect.contains_key(&b))
            {
                continue;
            }
            plan.redirect.insert(h, region.join);
            plan.silent.insert(block.ops.end - 1);
            plan.silent.insert(region.count);
            plan.silent.extend(region.class);
            plan.guards.extend(region.guard);
            plan.retired.insert(region.pair);
            plan.retired.extend(region.interface);
            plan.retired.extend(region.extra);
            for k in region.inner {
                plan.skip[k] = true;
                plan.retired.extend(g.blocks[k].phis.iter().map(|p| p.id));
            }
        }
        plan
    }

    fn lookup(&self, g: &Graph, h: usize, proof: &Evidence<'_>) -> Option<Region> {
        let Evidence {
            reads,
            facts,
            vtable,
            count_offset,
            accepts,
            ..
        } = *proof;
        let block = |i: usize| &g.blocks[i];
        let ops = |i: usize| &g.steps[block(i).ops.clone()];
        let id = |pc| g.index.get(&pc).copied();
        let [slow_pc, seed_pc] = block(h).edges[..] else {
            return None;
        };
        let (slow, seed) = (id(slow_pc)?, id(seed_pc)?);
        let [probe_pc] = block(seed).edges[..] else {
            return None;
        };
        let probe = id(probe_pc)?;
        let [fast_pc, next_pc] = block(probe).edges[..] else {
            return None;
        };
        let (fast, next) = (id(fast_pc)?, id(next_pc)?);
        let [join_pc] = block(slow).edges[..] else {
            return None;
        };
        let join = id(join_pc)?;
        let inner = [seed, probe, next, fast, slow];
        if block(seed).preds != [h]
            || block(fast).preds != [probe]
            || block(next).preds != [probe]
            || !private(block(probe), seed, next)
            || !private(block(slow), h, next)
            || !private(block(join), slow, fast)
            || block(next).edges != [probe_pc, slow_pc]
            || block(fast).edges != [join_pc]
            || block(h).switch.is_some()
            || block(join).switch.is_some()
            || join == h
            || join == 0
            || inner.iter().enumerate().any(|(i, &b)| {
                b == 0
                    || b == join
                    || b == h
                    || inner[..i].contains(&b)
                    || block(b).switch.is_some()
                    || (b != probe && !block(b).phis.is_empty())
            })
        {
            return None;
        }

        // The zero test and both sides of the loop must use the same class,
        // count and memory version. Each iteration advances one 16-byte pair.
        let count_id = op_id(ops(h).last()?, 0)?;
        let find = |v| {
            block(h)
                .ops
                .clone()
                .rev()
                .take(20)
                .find(|&i| dst(&g.steps[i]) == Some(v))
        };
        let count = find(count_id)?;
        let load = &g.steps[count];
        let klass = read(load, 2, count_offset)?;
        let class_pos = find(klass)?;
        let object = self.root(read(&g.steps[class_pos], 8, 0)?);
        let [table, inc] = ops(seed) else { return None };
        let [entry, cmp, cond] = ops(probe) else {
            return None;
        };
        let [d1, d2, back] = ops(next) else {
            return None;
        };
        let (dec, advance) = if d1.ins.mnemonic == "subs" {
            (d1, d2)
        } else {
            (d2, d1)
        };
        let phi = |v| block(probe).phis.iter().find(|p| arg(p, seed) == Some(v));
        let cursor = phi(dst(inc)?)?;
        let remaining = phi(count_id)?;
        if block(probe).phis.len() != 2
            || read(table, 8, 176)? != klass
            || !add(inc, dst(table)?, 8)
            || !inc.ins.operands[0].starts_with('x')
            || read(entry, 8, -8)? != cursor.id
            || cmp.ins.mnemonic != "cmp"
            || cmp.ins.operands.len() != 2
            || !cmp.ins.operands.iter().all(|r| r.starts_with('x'))
            || cond.ins.mnemonic != "b.eq"
            || cond.read(FLAGS)? != cmp.written(FLAGS)?
            || dec.ins.mnemonic != "subs"
            || dec.ins.operands.len() != 3
            || literal(&dec.ins.operands[2]) != Some(1)
            || op_id(dec, 1)? != remaining.id
            || arg(remaining, next)? != dst(dec)?
            || !add(advance, cursor.id, 16)
            || !advance.ins.operands[0].starts_with('x')
            || arg(cursor, next)? != dst(advance)?
            || back.ins.mnemonic != "b.ne"
            || back.read(FLAGS)? != dec.written(FLAGS)?
        {
            return None;
        }
        let interface = match (op_id(cmp, 0)?, op_id(cmp, 1)?, dst(entry)?) {
            (a, b, c) if a == c => b,
            (a, b, c) if b == c => a,
            _ => return None,
        };
        let strip = |i| {
            let seq = ops(i);
            if seq
                .last()
                .is_some_and(|s| matches!(s.ins.flow, Flow::Jump(_)))
            {
                &seq[..seq.len() - 1]
            } else {
                seq
            }
        };
        let (helper, prep) = strip(slow).split_last()?;
        let Flow::Call(t) = helper.ins.flow else {
            return None;
        };
        if self.root(helper.read(0)?) != object
            || self.root(helper.read(1)?) != self.root(interface)
            || prep.len() > 4
            || !prep.iter().all(|s| {
                matches!(s.ins.mnemonic.as_str(), "mov" | "movz")
                    && s.outputs.iter().all(|(r, _)| *r < 3)
            })
        {
            return None;
        }
        let slot_value = helper.read(2)?;
        let mem = load.read(MEM)?;
        let dynamic = if facts.specs.is_empty() {
            None
        } else {
            Dynamic::identify(g, facts, find, interface, slot_value, mem)
        };
        let mut phis = block(join).phis.iter().filter(|p| p.reg != MEM);
        let p = phis.next()?;
        if phis.next().is_some() || arg(p, slow)? != helper.written(0)? {
            return None;
        }
        let fast_ops = strip(fast);
        let offset = fast_ops.first()?;
        if read(offset, 4, 0)? != cursor.id
            || fast_ops.len() > 4
            || !fast_ops[1..]
                .iter()
                .all(|s| s.ins.mnemonic == "add" && s.outputs.iter().all(|(r, _)| *r < SP))
        {
            return None;
        }
        let pair = self.origin(arg(p, fast)?);
        let (index, 4, ext) = pair.index? else {
            return None;
        };
        let extended = matches!(offset.ins.mnemonic.as_str(), "ldrsw" | "ldursw");
        if !(ext == Some(true) || (ext.is_none() && extended && index == dst(offset)?))
            || pair.root != klass
        {
            return None;
        }
        if [table, entry, offset, helper, &g.steps[class_pos]]
            .iter()
            .any(|s| s.read(MEM) != Some(mem))
        {
            return None;
        }

        let mut removed = Vec::new();
        let mut branch_target = None;
        if let Some(path) = &dynamic {
            if pair.offset != vtable
                || ext != Some(true)
                || !Dynamic::fast(fast_ops, dst(offset)?, slot_value, index)
            {
                return None;
            }
            let (join_ops, target) = path.consume(self, ops(join), p.id, object, t, proof)?;
            if g.uses[p.id as usize] != 1 {
                return None;
            }
            removed.extend(path.header());
            removed.extend(join_ops.into_iter().map(|i| block(join).ops.start + i));
            branch_target = Some(target);
        } else {
            // A runtime klass inferred from an interface-typed object is not
            // evidence that the metadata denotes the declaring interface.
            let root = self.root(interface);
            let ty = if let Some(ctx) = self.context_classes.get(&root) {
                ctx.declaration
            } else if let Some(&ty) = facts.joined_classes.get(&root) {
                if self.class(interface).is_some_and(|v| v != ty) {
                    return None;
                }
                ty
            } else {
                let &ty = facts.classes.get(&root)?;
                if ty != self.class(interface)? {
                    return None;
                }
                ty
            };
            let slot_load = prep.iter().find(|s| dst(s) == Some(slot_value))?;
            let slot = match slot_load.ins.operands.get(1)?.as_str() {
                "wzr" | "xzr" => 0,
                v => literal(v)?,
            };
            if !(0..=65535).contains(&slot)
                || slot_load.ins.operands.len() != 2
                || !((pair.offset == vtable + slot * 16 && index == dst(offset)?)
                    || (pair.offset == vtable
                        && fast_ops.iter().any(|s| {
                            dst(s) == Some(index) && dst(offset).is_some_and(|v| add(s, v, slot))
                        })))
            {
                return None;
            }
            // The pair can only feed an already bound call on the join's straight
            // line. A throwing read or an unrelated effect cannot cross lookup.
            let mut pair_uses = 0;
            let mut call = None;
            for s in ops(join).iter().take(16) {
                if matches!(s.ins.flow, Flow::CallIndirect | Flow::JumpIndirect) {
                    call = Some(s);
                    break;
                }
                if s.ins.op == Op::Load
                    && stack::layout(&s.ins) == Some((8, s.outputs.len()))
                    && matches!(s.ins.mnemonic.as_str(), "ldr" | "ldur" | "ldp")
                    && s.read(p.reg) == Some(p.id)
                    && s.outputs.iter().all(|(_, v)| reads.contains(v))
                {
                    pair_uses += 1;
                } else if !indirect::argument_step(s, facts)
                    && !indirect::integer_argument(s)
                    && !(s.ins.op == Op::Load
                        && dst(s).is_some_and(|v| facts.fixed_slot_addresses.contains(&v)))
                    && !self.tail_restores.contains(&s.ins.pc)
                {
                    return None;
                }
            }
            let call = call?;
            let target = op_id(call, 0)?;
            if !accepts(t, ty, slot as u16, call.ins.pc)
                || self.dispatch_reads.get(&call.ins.pc)?.0 != target
                || !self.calls.contains_key(&call.ins.pc)
                || !reads.contains(&target)
                || self.loads.get(&target)?.root != p.id
                || self.root(call.read(0)?) != object
                || pair_uses == 0
                || g.uses[p.id as usize] != pair_uses
            {
                return None;
            }
        }
        // Count all private uses, including loop-carried values and clobbers
        // of the slow helper. Any additional observable result rejects the fold.
        let mut uses = HashMap::new();
        let mut add_use = |id| *uses.entry(id).or_insert(0u32) += 1;
        add_use(count_id);
        for b in inner {
            for s in ops(b) {
                for &(_, v) in &s.inputs {
                    add_use(v)
                }
            }
            for phi in &block(b).phis {
                for &(_, v) in &phi.args {
                    add_use(v)
                }
            }
        }
        for &(_, v) in &p.args {
            add_use(v)
        }
        for &i in &removed {
            for &(_, v) in &g.steps[i].inputs {
                add_use(v);
            }
        }
        if let Some(v) = branch_target {
            add_use(v);
        }
        let local = |v| g.uses[v as usize] == uses.get(&v).copied().unwrap_or(0);
        if !local(count_id)
            || inner.iter().any(|&b| {
                block(b).phis.iter().any(|p| !local(p.id))
                    || ops(b)
                        .iter()
                        .any(|s| s.outputs.iter().any(|&(r, v)| r != MEM && !local(v)))
            })
        {
            return None;
        }
        let mut extra = Vec::new();
        for &i in &removed {
            for &(r, v) in &g.steps[i].outputs {
                if r == MEM {
                    continue;
                }
                if !local(v) {
                    return None;
                }
                if g.uses[v as usize] > 0 {
                    extra.push(v);
                }
            }
        }
        if let Some(path) = dynamic {
            let meta = path.metadata();
            if local(meta) && find(meta).is_some() {
                extra.push(meta);
            }
        }
        // Memory SSA orders stores but cannot order independent reads that
        // might throw. Preserve the receiver check before such a read.
        let safe = (class_pos + 1..block(h).ops.end - 1).all(|i| {
            let s = &g.steps[i];
            i == count
                || removed.contains(&i)
                || indirect::argument_step(s, facts)
                || dst(s).is_some_and(|v| {
                    facts.classes.contains_key(&v)
                        || facts.slots.contains_key(&v)
                        || (extra.contains(&v) && facts.specs.contains_key(&v))
                })
        });
        // All uses must belong to the verified lookup, including the
        // count read in the header block. Preserve the original fault
        // before an independent argument read unless all incoming paths
        // already establish non-nullness of this exact SSA receiver.
        let private = g.uses[klass as usize] == uses.get(&klass).copied().unwrap_or(0) + 1;
        let class = (safe && private).then_some(class_pos);
        let guard = (private && !safe && g.steps[class_pos].ins.word & 0xffff_fc00 == 0xf940_0000)
            .then_some(klass);
        Some(Region {
            inner,
            join,
            count,
            class,
            guard,
            pair: p.id,
            extra,
            interface: (local(interface) && find(interface).is_some()).then_some(interface),
        })
    }
}
#[cfg(test)]
#[path = "lookup_tests.rs"]
mod tests;
