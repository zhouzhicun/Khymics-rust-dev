//! Interface search with a slot loaded from a closed MethodInfo. The
//! normal and generic paths share the bounds, cursor and CFG proof.
use super::*;

pub(super) struct Dynamic {
    spec: Id,
    number: u32,
    class_load: usize,
    slot_load: usize,
}

impl Dynamic {
    pub(super) fn identify(
        g: &Graph,
        facts: &Facts,
        find: impl Fn(Id) -> Option<usize>,
        interface: Id,
        slot: Id,
        mem: Id,
    ) -> Option<Self> {
        let class_load = find(interface)?;
        let slot_load = find(slot)?;
        let a = &g.steps[class_load];
        let b = &g.steps[slot_load];
        let spec = read(a, 8, 32)?;
        if read(b, 2, 80)? != spec || a.read(MEM)? != mem || b.read(MEM)? != mem {
            return None;
        }
        Some(Self {
            spec,
            number: *facts.specs.get(&spec)?,
            class_load,
            slot_load,
        })
    }

    pub(super) fn fast(ops: &[Step], offset: Id, slot: Id, index: Id) -> bool {
        ops.iter().any(|s| {
            let operands = &s.ins.operands;
            s.ins.mnemonic == "add"
                && operands.len() == 3
                && operands.iter().all(|r| r.starts_with('w'))
                && dst(s) == Some(index)
                && matches!((op_id(s,1),op_id(s,2)),(Some(x),Some(y))
                    if (x,y)==(offset,slot) || (x,y)==(slot,offset))
        })
    }

    // A single pair.MethodInfo feeds the resolver. Match the actual
    // virtualMethodPointer and its BLR, never just the helper's address.
    pub(super) fn consume(
        &self,
        a: &Analysis,
        ops: &[Step],
        pair: Id,
        object: Id,
        helper: u64,
        proof: &Evidence<'_>,
    ) -> Option<(Vec<usize>, Id)> {
        let end = ops
            .iter()
            .take(16)
            .position(|s| matches!(s.ins.flow, Flow::CallIndirect | Flow::JumpIndirect))?;
        let call = &ops[end];
        let target = op_id(call, 0)?;
        let before = &ops[..end];
        let resolver = before
            .iter()
            .position(|s| matches!(s.ins.flow, Flow::Call(_)))?;
        let get = &ops[resolver];
        let Flow::Call(address) = get.ins.flow else {
            return None;
        };
        let result = get.written(0)?;
        if !a.calls.contains_key(&call.ins.pc)
            || a.root(call.read(0)?) != object
            || a.root(get.read(1)?) != self.spec
            || !(proof.generic)(helper, address, self.number, call)
        {
            return None;
        }
        let mut removed = vec![];
        let mut input = false;
        let mut pointer = false;
        for (i, s) in before.iter().enumerate() {
            if i == resolver {
                removed.push(i);
            } else if i < resolver
                && read(s, 8, 8) == Some(pair)
                && dst(s) == Some(get.read(0)?)
                && s.read(MEM) == get.read(MEM)
            {
                input = true;
                removed.push(i);
            } else if i > resolver
                && read(s, 8, 8).map(|v| a.root(v)) == Some(result)
                && dst(s) == Some(target)
                && s.read(MEM) == get.written(MEM)
            {
                pointer = true;
                removed.push(i);
            } else if s.ins.mnemonic == "mov"
                && dst(s).is_some_and(|v| {
                    a.copies.get(&v) == Some(if i < resolver { &self.spec } else { &result })
                })
            {
                removed.push(i);
            } else if !indirect::argument_step(s, proof.facts)
                && !a.tail_restores.contains(&s.ins.pc)
            {
                return None;
            }
        }
        (input && pointer).then_some((removed, target))
    }

    pub(super) fn header(&self) -> [usize; 2] {
        [self.class_load, self.slot_load]
    }

    pub(super) fn metadata(&self) -> Id {
        self.spec
    }
}
