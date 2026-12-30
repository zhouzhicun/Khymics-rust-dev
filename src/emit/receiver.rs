//! An empty value type can lose its implicit address argument to
//! optimization. In particular, a void call need not leave a receiver in
//! x0 for the next call. Verify this using only a bounded entry window.
use super::*;

/// Follow forward edges while x0 still denotes the incoming address.
/// Stop each path at an unconditional write. Unknown instructions, escaping
/// edges, loops and calls before the first overwrite defeat the proof.
fn unused_on_entry(start: u64, bytes: &[u8]) -> bool {
    let mut pending = 1u64;
    while pending != 0 {
        let i = pending.trailing_zeros() as usize;
        pending &= pending - 1;
        let Some(raw) = bytes.get(4 * i..4 * i + 4) else {
            return false;
        };
        let Some(pc) = start.checked_add((i * 4) as u64) else {
            return false;
        };
        let ins = crate::arm64::decode(u32::from_le_bytes(raw.try_into().unwrap()), pc);
        let (reads, writes) = ins.register_masks();
        if reads & bit(0) != 0 {
            return false;
        }
        match ins.flow {
            Flow::Next
                if matches!(
                    ins.mnemonic.as_str(),
                    "ldr"
                        | "ldrb"
                        | "ldrh"
                        | "ldp"
                        | "str"
                        | "strb"
                        | "strh"
                        | "stp"
                        | "adrp"
                        | "adr"
                        | "mov"
                        | "movz"
                        | "add"
                        | "sub"
                        | "cmp"
                        | "nop"
                ) =>
            {
                if writes & bit(0) != 0 {
                    continue;
                }
            }
            Flow::Conditional(to) | Flow::Jump(to) => {
                if to <= pc || to - start >= 64 * 4 || (to - start) % 4 != 0 {
                    return false;
                }
                pending |= 1 << ((to - start) / 4);
                if matches!(ins.flow, Flow::Jump(_)) {
                    continue;
                }
            }
            Flow::Return if ins.word == 0xd65f03c0 => continue, // void only
            _ => return false,
        }
        if i == 63 {
            return false;
        }
        pending |= 1 << (i + 1);
    }
    true
}

impl Writer<'_> {
    pub(super) fn elided_receiver(&self, s: &Step, id: usize) -> Option<String> {
        let Flow::Call(target) = s.ins.flow else {
            return None;
        };
        let method = &self.model.md.methods[id];
        let def = self.model.typedef(method.declaring_type);
        if def.field_count != 0
            || def.bitfield & 3 != 1
            || def.generic_container != -1
            || method.flags & 16 != 0
            || method.generic_container != -1
            || self.model.return_mask(id) != 0
            || self.model.unique(target) != Some(id)
            || self.model.addresses[id] != Some(target)
            || !crate::specialize::register_call(self.model, method)
        {
            return None;
        }
        let (start, bytes) = self.model.body(id, 128).ok()?;
        unused_on_entry(start, bytes).then(|| bare(&def.name))
    }
}
