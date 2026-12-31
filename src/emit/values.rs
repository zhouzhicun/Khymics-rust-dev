//! SSA ids are also assigned to call-clobbered registers. Keep the ids
//! stable for alias proofs and diagnostics, but allocate expression text
//! only when the emitter actually assigns a value.
use std::ops::{Index, IndexMut};

pub(super) struct Values {
    slots: Vec<u32>,
    text: Vec<String>,
}

impl Values {
    pub(super) fn new(uses: &[u32]) -> Self {
        let count = uses.len();
        // On small or dense inputs an indirection costs more than it saves.
        if count >= 4096 {
            let used = uses.iter().filter(|&&n| n != 0).count();
            if used < count / 2 {
                // Zero denotes an unassigned value. Even a dead output
                // can acquire text, e.g. when it is part of a pair.
                let mut text = Vec::with_capacity(used + 1);
                text.push(String::new());
                return Self {
                    slots: vec![0; count],
                    text,
                };
            }
        }
        let mut text = Vec::with_capacity(count);
        text.resize_with(count, String::new);
        Self {
            slots: Vec::new(),
            text,
        }
    }

    #[inline]
    pub(super) fn get(&self, id: usize) -> Option<&String> {
        if self.slots.is_empty() {
            self.text.get(id)
        } else {
            self.text.get(*self.slots.get(id)? as usize)
        }
    }
}
impl Index<usize> for Values {
    type Output = String;
    #[inline]
    fn index(&self, id: usize) -> &String {
        self.get(id).expect("SSA id outside value table")
    }
}
impl IndexMut<usize> for Values {
    #[inline]
    fn index_mut(&mut self, id: usize) -> &mut String {
        if self.slots.is_empty() {
            return &mut self.text[id];
        }
        let slot = &mut self.slots[id];
        if *slot == 0 {
            *slot = u32::try_from(self.text.len()).expect("SSA slot overflow");
            self.text.push(String::new());
        }
        &mut self.text[*slot as usize]
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn sparse_names_keep_dead_outputs_and_empty_reads_distinct() {
        let mut uses = vec![0; 65536];
        uses[128] = 3;
        uses[65000] = 1;
        let mut values = Values::new(&uses);
        assert!(values.get(uses.len()).is_none());
        for i in 0..uses.len() {
            assert!(values[i].is_empty());
        }
        assert_eq!(values.text.len(), 1);
        for id in [65000, 0, 128, 64000, 1024, 511] {
            values[id] = format!("v{id}");
        }
        values[128].clear();
        values[511].push_str("_live");
        assert_eq!(values[0], "v0");
        assert_eq!(values[511], "v511_live");
        assert_eq!(values[65000], "v65000");
        assert!(values[65001].is_empty() && values[128].is_empty());
        assert_eq!(values.text.len(), 7);
        assert!(Values::new(&vec![1; 65536]).slots.is_empty());
    }
}
