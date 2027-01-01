//! Directional proof for signed Int32 definitions. A reader lacking a
//! usable signature prevents narrowing its argument, but need not erase
//! the type of a separate value that happened to contribute to it.
use super::{CONFLICT, INT, Id};

#[derive(Clone, Copy, Default)]
pub(super) struct Word {
    // Zero terminates the chain, other indices are one-based.
    head: u32,
    known: bool,
    valid: bool,
    opaque_reader: bool,
}

impl Word {
    pub(super) fn define(&mut self, kind: u8, anchor: bool) {
        // A phi or W expression supplies only a dependency. Never turn
        // unsigned data, pointers, float bit patterns or byrefs into Int32.
        self.valid = matches!(kind, 0 | INT);
        self.known = anchor && kind == INT;
    }

    pub(super) fn read(&mut self, kind: u8) {
        self.opaque_reader |= kind != INT;
    }
}

#[derive(Default)]
pub(super) struct Edges(Vec<(Id, u32)>);
impl Edges {
    pub(super) fn add(&mut self, source: &mut Word, dest: Id) {
        self.0.push((dest, source.head));
        source.head = self.0.len() as u32;
    }

    pub(super) fn recover(&mut self, nodes: &mut [super::Node], types: &mut [u8]) {
        // Reachability from a real managed definition supplies positive
        // evidence. An unsupported definition poisons only its consumers,
        // including any backedges. Each edge is visited at most twice.
        let mut pending = Vec::new();
        for (i, node) in nodes.iter().enumerate() {
            if node.word.known || !node.word.valid && node.word.head != 0 {
                pending.push(i);
            }
        }
        while let Some(i) = pending.pop() {
            let src = nodes[i].word;
            let mut link = src.head;
            while link != 0 {
                let (dst, next) = self.0[link as usize - 1];
                let value = &mut nodes[dst as usize].word;
                if value.valid && (!src.valid || src.known && !value.known) {
                    value.valid &= src.valid;
                    value.known |= src.known;
                    pending.push(dst as usize);
                }
                link = next;
            }
        }
        // An inline arithmetic expression or register copy need not get
        // its own declaration. Propagate unsafe uses backwards through
        // these edges, otherwise e.g. a MOV into an enum return register
        // could turn its predecessor into an implicitly converted int.
        // Reuse the same adjacency storage for the reverse graph.
        let mut heads = vec![0; nodes.len()];
        for (i, node) in nodes.iter().enumerate() {
            let mut link = node.word.head;
            while link != 0 {
                let edge = &mut self.0[link as usize - 1];
                let (dst, next) = *edge;
                *edge = (i as Id, heads[dst as usize]);
                heads[dst as usize] = link;
                link = next;
            }
            if (!node.word.valid || node.word.opaque_reader) && node.defined {
                pending.push(i);
            }
        }
        while let Some(i) = pending.pop() {
            let mut link = heads[i];
            while link != 0 {
                let (src, next) = self.0[link as usize - 1];
                let value = &mut nodes[src as usize].word;
                if !value.opaque_reader {
                    value.opaque_reader = true;
                    pending.push(src as usize);
                }
                link = next;
            }
        }
        for (kind, node) in types.iter_mut().zip(nodes) {
            let w = node.word;
            if matches!(*kind, 0 | CONFLICT) && w.valid && w.known && !w.opaque_reader {
                *kind = INT;
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::super::{CONFLICT, Classes, INT};
    #[test]
    fn unsupported_consumer_does_not_retype_the_whole_expression_tree() {
        // v0 is a known field, v1 and v2 are separate calculations. v2
        // also goes to an unknown consumer. Its declaration must not narrow.
        let mut c = Classes::new(3);
        c.define(0, INT, true);
        for i in [1, 2] {
            c.define(i, INT, false);
            c.link(i, 0);
        }
        c.constrain(2, CONFLICT, false);
        let t = c.finish();
        assert_eq!(t.name(0), None);
        assert_eq!(t.name(1), Some("int"));
        assert_eq!(t.name(2), None);
    }

    #[test]
    fn untyped_entry_or_clobbered_backedge_cannot_seed_a_loop() {
        for anchored in [true, false] {
            let mut c = Classes::new(4);
            c.define(0, INT, anchored);
            c.define(1, 0, false);
            c.define(2, INT, false);
            c.link(1, 0);
            c.link(1, 2);
            c.link(2, 1);
            // With a seed, an additional unresolved predecessor still
            // prevents a proof. Without one, the cycle has no evidence.
            if anchored {
                c.link(1, 3);
            }
            let t = c.finish();
            assert_eq!(t.name(1), None);
            assert_eq!(t.name(2), None);
        }
    }
}
