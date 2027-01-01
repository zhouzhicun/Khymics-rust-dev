//! Resolve typed runtime generic context entries.
//! Class initialization and the RGCTX loads remain at the original program
//! points. A join is transparent only if its two alternatives identify the
//! same class before and after a known class-initialization helper.
use super::*;
mod method;

#[derive(Default)]
pub(super) struct Initializers(HashMap<Id, Id>);

impl Initializers {
    pub(super) fn collect(a: &Analysis, g: &Graph, is_init: impl Fn(u64) -> bool) -> Self {
        let mut map = HashMap::new();
        for s in &g.steps {
            if let Flow::Call(pc) = s.ins.flow
                && is_init(pc)
                && let (Some(input), Some(out)) = (s.read(0), s.written(0))
            {
                map.insert(out, a.root(input));
            }
        }
        if !map.is_empty() {
            for phi in g.blocks.iter().flat_map(|b| &b.phis) {
                let [(_, x), (_, y)] = phi.args[..] else {
                    continue;
                };
                let (x, y) = (a.root(x), a.root(y));
                if map.get(&x) == Some(&y) {
                    map.insert(phi.id, y);
                } else if map.get(&y) == Some(&x) {
                    map.insert(phi.id, x);
                }
            }
        }
        Self(map)
    }

    pub(super) fn identity(&self, id: Id) -> Id {
        self.0.get(&id).copied().unwrap_or(id)
    }

    // MethodInfo.klass -> Il2CppClass.rgctx_data -> Il2CppRGCTXData[slot].
    pub(super) fn source(&self, a: &Analysis, f: &Facts, class: Id) -> Option<(u32, u32)> {
        let (id, slot) = self.origin(a, class)?;
        Some((*f.specs.get(&id)?, slot))
    }
    pub(super) fn origin(&self, a: &Analysis, class: Id) -> Option<(Id, u32)> {
        let load = |id| a.loads.get(&id).filter(|x| x.index.is_none());
        let entry = load(self.identity(a.root(class)))?;
        let table = load(entry.root)?;
        let owner = load(self.identity(table.root))?;
        let offset = u32::try_from(entry.offset).ok()?;
        if owner.offset != 32 || table.offset != 192 || !offset.is_multiple_of(8) {
            return None;
        }
        Some((owner.root, offset / 8))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn find(change: Option<(usize, u32)>, init: bool) -> Option<(u32, u32)> {
        let mut code = [
            0xf9401280u32, // ldr x0,[x20,#32]
            0xb5000055,
            0x94000080, // skip initialization or call it
            0xf9406008,
            0xf9401500, // class+192, context+40
            0xb5000055,
            0x94000080,
            0xaa0003e1,
            0xd65f03c0,
        ];
        if let Some((i, w)) = change {
            code[i] = w;
        }
        let bytes = code
            .into_iter()
            .flat_map(u32::to_le_bytes)
            .collect::<Vec<_>>();
        let g = Graph::build(0x1000, &bytes, |_| 1, 1).unwrap();
        let mut a = Analysis::default();
        a.track(&g);
        let mut f = Facts::default();
        f.specs.insert(20, 47);
        let cls = g.steps[7].written(1)?;
        Initializers::collect(&a, &g, |addr| init && matches!(addr, 0x1208 | 0x1218))
            .source(&a, &f, cls)
    }

    #[test]
    fn only_a_known_initializer_preserves_class_identity_across_both_joins() {
        assert_eq!(find(None, true), Some((47, 5)));
        assert_eq!(find(None, false), None);
        for change in [
            (0, 0xf9401680), // wrong class offset
            (0, 0xf94012a0), // wrong MethodInfo
            (2, 0x94000081), // unrecognized call
            (3, 0xf9405c08), // static fields
            (4, 0xb9402900), // narrow slot load
            (4, 0xf8429100), // unaligned slot (LDUR)
            (6, 0x94000081),
        ] {
            assert_eq!(find(Some(change), true), None, "{change:x?}");
        }
    }
}
