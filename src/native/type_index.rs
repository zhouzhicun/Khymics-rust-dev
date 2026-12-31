//! Reverse lookup of Il2CppType pointers. The registration often points
//! into contiguous arrays of records. Store nearby aligned pointers in
//! lazy pages; outliers and unaligned addresses retain all 64 bits.
use std::collections::HashMap;

const PAGE_BITS: u32 = 12;
const WORDS: usize = 1 << (PAGE_BITS - 3);
const EMPTY: i32 = -1;
type Page = Box<[i32; WORDS]>;

pub(crate) struct TypeIndex {
    first: u64,
    pages: Box<[Option<Page>]>,
    free: usize,
    sparse: HashMap<u64, i32>,
}

impl TypeIndex {
    pub(super) fn new(count: u32) -> Self {
        // At most 16 bytes of dense slots per registered type, rounded
        // to a page. No allocation scales with the address range.
        let n = (count as usize).min(1 << 20);
        let span = if n < WORDS { 0 } else { 2 * n.div_ceil(32) + 1 };
        Self {
            first: u64::MAX,
            pages: (0..span).map(|_| None).collect(),
            free: n.div_ceil(WORDS / 4),
            sparse: HashMap::new(),
        }
    }
    #[inline]
    fn page(&self, p: u64) -> Option<usize> {
        if p & 7 != 0 {
            return None;
        }
        usize::try_from((p >> PAGE_BITS).checked_sub(self.first)?).ok()
    }
    #[inline]
    fn word(p: u64) -> usize {
        (p as usize >> 3) & (WORDS - 1)
    }
    #[inline]
    pub(super) fn insert(&mut self, p: u64, id: i32) {
        debug_assert!(id >= 0);
        if self.first == u64::MAX {
            self.first = (p >> PAGE_BITS).saturating_sub(self.pages.len() as u64 / 2);
        }
        if let Some(i) = self.page(p)
            && let Some(slot) = self.pages.get_mut(i)
        {
            if slot.is_none() && self.free != 0 {
                self.free -= 1;
                *slot = Some(Box::new([EMPTY; WORDS]));
            }
            if let Some(page) = slot {
                let entry = &mut page[Self::word(p)];
                if *entry == EMPTY {
                    *entry = id;
                }
                return;
            }
        }
        // The page allowance only decreases. A spilled key can never
        // subsequently be hidden by a newly allocated dense page.
        self.sparse.entry(p).or_insert(id);
    }
    #[inline]
    pub(crate) fn get(&self, p: &u64) -> Option<&i32> {
        if let Some(i) = self.page(*p)
            && let Some(Some(page)) = self.pages.get(i)
        {
            let v = &page[Self::word(*p)];
            return (*v != EMPTY).then_some(v);
        }
        self.sparse.get(p)
    }
    #[cfg(test)]
    pub(super) fn len(&self) -> usize {
        self.sparse.len()
            + self
                .pages
                .iter()
                .flatten()
                .map(|page| page.iter().filter(|&&x| x != EMPTY).count())
                .sum::<usize>()
    }
}
