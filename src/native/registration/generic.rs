//! IL2CPP leaves the method slot empty on open generic definitions.
//! MethodSpec joins a definition and its two sets of arguments to a
//! (possibly shared) native implementation via GenericMethodFunctions.
use super::{Native, Table};
use crate::metadata::TypeDef;

#[derive(Default, Clone, Copy)]
struct Arguments {
    references: u32,
    placeholders: u32,
    total: u32,
}

impl Arguments {
    // A class-only MethodSpec with one pointer per class argument.
    // Reject fully shared placeholders and method-specific instantiations.
    fn reference_arity(self, method: Self) -> u8 {
        if method.total == 0 && self.references == self.total && (1..=32).contains(&self.total) {
            self.total as u8
        } else {
            0
        }
    }

    // Record each context separately. A partially specialized class or
    // method has a different ABI even if the other half is fully shared.
    fn shared_method(self, method: Self) -> (u16, u16) {
        if self.total == self.placeholders && method.total == method.placeholders {
            (self.total as u16, method.total as u16)
        } else {
            (0, 0)
        }
    }

    // Preserve the first equally good body in registration order. A body
    // specialized only for concrete value types has a different ABI.
    fn priority(self, method: Self) -> (u8, u32) {
        let total = self.total + method.total;
        let references = self.references + method.references;
        let placeholders = self.placeholders + method.placeholders;
        if references + placeholders == 0 {
            (0, 0)
        } else if total == references {
            (3, 0)
        } else if total == placeholders {
            (2, 0)
        } else {
            (1, references + placeholders)
        }
    }
}

struct GenericTables<'a> {
    functions: std::slice::ChunksExact<'a, u8>,
    pointer_offset: usize,
    specs: &'a [[u8; 12]],
    pointers: Table,
    insts: Table,
}

fn field(row: &[u8], offset: usize) -> u32 {
    u32::from_le_bytes(row[offset..offset + 4].try_into().unwrap())
}

impl Native<'_> {
    /// Fill absent slots, indexed by global MethodDefinition index, with
    /// the most widely shared registered implementation for that definition.
    pub fn bind_generic_methods(&self, addresses: &mut [Option<u64>], types: &[TypeDef]) {
        self.link_generics(addresses, types, |_, _, _, _| {});
    }

    pub(crate) fn link_generics(
        &self,
        addresses: &mut [Option<u64>],
        types: &[TypeDef],
        mut visit: impl FnMut(u64, usize, u32, u8),
    ) -> Vec<(u16, u16)> {
        let Some(GenericTables {
            functions,
            pointer_offset,
            specs,
            pointers,
            insts,
        }) = self.generic_tables()
        else {
            return vec![];
        };
        let mut fully_shared = vec![(0, 0); addresses.len()];
        let arguments = (0..insts.count)
            .map(|i| self.instance_arguments(insts, i, types))
            .collect::<Vec<_>>();
        let lookup = |idx: u32| {
            if idx == u32::MAX {
                Some(Arguments::default())
            } else {
                arguments.get(idx as usize).copied().flatten()
            }
        };
        let mut priorities: Vec<_> = addresses
            .iter()
            .map(|a| if a.is_some() { (4, 0) } else { (0, 0) })
            .collect();
        for function in functions {
            let row = &specs[field(function, 0) as usize];
            let definition = field(row, 0) as usize;
            let Some(best) = priorities.get_mut(definition) else {
                continue;
            };
            let (Some(class), Some(method)) = (lookup(field(row, 4)), lookup(field(row, 8))) else {
                continue;
            };
            let priority = class.priority(method);
            let Some(entry) = pointers
                .slot(field(function, pointer_offset))
                .and_then(|s| self.pointer(s))
            else {
                continue;
            };
            if entry != 0 && entry % 4 == 0 && self.is_executable(entry) {
                // A specialized implementation still has a managed call
                // target even when another body best represents its definition.
                visit(
                    entry,
                    definition,
                    field(function, 0),
                    class.reference_arity(method),
                );
                if priority <= *best {
                    continue;
                }
                // Only the selected MethodSpec supplies the entry ABI. A
                // concrete body superseding it must clear the previous fact.
                fully_shared[definition] = class.shared_method(method);
                *best = priority;
                addresses[definition] = Some(entry);
            }
        }
        fully_shared
    }

    fn instance_arguments(&self, insts: Table, index: u32, types: &[TypeDef]) -> Option<Arguments> {
        let address = self.pointer(insts.slot(index)?)?;
        let args = self.table(address, 8)?;
        // GenericParameter.number is a 16-bit ordinal.
        if args.count == 0 || args.count > u16::MAX as u32 {
            return None;
        }
        let mut stats = Arguments {
            total: args.count,
            ..Default::default()
        };
        for i in 0..args.count {
            let t = self.type_at(self.pointer(args.slot(i)?)?)?;
            if t.by_ref {
                continue;
            }
            let definition = t.definition.and_then(|d| types.get(d as usize));
            match t.kind {
                0x11 | 0x12
                    if definition.is_some_and(|d| {
                        matches!(
                            d.name.as_str(),
                            "__Il2CppFullySharedGenericType"
                                | "__Il2CppFullySharedGenericStructType"
                        )
                    }) =>
                {
                    stats.placeholders += 1
                }
                0x0e | 0x12 | 0x14 | 0x1c | 0x1d => stats.references += 1,
                0x15 if definition.is_some_and(|d| d.bitfield & 1 == 0) => stats.references += 1,
                _ => {}
            }
        }
        Some(stats)
    }

    fn generic_tables(&self) -> Option<GenericTables<'_>> {
        let registration = self.metadata.as_ref()?.address;
        let insts = self.table(registration + 0x10, 8)?;
        let functions = self.table(registration + 0x20, 12)?;
        let specs = self.table(registration + 0x40, 12)?;
        let pointers = self.table(self.code? + 0x10, 8)?;
        let spec_rows = self.bytes_at(specs.base, specs.count as usize * 12)?;
        // Newer tables add an adjustor thunk index. Determine the layout
        // from all indices before allowing a candidate to affect a method.
        for (stride, pointer_offset) in [(16, 4), (12, 4), (24, 8)] {
            let Some(bytes) = self.bytes_at(functions.base, functions.count as usize * stride)
            else {
                continue;
            };
            let rows = bytes.chunks_exact(stride);
            if rows.clone().all(|r| {
                let pointer = field(r, pointer_offset);
                field(r, 0) < specs.count && (pointer == u32::MAX || pointer < pointers.count)
            }) {
                return Some(GenericTables {
                    functions: rows,
                    pointer_offset,
                    specs: spec_rows.as_chunks::<12>().0,
                    pointers,
                    insts,
                });
            }
        }
        None
    }
}

#[test]
fn shared_body_preference_is_independent_of_argument_order() {
    let reference = Arguments {
        references: 1,
        placeholders: 0,
        total: 1,
    };
    let erased = Arguments {
        references: 0,
        placeholders: 1,
        total: 1,
    };
    let concrete = Arguments {
        references: 0,
        placeholders: 0,
        total: 1,
    };
    assert!(reference.priority(reference) > erased.priority(erased));
    assert!(erased.priority(erased) > reference.priority(erased));
    assert!(reference.priority(erased) > reference.priority(concrete));
    assert_eq!(reference.priority(concrete), concrete.priority(reference));
    assert_eq!(concrete.priority(concrete), (0, 0));
}

#[test]
fn class_storage_rejects_placeholders_mixed_arguments_and_method_specs() {
    let none = Arguments::default();
    let mut pair = Arguments {
        references: 2,
        total: 2,
        ..none
    };
    assert_eq!(pair.reference_arity(none), 2);
    assert_eq!(pair.reference_arity(pair), 0);
    pair.references = 1;
    assert_eq!(pair.reference_arity(none), 0);
    pair.placeholders = 1;
    assert_eq!(pair.reference_arity(none), 0);
    assert_eq!(none.reference_arity(none), 0);
}

#[test]
fn shared_byref_requires_fully_erased_contexts() {
    let erased = |n| Arguments {
        total: n,
        placeholders: n,
        ..Default::default()
    };
    let mut concrete = erased(2);
    concrete.placeholders = 1;
    assert_eq!(erased(0).shared_method(erased(2)), (0, 2));
    assert_eq!(erased(1).shared_method(erased(2)), (1, 2));
    assert_eq!(erased(2).shared_method(erased(1)), (2, 1));
    assert_eq!(erased(1).shared_method(erased(0)), (1, 0));
    assert_eq!(concrete.shared_method(erased(0)), (0, 0));
    assert_eq!(concrete.shared_method(erased(2)), (0, 0));
    assert_eq!(erased(1).shared_method(concrete), (0, 0));
}
