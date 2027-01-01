//! CLR delegates have four runtime-supplied methods but one C# declaration.
//! Validate the entire contract. Never fold a user implementation, overload,
//! additional state or a partially stripped family into a declaration.
use super::{Batch, Model, Row, Status, bare, ident, namespace};
use crate::metadata::{MethodDef, TypeDef};
use anyhow::Result;
use std::io::Write;

fn runtime(f: &MethodDef<'_>, owner: usize, name: &str) -> bool {
    f.declaring_type as usize == owner
        && f.name == name
        && f.generic_container == -1
        && f.impl_flags == 3
        && f.flags == if name == ".ctor" { 0x1886 } else { 0x1c6 }
}

fn class(m: &Model<'_>, index: i32, name: &str) -> Option<()> {
    let t = m.info(index.try_into().ok()?)?;
    let id = t.definition? as usize;
    let d = m.md.types.get(id)?;
    let assembly = &m.md.images.get(*m.image_of_type.get(id)?)?.name;
    (t.kind == 0x12
        && !t.by_ref
        && d.namespace == "System"
        && d.name == name
        && matches!(
            assembly.as_str(),
            "mscorlib.dll" | "System.Private.CoreLib.dll"
        ))
    .then_some(())
}

fn access(d: &TypeDef) -> Option<&'static str> {
    match d.flags & 7 {
        0 => Some("internal"),
        1 | 2 => Some("public"),
        3 => Some("private"),
        4 => Some("protected"),
        5 => Some("internal"),
        6 => Some("private protected"),
        7 => Some("protected internal"),
        _ => None,
    }
}

fn type_params(m: &Model<'_>, i: usize, d: &TypeDef) -> Option<String> {
    if d.generic_container == -1 {
        return (!d.name.contains('`')).then(String::new);
    }
    let c = m.md.generic_containers.get(d.generic_container as usize)?;
    if c.owner as usize != i
        || c.is_method
        || !(1..=64).contains(&c.parameter_count)
        || !d.name.ends_with(&format!("`{}", c.parameter_count))
    {
        return None;
    }
    let mut names = Vec::new();
    for n in 0..c.parameter_count {
        let p =
            m.md.generic_parameters
                .get(c.parameter_start.checked_add(n)? as usize)?;
        if p.constraint_count != 0
            || p.owner as i32 != d.generic_container
            || u32::from(p.number) != n
            || p.flags != 0
        {
            return None;
        }
        let name = ident(&p.name);
        if names.contains(&name) {
            return None;
        }
        names.push(name);
    }
    Some(format!("<{}>", names.join(", ")))
}

fn members(m: &Model<'_>, i: usize, d: &TypeDef) -> Option<usize> {
    if d.method_count != 4
        || d.flags & 0x1a0 != 0x100
        || d.bitfield & 3 != 0
        || d.field_count != 0
        || d.property_count != 0
        || d.event_count != 0
        || d.nested_count != 0
        || d.interface_count != 0
    {
        return None;
    }
    class(m, d.parent_type, "MulticastDelegate")?;
    let start = d.method_start as usize;
    let [ctor, invoke, begin, end] = m.md.methods.get(start..start + 4)? else {
        return None;
    };
    for (f, name) in [
        (ctor, ".ctor"),
        (invoke, "Invoke"),
        (begin, "BeginInvoke"),
        (end, "EndInvoke"),
    ] {
        if !runtime(f, i, name) {
            return None;
        }
    }
    let [target, method] = ctor.parameters.as_slice() else {
        return None;
    };
    for (id, kind) in [
        (target.type_index, 0x1c),
        (method.type_index, 0x18),
        (ctor.return_type, 1),
    ] {
        let t = m.info(id as u32)?;
        if t.by_ref || t.kind != kind {
            return None;
        }
    }
    let [args @ .., callback, state] = begin.parameters.as_slice() else {
        return None;
    };
    let [refs @ .., async_result] = end.parameters.as_slice() else {
        return None;
    };
    class(m, callback.type_index, "AsyncCallback")?;
    class(m, begin.return_type, "IAsyncResult")?;
    class(m, async_result.type_index, "IAsyncResult")?;
    if target.type_index != state.type_index
        || invoke.return_type != end.return_type
        || !args
            .iter()
            .map(|p| p.type_index)
            .eq(invoke.parameters.iter().map(|p| p.type_index))
        || !refs.iter().map(|p| p.type_index).eq(invoke
            .parameters
            .iter()
            .filter_map(|p| m.info(p.type_index as u32)?.by_ref.then_some(p.type_index)))
    {
        return None;
    }
    Some(start + 1)
}

pub(super) struct Decl<'a> {
    owner: Option<&'a TypeDef>,
    signature: String,
}

pub(super) fn declaration<'a>(m: &'a Model<'_>, i: usize) -> Option<Decl<'a>> {
    let d = m.md.types.get(i)?;
    let invoke = members(m, i, d)?;
    let owner = if d.declaring_type < 0 {
        if d.flags & 7 > 1 {
            return None;
        }
        None
    } else {
        let parent = m.info(d.declaring_type as u32)?.definition? as usize;
        let outer = m.md.types.get(parent)?;
        if outer.declaring_type >= 0
            || outer.generic_container >= 0
            || outer.flags & 0x20 != 0
            || outer.bitfield & 3 != 0
            || d.flags & 7 < 2
            || m.image_of_type.get(parent)? != m.image_of_type.get(i)?
            || !nested(m, outer)?.contains(&(i as u32))
        {
            return None;
        }
        Some(outer)
    };
    let f = &m.md.methods[invoke];
    let ty = |mut t: crate::native::TypeInfo| {
        t.by_ref = false;
        super::bases::spelling(m, i, t, 0, &mut 128)
    };
    let ret = m.info(f.return_type as u32)?;
    if ret.by_ref {
        return None;
    }
    let result = if ret.kind == 1 {
        "void".to_owned()
    } else {
        ty(ret)?
    };
    let mut args = Vec::new();
    for (_, name, id) in m.params(f).into_iter().skip(1) {
        let t = m.info(id as u32)?;
        // Optional/default values, explicit marshalling and parameter
        // attributes cannot be expressed by this simple spelling.
        if t.attributes & !3 != 0 || (!t.by_ref && t.attributes != 0) {
            return None;
        }
        let prefix = if t.by_ref {
            match t.attributes & 3 {
                0 => "ref ",
                2 => "out ",
                _ => return None,
            }
        } else {
            ""
        };
        args.push(format!("{prefix}{} {name}", ty(t)?));
    }
    let signature = format!(
        "{} delegate {result} {}{}({});",
        access(d)?,
        bare(&d.name),
        type_params(m, i, d)?,
        args.join(", ")
    );
    Some(Decl { owner, signature })
}

fn nested<'a>(m: &'a Model<'_>, d: &TypeDef) -> Option<&'a [u32]> {
    let start = d.nested_start as usize;
    m.md.nested_types
        .get(start..start + d.nested_count as usize)
}
pub(super) fn partial(m: &Model<'_>, id: usize) -> bool {
    let d = &m.md.types[id];
    nested(m, d).is_some_and(|ids| {
        ids.iter().any(|&i| {
            declaration(m, i as usize).is_some_and(|a| a.owner.is_some_and(|t| std::ptr::eq(t, d)))
        })
    })
}

impl Decl<'_> {
    pub(super) fn write(
        self,
        batch: &Batch<'_, '_>,
        tid: usize,
        out: &mut impl Write,
    ) -> Result<Vec<Row>> {
        let m = batch.model;
        let d = &m.md.types[tid];
        let ns = &self.owner.unwrap_or(d).namespace;
        if !ns.is_empty() {
            writeln!(out, "namespace {};\n", namespace(ns))?
        }
        writeln!(out, "// Type {tid}, token 0x{:08X}", d.token)?;
        if let Some(outer) = self.owner {
            writeln!(
                out,
                "{} partial class {}\n{{",
                access(outer).unwrap(),
                bare(&outer.name)
            )?;
        }
        let mut rows = Vec::new();
        for id in d.method_start..d.method_start + d.method_count {
            let id = id as usize;
            let f = &m.md.methods[id];
            let pc = m.addresses[id].map_or(String::new(), |addr| format!(", VA 0x{addr:X}"));
            writeln!(
                out,
                "    // Method {id}, token 0x{:08X}{pc} (runtime delegate {})",
                f.token, f.name
            )?;
            // Keep the underlying stub's IR and binding counts available for
            // diagnostics. A declaration does not prove any native helper target.
            let mut r = batch.recover(id, |_| Ok(()))?;
            if matches!(r.status, Status::Partial | Status::Emitted) {
                r.diagnostic = format!(
                    "runtime delegate {} (native stub metrics) {}",
                    f.name, r.diagnostic
                )
                .trim_end()
                .to_owned();
                r.status = Status::RuntimeDelegate;
            }
            rows.push(r);
        }
        writeln!(
            out,
            "{}{}",
            if self.owner.is_some() { "    " } else { "" },
            self.signature
        )?;
        if self.owner.is_some() {
            writeln!(out, "}}")?
        }
        Ok(rows)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn reject_lookalikes_with_user_code_or_distinct_contracts() {
        let mut f = MethodDef {
            name: "Invoke".into(),
            declaring_type: 4,
            token: 0,
            return_type: 0,
            flags: 0x1c6,
            impl_flags: 3,
            slot: 0,
            generic_container: -1,
            parameter_start: 0,
            parameters: Vec::new(),
        };
        assert!(runtime(&f, 4, "Invoke"));
        assert!(!runtime(&f, 5, "Invoke"));
        assert!(!runtime(&f, 4, "EndInvoke"));
        f.impl_flags = 0;
        assert!(!runtime(&f, 4, "Invoke"));
        f.impl_flags = 3;
        f.flags |= 0x10;
        assert!(!runtime(&f, 4, "Invoke"));
        f.flags = 0x1c6;
        f.generic_container = 0;
        assert!(!runtime(&f, 4, "Invoke"));
    }
}
