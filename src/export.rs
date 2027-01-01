//! Stream each type directly to its file. Only a bounded number of types'
//! manifest rows are buffered, and are committed in metadata order.
use crate::{
    emit::{self, Recovered},
    model::{Model, access, bare, ident, namespace, user_image},
};
use anyhow::{Context, Result, ensure};
use rayon::prelude::*;
use std::{
    fs::{self, File},
    io::{BufWriter, Write},
    path::Path,
    sync::Mutex,
    time::Instant,
};

mod bases;
mod delegates;
mod enums;
mod properties;

const LARGE_METHOD: usize = 16_384;
// File bodies stream to disk. Bound the pending manifest by row count
// as well as type count, while permitting one indivisible oversized type.
fn windows<'a>(
    mut types: &'a [usize],
    threads: usize,
    rows: impl Fn(usize) -> usize + 'a,
) -> impl Iterator<Item = &'a [usize]> {
    let max_types = threads.saturating_mul(128).clamp(128, 2048);
    let max_rows = threads.saturating_mul(1024).clamp(1024, 16384);
    std::iter::from_fn(move || {
        if types.is_empty() {
            return None;
        }
        let mut count = 0usize;
        let mut n = 0;
        for &ty in types.iter().take(max_types) {
            count = count.saturating_add(rows(ty));
            if n > 0 && count > max_rows {
                break;
            }
            n += 1;
        }
        let (chunk, rest) = types.split_at(n);
        types = rest;
        Some(chunk)
    })
}

// A long method near the end of a window can stall all workers. Start
// expensive types first, without changing file or diagnostic ordering.
fn estimated_work(model: &Model<'_>, tid: usize, limit: usize) -> usize {
    let ty = &model.md.types[tid];
    (ty.method_start..ty.method_start + ty.method_count)
        .map(|id| {
            let id = id as usize;
            if model.addresses[id].is_some() {
                model.body(id, limit).map_or(0, |(_, b)| b.len() / 4)
            } else {
                0
            }
        })
        .fold(ty.field_count as usize, usize::saturating_add)
}

const MANIFEST: [&str; 22] = [
    "image",
    "type_index",
    "namespace",
    "type_name",
    "method_index",
    "token",
    "method",
    "address",
    "status",
    "instructions",
    "blocks",
    "opaque",
    "unresolved_calls",
    "gotos",
    "source",
    "diagnostic",
    "elapsed_us",
    "edges",
    "phis",
    "invalid",
    "skipped_words",
    "native_references",
];
const COVERAGE: [&str; 21] = [
    "image",
    "types",
    "fields",
    "methods",
    "addressed",
    "emitted",
    "partial",
    "no_address",
    "over_limit",
    "failed",
    "instructions",
    "blocks",
    "opaque",
    "unresolved_calls",
    "gotos",
    "edges",
    "phis",
    "invalid",
    "skipped_words",
    "native_references",
    "runtime_delegate",
];

#[derive(Default, Debug)]
struct Counts {
    types: usize,
    fields: usize,
    methods: usize,
    addressed: usize,
    emitted: usize,
    runtime_delegate: usize,
    partial: usize,
    no_address: usize,
    over_limit: usize,
    failed: usize,
    instructions: usize,
    blocks: usize,
    opaque: usize,
    unresolved_calls: usize,
    gotos: usize,
    edges: usize,
    phis: usize,
    invalid: usize,
    skipped_words: usize,
    native_references: usize,
}

#[derive(Debug, PartialEq, Eq, Clone, Copy)]
pub(crate) enum Status {
    RuntimeDelegate,
    Emitted,
    Partial,
    Missing,
    OverLimit,
    Failed,
}

impl Status {
    // Include native memory helpers, inputs and effects even when the
    // underlying machine operation was recognized by the decoder.
    fn classify(
        source: &str,
        opaque: usize,
        unresolved_calls: usize,
        invalid: usize,
    ) -> (Self, usize) {
        let references = source.matches("Native.").count();
        let status = if opaque > 0
            || unresolved_calls > 0
            || invalid > 0
            || references > 0 && crate::emit::native_refs::contains(source)
        {
            Self::Partial
        } else {
            Self::Emitted
        };
        (status, references)
    }

    pub(crate) fn label(self) -> &'static str {
        match self {
            Self::RuntimeDelegate => "runtime_delegate",
            Self::Emitted => "emitted",
            Self::Partial => "partial",
            Self::Missing => "no_address",
            Self::OverLimit => "over_limit",
            Self::Failed => "failed",
        }
    }
}

pub(crate) struct Row {
    pub(crate) id: usize,
    pub(crate) status: Status,
    pub(crate) instructions: usize,
    pub(crate) blocks: usize,
    pub(crate) opaque: usize,
    pub(crate) unresolved_calls: usize,
    pub(crate) gotos: usize,
    pub(crate) edges: usize,
    pub(crate) phis: usize,
    pub(crate) invalid: usize,
    pub(crate) skipped_words: usize,
    pub(crate) native_references: usize,
    pub(crate) diagnostic: String,
    pub(crate) elapsed_us: u128,
}

impl Counts {
    fn add_type(&mut self, fields: u32, rows: &[Row]) {
        self.types += 1;
        self.fields += fields as usize;
        for row in rows {
            self.methods += 1;
            if row.status != Status::Missing {
                self.addressed += 1;
            }
            match row.status {
                Status::RuntimeDelegate => self.runtime_delegate += 1,
                Status::Missing => self.no_address += 1,
                Status::Failed => self.failed += 1,
                Status::OverLimit => self.over_limit += 1,
                Status::Emitted | Status::Partial => {
                    self.emitted += 1;
                    self.partial += usize::from(row.status == Status::Partial);
                    self.instructions += row.instructions;
                    self.blocks += row.blocks;
                    self.opaque += row.opaque;
                    self.unresolved_calls += row.unresolved_calls;
                    self.gotos += row.gotos;
                    self.edges += row.edges;
                    self.phis += row.phis;
                    self.invalid += row.invalid;
                    self.skipped_words += row.skipped_words;
                    self.native_references += row.native_references;
                }
            }
        }
    }

    fn write(&self, csv: &mut csv::Writer<File>, image: &str) -> Result<()> {
        csv.write_record([
            image,
            &self.types.to_string(),
            &self.fields.to_string(),
            &self.methods.to_string(),
            &self.addressed.to_string(),
            &self.emitted.to_string(),
            &self.partial.to_string(),
            &self.no_address.to_string(),
            &self.over_limit.to_string(),
            &self.failed.to_string(),
            &self.instructions.to_string(),
            &self.blocks.to_string(),
            &self.opaque.to_string(),
            &self.unresolved_calls.to_string(),
            &self.gotos.to_string(),
            &self.edges.to_string(),
            &self.phis.to_string(),
            &self.invalid.to_string(),
            &self.skipped_words.to_string(),
            &self.native_references.to_string(),
            &self.runtime_delegate.to_string(),
        ])?;
        Ok(())
    }
}

// The index prefix prevents collisions on case-insensitive filesystems,
// generated identifiers with identical normalized names, and device names.
// Metadata never contributes a path separator, extension or parent component.
fn component(index: usize, label: &str) -> String {
    let slug: String = label
        .chars()
        .take(48)
        .map(|c| {
            if c.is_alphanumeric() || matches!(c, '-' | '_') {
                c
            } else {
                '_'
            }
        })
        .collect();
    format!("{index:08}_{slug}")
}

fn selected(image: &str, count: u32, query: &str) -> bool {
    if query.eq_ignore_ascii_case("all") {
        return user_image(image);
    }
    if query.eq_ignore_ascii_case("auto") {
        return count > 2 && user_image(image);
    }
    query
        .split(',')
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .any(|s| {
            image.eq_ignore_ascii_case(s)
                || image.rsplit_once('.').is_some_and(|(stem, ext)| {
                    stem.eq_ignore_ascii_case(s) && ext.eq_ignore_ascii_case("dll")
                })
        })
}
fn default_image<'a>(model: &'a Model<'_>) -> &'a str {
    let mut names = model
        .md
        .images
        .iter()
        .filter(|im| selected(&im.name, im.type_count, "auto"));
    if let Some(first) = names.next() {
        return if names.next().is_some() {
            "all"
        } else {
            &first.name
        };
    }
    model
        .md
        .images
        .iter()
        .find(|im| user_image(&im.name) && im.type_count > 0)
        .map_or("Assembly-CSharp.dll", |im| &im.name)
}

fn matches_type(name: &str, namespace: &str, query: &str) -> bool {
    let skip = query
        .get(..5)
        .is_some_and(|s| s.eq_ignore_ascii_case("skip:"));
    let terms = if skip { &query[5..] } else { query };
    let qualified = format!("{namespace}.{name}");
    let simple = name.split('`').next().unwrap_or(name);
    skip != terms.split(',').map(str::trim).any(|s| {
        [simple, name, &qualified]
            .iter()
            .any(|n| n.eq_ignore_ascii_case(s))
    })
}

fn select_types(
    model: &Model<'_>,
    im: &crate::metadata::Image,
    filter: Option<&str>,
) -> Vec<usize> {
    let range = im.type_start as usize..(im.type_start + im.type_count) as usize;
    let Some(q) = filter.map(str::trim).filter(|q| !q.is_empty()) else {
        return range.collect();
    };
    let limit = q.parse::<usize>().ok();
    let mut todo: Vec<_> = range
        .clone()
        .filter(|&id| {
            let t = &model.md.types[id];
            t.declaring_type < 0 && (limit.is_some() || matches_type(&t.name, &t.namespace, q))
        })
        .take(limit.unwrap_or(usize::MAX))
        .collect();
    let mut selected = std::collections::HashSet::new();
    while let Some(id) = todo.pop() {
        if !range.contains(&id) || !selected.insert(id) {
            continue;
        }
        let t = &model.md.types[id];
        todo.extend(
            model
                .md
                .nested_types
                .iter()
                .skip(t.nested_start as usize)
                .take(t.nested_count as usize)
                .map(|v| *v as usize),
        );
    }
    range.filter(|id| selected.contains(id)).collect()
}

fn create(output: &Path, relative: &str) -> Result<File> {
    let path = output.join(relative);
    File::create_new(&path).with_context(|| format!("creating {}", path.display()))
}

pub(crate) fn prepare(output: &Path) -> Result<()> {
    fs::create_dir_all(output)?;
    ensure!(
        fs::symlink_metadata(output)?.is_dir(),
        "output must be a directory, not a symlink"
    );
    ensure!(
        fs::read_dir(output)?.next().is_none(),
        "choose an empty export directory: {}",
        output.display()
    );
    Ok(())
}

fn write_fields(
    model: &Model<'_>,
    tid: usize,
    writer: &mut impl Write,
    initial: &emit::Initializers,
) -> Result<()> {
    let ty = &model.md.types[tid];
    for ordinal in 0..ty.field_count {
        let f = &model.md.fields[(ty.field_start + ordinal) as usize];
        let flags = model
            .native
            .type_info(f.type_index as u32)
            .map(|info| info.attributes);
        let visibility = flags.map_or("", access);
        let static_modifier = if flags.is_some_and(|n| n & 0x10 != 0) {
            "static "
        } else {
            ""
        };
        let readonly = if flags.is_some_and(|n| n & 0x20 != 0) {
            "readonly "
        } else {
            ""
        };
        let offset = model
            .native
            .field_offset(tid as u32, ordinal)
            .map_or(String::new(), |v| format!(", offset {v}"));
        let literal = if flags.is_some_and(|n| n & 0x40 != 0) {
            ", literal value omitted"
        } else {
            ""
        };
        let assignment = initial
            .get(&ordinal)
            .map_or_else(String::new, |value| format!(" = {value}"));
        writeln!(
            writer,
            "    {visibility} {static_modifier}{readonly}{} {}{assignment}; // 0x{:08X}{offset}{literal}",
            model.ty(f.type_index),
            ident(&f.name),
            f.token
        )?;
    }
    Ok(())
}

pub(crate) struct Batch<'a, 'data> {
    model: &'a Model<'data>,
    output: &'a Path,
    limit: usize,
    large: &'a Mutex<()>,
}

impl<'a, 'data> Batch<'a, 'data> {
    pub(crate) fn new(
        model: &'a Model<'data>,
        output: &'a Path,
        limit: usize,
        large: &'a Mutex<()>,
    ) -> Self {
        Self {
            model,
            output,
            limit,
            large,
        }
    }

    // Keep the permit until the potentially large source has been written.
    pub(crate) fn recover(&self, id: usize, save: impl FnOnce(&str) -> Result<()>) -> Result<Row> {
        self.recover_member(id, None, save)
    }
    fn recover_member(
        &self,
        id: usize,
        initial: Option<&mut emit::Initializers>,
        save: impl FnOnce(&str) -> Result<()>,
    ) -> Result<Row> {
        let model = self.model;
        let start = Instant::now();
        let address = model.addresses[id];
        let mut row = Row {
            id,
            status: Status::Missing,
            instructions: 0,
            blocks: 0,
            opaque: 0,
            unresolved_calls: 0,
            gotos: 0,
            edges: 0,
            phis: 0,
            invalid: 0,
            skipped_words: 0,
            native_references: 0,
            diagnostic: String::new(),
            elapsed_us: 0,
        };
        let mut permit = None;
        if address.is_some() {
            let result = model.body_with_frame(id, usize::MAX).and_then(
                |body| -> Result<Option<Recovered>> {
                    let bytes = body.bytes;
                    row.instructions = bytes.len() / 4;
                    if row.instructions > self.limit {
                        return Ok(None);
                    }
                    if row.instructions >= LARGE_METHOD {
                        permit = Some(self.large.lock().unwrap_or_else(|e| e.into_inner()));
                    }
                    let recovered = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                        emit::recover_member(model, id, self.limit, false, body, initial)
                    }))
                    .map_err(|_| anyhow::anyhow!("method recovery panicked"))??;
                    ensure!(!recovered.source.trim().is_empty(), "no source emitted");
                    Ok(Some(recovered))
                },
            );
            match result {
                Ok(Some(body)) => {
                    row.instructions = body.instructions;
                    row.blocks = body.blocks;
                    row.opaque = body.opaque;
                    row.unresolved_calls = body.unresolved_calls;
                    row.gotos = body.gotos;
                    row.edges = body.edges;
                    row.phis = body.phis;
                    row.invalid = body.invalid;
                    row.skipped_words = body.skipped_words;
                    (row.status, row.native_references) = Status::classify(
                        &body.source,
                        row.opaque,
                        row.unresolved_calls,
                        row.invalid,
                    );
                    if let Some(issue) = body.exceptions.diagnostic() {
                        row.status = Status::Partial;
                        row.diagnostic = issue;
                    }
                    save(&body.source)?;
                }
                Ok(None) => {
                    row.status = Status::OverLimit;
                    row.diagnostic = format!(
                        "{} instructions exceed limit {}",
                        row.instructions, self.limit
                    );
                }
                Err(e) => {
                    row.status = Status::Failed;
                    row.diagnostic = format!("{e:#}");
                }
            }
        }
        drop(permit);
        row.elapsed_us = start.elapsed().as_micros();
        Ok(row)
    }

    fn method(
        &self,
        id: usize,
        writer: &mut impl Write,
        initial: Option<&mut emit::Initializers>,
    ) -> Result<Row> {
        let model = self.model;
        let address = model.addresses[id];
        let token = model.md.methods[id].token;
        writeln!(
            writer,
            "\n    // Method {id}, token 0x{token:08X}{}",
            address.map_or(String::new(), |a| format!(", VA 0x{a:X}"))
        )?;
        let row = self.recover_member(id, initial, |source| {
            for line in source.lines() {
                writer.write_all(b"    ")?;
                writer.write_all(line.as_bytes())?;
                writer.write_all(b"\n")?;
            }
            Ok(())
        })?;
        if row.status == Status::Missing && model.is_abstract_declaration(id) {
            writeln!(writer, "    {};", model.signature(id))?;
        } else if !matches!(row.status, Status::Emitted | Status::Partial) {
            // A metadata signature is not an implementation. In particular, no
            // address can be expected for many interface and generic methods.
            writeln!(
                writer,
                "    // [{}] {}",
                row.status.label(),
                model.signature(id)
            )?;
        }
        Ok(row)
    }

    fn write_type(&self, directory: &str, tid: usize) -> Result<(String, Vec<Row>)> {
        let model = self.model;
        let ty = &model.md.types[tid];
        let relative = format!("{directory}/{}.cs", component(tid, &ty.name));
        let mut out = BufWriter::new(create(self.output, &relative)?);
        writeln!(
            out,
            "// Khymics recovery output. Unavailable bodies are shown as signatures in comments."
        )?;
        if let Some(decl) = delegates::declaration(model, tid) {
            let rows = decl.write(self, tid, &mut out)?;
            out.flush()?;
            return Ok((relative, rows));
        }
        if !ty.namespace.is_empty() {
            writeln!(out, "namespace {};\n", namespace(&ty.namespace))?;
        }
        let access = if matches!(ty.flags & 7, 1 | 2) {
            "public"
        } else {
            "internal"
        };
        let kind = if ty.flags & 0x20 != 0 {
            "interface"
        } else if ty.bitfield & 1 != 0 {
            "struct"
        } else {
            "class"
        };
        writeln!(out, "// Type {tid}, token 0x{:08X}", ty.token)?;
        if ty.declaring_type >= 0 {
            writeln!(out, "// Nested inside {}", model.ty(ty.declaring_type))?;
        }
        if enums::write(model, tid, access, &mut out)? {
            out.flush()?;
            return Ok((relative, Vec::new()));
        }
        if ty.bitfield & 2 != 0 {
            writeln!(out, "// Enum storage, literal values omitted")?;
        }
        writeln!(
            out,
            "{access} {}{}{kind} {}{}{}\n{{",
            match (kind, ty.flags & 0x180) {
                ("class", 0x80) => "abstract ",
                ("class", 0x100) => "sealed ",
                _ => "",
            },
            if delegates::partial(model, tid) {
                "partial "
            } else {
                ""
            },
            bare(&ty.name),
            model.generic(ty.generic_container),
            bases::suffix(model, tid)
        )?;
        // Buffer at most one small constructor. Never run a second
        // recovery pass or alter method order in the type and manifest.
        let mut initial = emit::Initializers::new();
        let mut staged = None;
        let range = ty.method_start..ty.method_start + ty.method_count;
        if kind == "class" && ty.field_count > 0 && ty.generic_container < 0 {
            let mut constructors = range
                .clone()
                .filter(|&i| model.md.methods[i as usize].name == ".ctor");
            if let Some(id) = constructors.next()
                && constructors.next().is_none()
                && model.md.methods[id as usize].declaring_type as usize == tid
                && model.md.methods[id as usize].parameters.is_empty()
                && model.body(id as usize, self.limit.min(1024)).is_ok()
            {
                let mut text = Vec::new();
                let row = self.method(id as usize, &mut text, Some(&mut initial))?;
                if !matches!(row.status, Status::Emitted | Status::Partial) {
                    initial.clear();
                }
                staged = Some((id, text, row));
            }
        }
        write_fields(model, tid, &mut out, &initial)?;
        let mut rows = Vec::with_capacity(ty.method_count as usize);
        let mut range = range.peekable();
        while let Some(id) = range.next() {
            if let Some(prop) = model.projected_property(id as usize)
                && prop.first == id as usize
                && (!prop.paired || range.peek() == Some(&(id + 1)))
                && (prop.first..=prop.first + usize::from(prop.paired))
                    .all(|i| model.body(i, self.limit.min(1024)).is_ok())
            {
                let mut buffers = [Vec::new(), Vec::new()];
                let mut successful = true;
                for (i, buffer) in buffers
                    .iter_mut()
                    .enumerate()
                    .take(1 + usize::from(prop.paired))
                {
                    let row = self.method(prop.first + i, buffer, None)?;
                    successful &= matches!(row.status, Status::Emitted | Status::Partial);
                    rows.push(row);
                }
                if prop.paired {
                    range.next();
                }
                let get = properties::accessor(std::str::from_utf8(&buffers[0])?, "get");
                let set = properties::accessor(std::str::from_utf8(&buffers[1])?, "set");
                if successful
                    && let Some(get) = get
                    && (!prop.paired || set.is_some())
                {
                    writeln!(
                        out,
                        "\n    {}\n    {{\n{}{}    }}",
                        prop.header(model),
                        get,
                        set.unwrap_or_default()
                    )?;
                } else {
                    for bytes in buffers {
                        out.write_all(&bytes)?;
                    }
                }
            } else if let Some((_, text, row)) = staged.take_if(|(i, _, _)| *i == id) {
                out.write_all(&text)?;
                rows.push(row);
            } else {
                rows.push(self.method(id as usize, &mut out, None)?);
            }
        }
        writeln!(out, "}}")?;
        out.flush()?;
        Ok((relative, rows))
    }
}

fn report(output: &Path, totals: &Counts, elapsed: f64) -> Result<()> {
    let mut out = BufWriter::new(create(output, "coverage.md")?);
    writeln!(out, "# IL2CPP export coverage\n")?;
    writeln!(
        out,
        "Time spent in batch export was {elapsed:.3} seconds. Input loading and registration discovery are excluded.\n"
    )?;
    writeln!(out, "| Measure | Count |\n| --- | ---: |")?;
    for (name, count) in [
        ("Types", totals.types),
        ("Fields", totals.fields),
        ("Method definitions", totals.methods),
        ("With a registered address", totals.addressed),
        ("Emitted bodies", totals.emitted),
        (
            "Runtime methods represented by delegate declarations",
            totals.runtime_delegate,
        ),
        (
            "Emitted with Native. references, opaque effects, unresolved calls, pending exceptions or invalid words",
            totals.partial,
        ),
        ("No native address", totals.no_address),
        ("Over the instruction limit", totals.over_limit),
        ("Recovery failed", totals.failed),
        ("Instructions in emitted bodies", totals.instructions),
        ("Blocks", totals.blocks),
        ("Opaque effects or inputs", totals.opaque),
        ("Native. references", totals.native_references),
        ("CFG edges", totals.edges),
        ("SSA phi nodes", totals.phis),
        ("Invalid words", totals.invalid),
        (
            "Range words outside the reached graph",
            totals.skipped_words,
        ),
        ("Unresolved calls", totals.unresolved_calls),
        ("Goto statements", totals.gotos),
    ] {
        writeln!(out, "| {name} | {count} |")?;
    }
    writeln!(
        out,
        "\nThe emitted count includes partial bodies. Runtime delegate rows retain native stub metrics in the manifest but are excluded from body totals. Emission does not establish compilability or semantic equivalence. A method without a registered address may be abstract, generic or stripped. Nested types are written separately. The manifest links each selected definition to a file and records skipped or failed bodies."
    )?;
    out.flush()?;
    Ok(())
}

pub fn export(
    model: &Model<'_>,
    output: &Path,
    image: &str,
    filter: Option<&str>,
    jobs: usize,
    limit: usize,
    strict: bool,
) -> Result<()> {
    let started = Instant::now();
    let image = if image.eq_ignore_ascii_case("auto") {
        default_image(model)
    } else {
        image
    };
    let mut plan = Vec::new();
    for (index, im) in model.md.images.iter().enumerate() {
        if !selected(&im.name, im.type_count, image) {
            continue;
        }
        let types = select_types(model, im, filter);
        if !types.is_empty() {
            plan.push((index, types));
        }
    }
    ensure!(!plan.is_empty(), "no matching images and types");
    let pool = rayon::ThreadPoolBuilder::new()
        .num_threads(jobs)
        .stack_size(8 * 1024 * 1024)
        .build()?;
    let threads = pool.current_num_threads();
    let large = Mutex::new(());
    let batch = Batch::new(model, output, limit, &large);
    prepare(output)?;
    let mut log = create(output, "export.log")?;
    let mut methods = csv::WriterBuilder::new()
        .has_headers(false)
        .from_writer(create(output, "manifest.csv")?);
    let mut coverage = csv::WriterBuilder::new()
        .has_headers(false)
        .from_writer(create(output, "coverage.csv")?);
    methods.write_record(MANIFEST)?;
    coverage.write_record(COVERAGE)?;
    writeln!(
        log,
        "metadata={} images={} workers={threads} limit={limit} strict={strict} large_threshold={LARGE_METHOD}",
        model.md.version,
        plan.len()
    )?;
    let mut totals = Counts::default();
    for (index, types) in plan {
        let im = &model.md.images[index];
        let directory = component(index, im.name.strip_suffix(".dll").unwrap_or(&im.name));
        fs::create_dir(output.join(&directory))?;
        let mut image_counts = Counts::default();
        writeln!(log, "start image={:?} types={}", im.name, types.len())?;
        for chunk in windows(&types, threads, |tid| {
            model.md.types[tid].method_count as usize
        }) {
            let mut order: Vec<_> = (0..chunk.len()).collect();
            if threads > 1 && chunk.len() > threads {
                order.sort_by_cached_key(|&i| {
                    std::cmp::Reverse(estimated_work(model, chunk[i], limit))
                });
            }
            // Dynamic work distribution across the entire window. Each
            // file has one writer. The manifest still follows metadata.
            let mut results: Vec<_> = pool.install(|| {
                order
                    .into_iter()
                    .par_bridge()
                    .map(|i| (i, batch.write_type(&directory, chunk[i])))
                    .collect()
            });
            results.sort_unstable_by_key(|item| item.0);
            for (i, result) in results {
                let tid = chunk[i];
                let (source, rows) = match result {
                    Ok(value) => value,
                    Err(e) => {
                        writeln!(log, "write failed type={tid} error={e:#}")?;
                        return Err(e).with_context(|| format!("exporting type {tid}"));
                    }
                };
                let ty = &model.md.types[tid];
                totals.add_type(ty.field_count, &rows);
                image_counts.add_type(ty.field_count, &rows);
                for row in rows {
                    let m = &model.md.methods[row.id];
                    let address =
                        model.addresses[row.id].map_or(String::new(), |a| format!("0x{a:X}"));
                    methods.write_record([
                        im.name.as_str(),
                        &tid.to_string(),
                        &ty.namespace,
                        &ty.name,
                        &row.id.to_string(),
                        &format!("0x{:08X}", m.token),
                        &m.name,
                        &address,
                        row.status.label(),
                        &row.instructions.to_string(),
                        &row.blocks.to_string(),
                        &row.opaque.to_string(),
                        &row.unresolved_calls.to_string(),
                        &row.gotos.to_string(),
                        &source,
                        &row.diagnostic,
                        &row.elapsed_us.to_string(),
                        &row.edges.to_string(),
                        &row.phis.to_string(),
                        &row.invalid.to_string(),
                        &row.skipped_words.to_string(),
                        &row.native_references.to_string(),
                    ])?;
                    if !row.diagnostic.is_empty() {
                        writeln!(
                            log,
                            "method={} status={} diagnostic={:?}",
                            row.id,
                            row.status.label(),
                            row.diagnostic
                        )?;
                    }
                }
            }
            methods.flush()?;
        }
        image_counts.write(&mut coverage, &im.name)?;
        coverage.flush()?;
        writeln!(
            log,
            "end image={:?} elapsed={:.3}s {image_counts:?}",
            im.name,
            started.elapsed().as_secs_f64()
        )?;
        eprintln!(
            "{}  emitted {}/{}  partial {}  runtime delegates {}  failed {}  over limit {}  {:.3}s",
            im.name,
            image_counts.emitted,
            image_counts.addressed,
            image_counts.partial,
            image_counts.runtime_delegate,
            image_counts.failed,
            image_counts.over_limit,
            started.elapsed().as_secs_f64()
        );
    }
    totals.write(&mut coverage, "TOTAL")?;
    coverage.flush()?;
    let elapsed = started.elapsed().as_secs_f64();
    report(output, &totals, elapsed)?;
    writeln!(log, "total elapsed={elapsed:.3}s {totals:?}")?;
    eprintln!(
        "{} methods, {} addressed, {} emitted ({} partial), {} runtime delegate entries, {} no address, {} over limit, {} failed in {elapsed:.3}s",
        totals.methods,
        totals.addressed,
        totals.emitted,
        totals.partial,
        totals.runtime_delegate,
        totals.no_address,
        totals.over_limit,
        totals.failed
    );
    ensure!(
        !strict || (totals.failed == 0 && totals.over_limit == 0),
        "strict export found {} failures and {} over the instruction limit",
        totals.failed,
        totals.over_limit
    );
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn export_windows_bound_rows_and_always_advance() {
        let types = [0, 1, 2, 3, 4, 5, 6];
        let rows = [1, 1023, 1, 1025, 0, 0, 1024];
        let chunks = windows(&types, 1, |i| rows[i]).collect::<Vec<_>>();
        assert_eq!(
            chunks,
            vec![&types[..2], &types[2..3], &types[3..4], &types[4..]]
        );
        let empty = [0; 1025];
        let sizes = windows(&empty, 2, |_| 0)
            .map(|w| w.len())
            .collect::<Vec<_>>();
        assert_eq!(sizes, [256, 256, 256, 256, 1]);
        assert!(windows(&[], 6, |_| 0).next().is_none());
    }

    #[test]
    fn safe_paths_distinguish_metadata_indices() {
        for text in [
            "../A",
            r"..\B",
            "/etc/passwd",
            "A\0B",
            "CON",
            "..",
            "",
            "🔥/.",
        ] {
            let name = component(5, text);
            assert!(!name.contains(['/', '\\', '.', '\0']));
            assert_eq!(Path::new(&name).components().count(), 1);
        }
        assert_ne!(component(1, "A+B"), component(2, "A_B"));
        assert!(component(42, &"猫".repeat(300)).len() < 255);
    }

    #[test]
    fn existing_output_is_preserved() -> Result<()> {
        let root = std::env::temp_dir().join(format!(
            "khymics-export-test-{}-{}",
            std::process::id(),
            std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)?
                .as_nanos()
        ));
        prepare(&root)?;
        let path = root.join("coverage.csv");
        let mut csv = csv::Writer::from_writer(create(&root, "coverage.csv")?);
        csv.write_record(COVERAGE)?;
        Counts::default().write(&mut csv, "TOTAL")?;
        csv.flush()?;
        drop(csv);
        assert!(create(&root, "coverage.csv").is_err());
        assert!(prepare(&root).is_err());
        let rows = csv::Reader::from_path(&path)?
            .records()
            .collect::<csv::Result<Vec<_>>>()?;
        assert_eq!(rows.len(), 1);
        assert_eq!(rows[0].len(), COVERAGE.len());
        assert_eq!(&rows[0][0], "TOTAL");
        fs::remove_file(path)?;
        fs::remove_dir(root)?;
        Ok(())
    }

    #[test]
    fn selection_respects_explicit_images() {
        assert!(selected("Assembly-CSharp.dll", 3, "all"));
        assert!(selected("Small.dll", 1, "all"));
        assert!(selected("Small.dll", 1, "medium, small"));
        assert!(!selected("unityEngine.dll", 10, "all"));
        assert!(super::matches_type("Thing", "Game", "Game.Thing, Other"));
        assert!(!super::matches_type("Thing", "Game", "skip:Thing"));
        assert!(!selected("Assembly-CSharp.dll", 2, "auto"));
        assert!(!selected("System.dll", 100, "all"));
        assert!(selected("System.dll", 1, "System"));
        assert!(selected("Core.dll", 1, "Core.dll"));
        assert!(!selected("CorePlus.dll", 1, "Core"));
    }

    #[test]
    fn literal_counts_remain_compatible_but_do_not_make_a_method_partial() {
        let clean = "return ObjectNative.Get(\"Native.ldr8\"); // Native.Input";
        assert_eq!(Status::classify(clean, 0, 0, 0), (Status::Emitted, 3));
        for (opaque, unbound, invalid) in [(1, 0, 0), (0, 1, 0), (0, 0, 1)] {
            assert_eq!(
                Status::classify(clean, opaque, unbound, invalid),
                (Status::Partial, 3)
            );
        }
        assert_eq!(
            Status::classify("return ObjectNative.Do(Native.ldr8(x));", 0, 0, 0),
            (Status::Partial, 2)
        );
    }

    #[test]
    fn native_references_alone_mark_partial_output() {
        assert_eq!(
            Status::classify("return Native.Read32(Native.Input());", 0, 0, 0),
            (Status::Partial, 2)
        );
        assert_eq!(Status::classify("return 0;", 0, 0, 0), (Status::Emitted, 0));
        assert_eq!(Status::classify("return 0;", 0, 1, 0), (Status::Partial, 0));
    }

    #[test]
    fn partial_is_a_subset_of_emitted() {
        let rows = [
            Status::Emitted,
            Status::Partial,
            Status::Failed,
            Status::Missing,
            Status::OverLimit,
            Status::RuntimeDelegate,
        ]
        .map(|status| Row {
            id: 0,
            status,
            diagnostic: String::new(),
            instructions: 32,
            blocks: 1,
            gotos: 0,
            edges: 0,
            phis: 0,
            invalid: 0,
            skipped_words: 0,
            native_references: 3 * usize::from(status == Status::Partial),
            opaque: usize::from(status == Status::Partial),
            unresolved_calls: 4 * usize::from(status == Status::RuntimeDelegate),
            elapsed_us: 0,
        });
        let mut counts = Counts::default();
        counts.add_type(2, &rows);
        assert_eq!(
            (
                counts.methods,
                counts.addressed,
                counts.emitted,
                counts.partial
            ),
            (6, 5, 2, 1)
        );
        assert_eq!(rows[5].unresolved_calls, 4);
        assert_eq!((counts.runtime_delegate, counts.unresolved_calls), (1, 0));
        assert_eq!(
            (counts.no_address, counts.failed, counts.over_limit),
            (1, 1, 1)
        );
        assert_eq!(
            (counts.instructions, counts.opaque, counts.native_references),
            (64, 1, 3)
        );
    }
}
