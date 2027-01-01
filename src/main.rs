#![forbid(unsafe_code)]
use anyhow::{Context, Result, ensure};
use clap::{Parser, Subcommand};
use khymics::{emit::recover, export::export, input::Inputs, model::Model};
use serde_json::json;
use std::{
    fs,
    io::Write,
    path::{Path, PathBuf},
    time::Instant,
};

#[derive(Parser)]
#[command(version, about = "Headless IL2CPP recovery for Android ARM64")]
struct Cli {
    /// Bound the size of each method, including unreachable bytes.
    #[arg(long, global = true, default_value_t = 262144)]
    max_instructions: usize,
    /// Parallel methods per package. Zero uses the available CPU count.
    #[arg(long, short = 'j', global = true, default_value_t = 0)]
    jobs: usize,
    /// Diagnostic only. Also decode the fallthrough after non-returning calls.
    #[arg(long, global = true)]
    keep_fallthrough: bool,
    /// Compare against the graph before resolving jump tables.
    #[arg(long, global = true)]
    no_jump_tables: bool,
    #[command(subcommand)]
    action: Command,
}
#[derive(Subcommand)]
enum Command {
    /// Show metadata, native registration and method counts as JSON.
    Inspect {
        input: PathBuf,
        metadata: Option<PathBuf>,
        #[arg(long)]
        images: bool,
    },
    /// Recover one method by index:N, token:0x06... or ELF virtual address.
    #[command(visible_alias = "decompile")]
    NativeDecompile {
        input: PathBuf,
        /// Name SSA locals from verified field and call origins in C# output.
        #[arg(long)]
        readable_names: bool,
        #[arg(required=true,num_args=2..=5,value_name="[metadata] [none] selector output.cs [assembly]")]
        args: Vec<String>,
        /// Write the machine instructions with SSA inputs and outputs here.
        #[arg(long)]
        ssa: Option<PathBuf>,
    },
    /// Write C#-style sources, a per-method manifest and per-assembly metrics.
    Export {
        input: PathBuf,
        /// Name SSA locals from verified field and call origins in C# output.
        #[arg(long)]
        readable_names: bool,
        #[arg(required=true,num_args=1..=5,value_name="[metadata] output [assembly|all] [auto|none] [type-filter]")]
        args: Vec<String>,
        /// Fail after writing the report if a method failed or exceeded the limit.
        #[arg(long)]
        strict: bool,
        /// Accepted for compatibility. Only source and diagnostics are emitted.
        #[arg(long)]
        no_project_files: bool,
    },
    /// Check package subdirectories containing a pair and a targets.tsv file.
    Regress { input: PathBuf, output: PathBuf },
}
fn write_new(path: &Path, data: &str) -> Result<()> {
    if let Some(p) = path.parent() {
        fs::create_dir_all(p)?;
    }
    let mut f =
        fs::File::create_new(path).with_context(|| format!("creating {}", path.display()))?;
    f.write_all(data.as_bytes())?;
    Ok(())
}
fn resolve_input<'a>(path: &Path, args: &'a [String]) -> Result<(Inputs, &'a [String])> {
    let (meta, rest) = if path.is_dir() || khymics::input::is_archive(path) {
        (None, args)
    } else {
        let (meta, rest) = args.split_first().context("missing metadata path")?;
        (Some(Path::new(meta)), rest)
    };
    Ok((Inputs::open(path, meta)?, rest))
}
fn main() -> Result<()> {
    let started = Instant::now();
    let Cli {
        max_instructions: limit,
        jobs,
        keep_fallthrough,
        no_jump_tables,
        action,
    } = Cli::parse();
    ensure!(
        (1..=1_048_576).contains(&limit),
        "max-instructions must be in 1..=1048576"
    );
    ensure!(jobs <= 256, "too many workers");
    match action {
        Command::Inspect {
            input,
            metadata,
            images,
        } => {
            let pair = Inputs::open(&input, metadata.as_deref())?;
            let m = Model::load(&pair)?;
            let (code, meta) = m.native.registration();
            let mut result = json!({"metadata_version":m.md.version, "images":m.md.images.len(), "types":m.md.types.len(),
                "methods":m.md.methods.len(), "modules":m.native.module_count(),"runtime_types":m.native.type_count(),
                "registered_methods":m.addresses.iter().flatten().count(),"distinct_addresses":m.address_map.len(),
                "code_registration":code.map(|a|format!("{a:#x}")), "metadata_registration":meta.map(|a|format!("{a:#x}"))});
            if images {
                result["assemblies"] =
                    json!(m.md.images.iter().map(|im| &im.name).collect::<Vec<_>>())
            }
            println!("{}", serde_json::to_string_pretty(&result)?);
        }
        Command::NativeDecompile {
            input,
            args,
            ssa,
            readable_names,
        } => {
            let (pair, mut args) = resolve_input(&input, &args)?;
            if args.first().is_some_and(|a| a == "none" || a == "auto") {
                args = &args[1..];
            }
            ensure!(
                (2..=3).contains(&args.len()),
                "expected selector, output.cs and optional assembly"
            );
            let mut model = Model::load(&pair)?;
            model.keep_fallthrough = keep_fallthrough;
            model.disable_jump_tables = no_jump_tables;
            model.readable_names = readable_names;
            let id = model.resolve(&args[0], args.get(2).map(String::as_str))?;
            let method = &model.md.methods[id];
            let address = model.addresses[id].context("no registered implementation")?;
            let init = started.elapsed();
            let b = recover(&model, id, limit, ssa.is_some())?;
            let body_us = started.elapsed().saturating_sub(init).as_micros();
            let out = Path::new(&args[1]);
            if let Some(p) = ssa {
                ensure!(
                    p != out && !p.exists(),
                    "SSA dump path must be new and distinct"
                );
                write_new(&p, &b.ssa)?
            }
            write_new(out, &b.source)?;
            println!(
                "{}",
                json!({"index":id,"address":format!("{address:#x}"),"token":format!("0x{:08x}",method.token),
                "name":model.label(id),"instructions":b.instructions,"blocks":b.blocks,"edges":b.edges,"phis":b.phis,
                "invalid":b.invalid,"skipped_words":b.skipped_words,"unresolved_calls":b.unresolved_calls,
                "opaque":b.opaque,"gotos":b.gotos,"native_references":b.source.matches("Native.").count(),
                "exception_dispatches":b.exceptions.dispatches().len(),
                "exception_handler":b.exceptions.handler().map(|h|h.name()),
                "exception_requires_replay":b.exceptions.dispatches().iter().filter(|d|d.requires_replay).count(),"exception_recovered":b.exceptions.recovered(),
                "exception_edges":b.exceptions.edges().len(),"exception_diagnostic":b.exceptions.diagnostic(),
                "load_ms":init.as_millis(),"method_us":body_us})
            );
        }
        Command::Export {
            readable_names,
            input,
            args,
            strict,
            ..
        } => {
            let (pair, args) = resolve_input(&input, &args)?;
            ensure!(
                (1..=4).contains(&args.len()),
                "expected output, optional assembly, profile and type filter"
            );
            let image = args.get(1).map_or("auto", String::as_str);
            if let Some(profile) = args.get(2) {
                ensure!(
                    matches!(profile.as_str(), "auto" | "none"),
                    "custom profiles are not supported"
                )
            }
            let mut model = Model::load(&pair)?;
            model.keep_fallthrough = keep_fallthrough;
            model.disable_jump_tables = no_jump_tables;
            model.readable_names = readable_names;
            export(
                &model,
                Path::new(&args[0]),
                image,
                args.get(3).map(String::as_str),
                jobs,
                limit,
                strict,
            )?;
        }
        Command::Regress { input, output } => khymics::regress::regress_with_options(
            &input,
            &output,
            jobs,
            limit,
            keep_fallthrough,
            no_jump_tables,
        )?,
    }
    eprintln!("wall_ms={}", started.elapsed().as_millis());
    Ok(())
}
