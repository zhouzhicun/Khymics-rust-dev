//! Replay exact method selections. Each target must agree with both the
//! metadata identity and the registered address before its code is emitted.
use crate::{
    export::{Batch, Row, Status, prepare},
    input::Inputs,
    model::Model,
};
use anyhow::{Context, Result, ensure};
use rayon::prelude::*;
use std::{
    collections::HashSet,
    fs::{self, File},
    io::Write,
    path::{Path, PathBuf},
    time::Instant,
};

const HEADER: [&str; 20] = [
    "package",
    "method_index",
    "address",
    "token",
    "image",
    "method",
    "status",
    "instructions",
    "blocks",
    "edges",
    "phis",
    "invalid",
    "skipped_words",
    "opaque",
    "unresolved_calls",
    "gotos",
    "source",
    "elapsed_us",
    "diagnostic",
    "native_references",
];

#[derive(Debug)]
struct Target<'a> {
    id: usize,
    address: u64,
    token: u32,
    image: &'a str,
    method: &'a str,
}

fn number(s: &str) -> Result<u64> {
    if let Some(raw) = s.strip_prefix("0x").or_else(|| s.strip_prefix("0X")) {
        Ok(u64::from_str_radix(raw, 16)?)
    } else {
        Ok(s.parse()?)
    }
}

impl<'a> Target<'a> {
    fn parse(line: &'a str) -> Result<Self> {
        let mut parts = line.splitn(5, '\t');
        let id = parts.next().context("missing method index")?.parse()?;
        let address = number(parts.next().context("missing address")?)?;
        let token = u32::try_from(number(parts.next().context("missing token")?)?)?;
        let image = parts.next().context("missing image")?;
        let method = parts.next().context("missing method name")?;
        ensure!(
            !image.is_empty() && !method.is_empty(),
            "empty image or method"
        );
        Ok(Self {
            id,
            address,
            token,
            image,
            method,
        })
    }

    fn verify(&self, model: &Model<'_>) -> Result<()> {
        let method = model
            .md
            .methods
            .get(self.id)
            .context("method index out of bounds")?;
        let image = model.image(self.id);
        let address = model.addresses[self.id].context("no registered address")?;
        ensure!(
            method.token == self.token
                && method.name == self.method
                && image == self.image
                && address == self.address,
            "target mismatch, actual {image} 0x{:08X} {:?} at 0x{address:X}",
            method.token,
            method.name
        );
        Ok(())
    }
}

fn packages(input: &Path) -> Result<Vec<PathBuf>> {
    if input.join("targets.tsv").is_file() {
        return Ok(vec![input.to_owned()]);
    }
    let mut paths = Vec::new();
    for entry in fs::read_dir(input)? {
        let dir = entry?.path();
        if dir.is_dir() && dir.join("targets.tsv").try_exists()? {
            paths.push(dir);
        }
    }
    paths.sort();
    ensure!(
        !paths.is_empty(),
        "no targets.tsv manifests under {}",
        input.display()
    );
    Ok(paths)
}

fn write_row(
    out: &mut csv::Writer<File>,
    package: &str,
    target: Option<&Target<'_>>,
    row: Option<&Row>,
    error: &str,
) -> Result<()> {
    let status = row.map_or("failed", |r| r.status.label());
    let source = match (target, row) {
        (Some(t), Some(row)) if matches!(row.status, Status::Emitted | Status::Partial) => {
            format!("{package}/{}.cs", t.id)
        }
        _ => String::new(),
    };
    let metric = |f: fn(&Row) -> usize| row.map_or_else(String::new, |r| f(r).to_string());
    out.write_record([
        package,
        &target.map_or_else(String::new, |t| t.id.to_string()),
        &target.map_or_else(String::new, |t| format!("0x{:X}", t.address)),
        &target.map_or_else(String::new, |t| format!("0x{:08X}", t.token)),
        target.map_or("", |t| t.image),
        target.map_or("", |t| t.method),
        status,
        &metric(|r| r.instructions),
        &metric(|r| r.blocks),
        &metric(|r| r.edges),
        &metric(|r| r.phis),
        &metric(|r| r.invalid),
        &metric(|r| r.skipped_words),
        &metric(|r| r.opaque),
        &metric(|r| r.unresolved_calls),
        &metric(|r| r.gotos),
        &source,
        &row.map_or_else(String::new, |r| r.elapsed_us.to_string()),
        row.map_or(error, |r| &r.diagnostic),
        &metric(|r| r.native_references),
    ])?;
    Ok(())
}

fn replay(
    model: &Model<'_>,
    targets: &[Result<Target<'_>>],
    out: &Path,
    pool: &rayon::ThreadPool,
    limit: usize,
) -> Vec<Result<Row>> {
    let batch = Batch::new(model, out, limit);
    pool.install(|| {
        targets
            .par_iter()
            .map(|item| {
                let target = item.as_ref().map_err(|e| anyhow::anyhow!("{e:#}"))?;
                target.verify(model)?;
                batch.recover(target.id, |source| {
                    let path = out.join(format!("{}.cs", target.id));
                    File::create_new(&path)
                        .with_context(|| format!("creating {}", path.display()))?
                        .write_all(source.as_bytes())?;
                    Ok(())
                })
            })
            .collect()
    })
}

pub fn regress(input: &Path, out: &Path, jobs: usize, limit: usize) -> Result<()> {
    let start = Instant::now();
    let dirs = packages(input)?;
    prepare(out)?;
    let mut csv = csv::Writer::from_writer(File::create_new(out.join("results.csv"))?);
    csv.write_record(HEADER)?;
    let mut log = File::create_new(out.join("regress.log"))?;
    let pool = rayon::ThreadPoolBuilder::new()
        .num_threads(jobs)
        .stack_size(8 * 1024 * 1024)
        .build()?;
    writeln!(
        log,
        "packages={} workers={} limit={limit}",
        dirs.len(),
        pool.current_num_threads()
    )?;
    let mut emitted = 0;
    let mut partial = 0;
    let mut native_references = 0;
    let mut failures = 0;
    for dir in dirs {
        let package = dir
            .file_name()
            .and_then(|s| s.to_str())
            .context("invalid package name")?;
        let package_start = Instant::now();
        let mut seen = HashSet::new();
        let raw = match fs::read_to_string(dir.join("targets.tsv")) {
            Ok(raw) if !raw.trim().is_empty() => raw,
            other => {
                let message =
                    other.map_or_else(|e| e.to_string(), |_| "empty targets.tsv".to_owned());
                writeln!(log, "{package} {message}")?;
                write_row(&mut csv, package, None, None, &message)?;
                failures += 1;
                continue;
            }
        };
        let targets: Vec<_> = raw
            .trim_start_matches('\u{feff}')
            .lines()
            .enumerate()
            .filter(|(_, s)| !s.is_empty())
            .map(|(i, line)| {
                Target::parse(line)
                    .and_then(|t| {
                        ensure!(seen.insert(t.id), "duplicate target index {}", t.id);
                        Ok(t)
                    })
                    .with_context(|| format!("targets.tsv line {}", i + 1))
            })
            .collect();
        let folder = out.join(package);
        // Open a pair of paths explicitly. A package may use symlinks into
        // an external corpus, and unrelated files must not affect this run.
        let results = (|| -> Result<_> {
            fs::create_dir(&folder)?;
            let pair = Inputs::open(
                &dir.join("libil2cpp.so"),
                Some(&dir.join("global-metadata.dat")),
            )?;
            let model = Model::load(&pair)?;
            Ok(replay(&model, &targets, &folder, &pool, limit))
        })()
        .unwrap_or_else(|err| {
            targets
                .iter()
                .map(|_| Err(anyhow::anyhow!("{err:#}")))
                .collect()
        });
        let before = emitted;
        for (target, result) in targets.iter().zip(results.iter()) {
            let t = target.as_ref().ok();
            let err = result
                .as_ref()
                .err()
                .map(|err| format!("{err:#}"))
                .unwrap_or_default();
            let row = result.as_ref().ok();
            write_row(&mut csv, package, t, row, &err)?;
            if let Some(row) = row
                && matches!(row.status, Status::Emitted | Status::Partial)
            {
                emitted += 1;
                partial += usize::from(row.status == Status::Partial);
                native_references += row.native_references;
            } else {
                failures += 1;
                writeln!(
                    log,
                    "{package} target={t:?} error={}",
                    row.map_or(err.as_str(), |r| &r.diagnostic)
                )?;
            }
        }
        csv.flush()?;
        let summary = format!(
            "{package} emitted {}/{} in {:.3}s",
            emitted - before,
            targets.len(),
            package_start.elapsed().as_secs_f64()
        );
        writeln!(log, "{summary}")?;
        eprintln!("{summary}");
    }
    csv.flush()?;
    let totals = format!(
        "{} targets, {emitted} emitted ({partial} partial), {native_references} Native. references, {failures} failed in {:.3}s",
        emitted + failures,
        start.elapsed().as_secs_f64()
    );
    writeln!(log, "{totals}")?;
    eprintln!("{totals}");
    ensure!(
        failures == 0 && emitted > 0,
        "regression did not emit all requested methods, see results.csv"
    );
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parse_target_identity() {
        let target = Target::parse("12\t0x4000\t0X06000017\tCore.dll\tMoveNext").unwrap();
        assert_eq!(
            (target.id, target.address, target.token),
            (12, 0x4000, 0x06000017)
        );
        assert_eq!((target.image, target.method), ("Core.dll", "MoveNext"));
        for line in [
            "12\t0x4000",
            "1\t5\t0x100000000\tCore.dll\tA",
            "../x\t1\t2\tx\tY",
        ] {
            assert!(Target::parse(line).is_err());
        }
    }
}
