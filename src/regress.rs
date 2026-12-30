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
    io::{Read, Write},
    path::{Path, PathBuf},
    sync::Mutex,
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
    gate: &Mutex<()>,
    limit: usize,
) -> Vec<Result<Row>> {
    let batch = Batch::new(model, out, limit, gate);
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
}

// Bound concurrent models independently of the method worker count.
// Never duplicate the large-method permit when processing two inputs.
const MAX_PAIR: u64 = 384 * 1024 * 1024;
fn group_size(workers: usize, first: Option<u64>, second: Option<u64>) -> usize {
    if workers >= 2
        && first
            .zip(second)
            .is_some_and(|(a, b)| a.saturating_add(b) <= MAX_PAIR)
    {
        2
    } else {
        1
    }
}
fn input_size(dir: &Path) -> Option<u64> {
    fs::metadata(dir.join("libil2cpp.so"))
        .ok()?
        .len()
        .checked_add(fs::metadata(dir.join("global-metadata.dat")).ok()?.len())
}

// Keep adjacent packages and the one shared large-method permit. Plan
// exact byte ranges so Rayon can give each model exclusive storage.
#[derive(Debug, PartialEq, Eq)]
struct Plan {
    count: usize,
    first: usize,
    total: usize,
}

fn batches(workers: usize, mut sizes: &[Option<u64>]) -> impl Iterator<Item = Plan> + '_ {
    std::iter::from_fn(move || {
        let first = *sizes.first()?;
        let second = sizes.get(1).copied().flatten();
        let count = group_size(workers, first, second);
        sizes = &sizes[count..];
        // Oversized or unknown inputs always run alone with Inputs::open.
        let first = first.filter(|&n| n <= MAX_PAIR).unwrap_or(0) as usize;
        let total = if count == 2 {
            first + second.unwrap_or(0) as usize
        } else {
            first
        };
        Some(Plan {
            count,
            first,
            total,
        })
    })
}

fn read_pair<'a>(dir: &Path, buf: &'a mut [u8]) -> Result<Model<'a>> {
    // The corpus may contain symlinks. Check the opened files, and only
    // parse after both exact reads, so a short input never sees old bytes.
    let path = dir.join("libil2cpp.so");
    let mut elf = File::open(&path).with_context(|| path.display().to_string())?;
    let offset = usize::try_from(elf.metadata()?.len())?;
    let (left, right) = buf
        .split_at_mut_checked(offset)
        .context("input size changed")?;
    elf.read_exact(left)
        .with_context(|| path.display().to_string())?;
    let path = dir.join("global-metadata.dat");
    let mut md = File::open(&path).with_context(|| path.display().to_string())?;
    ensure!(
        usize::try_from(md.metadata()?.len())? == right.len(),
        "input size changed"
    );
    md.read_exact(right)
        .with_context(|| path.display().to_string())?;
    ensure!(!left.is_empty(), "no arm64-v8a/libil2cpp.so found");
    ensure!(!right.is_empty(), "no global-metadata.dat found");
    Model::from_slices(left, right)
}

struct Report<'a> {
    targets: Vec<Result<Target<'a>>>,
    results: Vec<Result<Row>>,
    seconds: f64,
}
fn evaluate<'a>(
    scratch: &mut [u8],
    dir: &Path,
    raw: &'a str,
    folder: &Path,
    gate: &Mutex<()>,
    limit: usize,
    flags: (bool, bool),
) -> Report<'a> {
    let start = Instant::now();
    let mut seen = HashSet::new();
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

    // Open a pair of paths explicitly. A package may use symlinks into
    // an external corpus, and unrelated files must not affect this run.
    let results = (|| -> Result<_> {
        fs::create_dir(folder)?;
        let pair;
        let mut model = if scratch.is_empty() {
            pair = Inputs::open(
                &dir.join("libil2cpp.so"),
                Some(&dir.join("global-metadata.dat")),
            )?;
            Model::load(&pair)?
        } else {
            read_pair(dir, scratch)?
        };
        (model.keep_fallthrough, model.disable_jump_tables) = flags;
        Ok(replay(&model, &targets, folder, gate, limit))
    })()
    .unwrap_or_else(|err| {
        targets
            .iter()
            .map(|_| Err(anyhow::anyhow!("{err:#}")))
            .collect()
    });

    Report {
        targets,
        results,
        seconds: start.elapsed().as_secs_f64(),
    }
}
pub fn regress(input: &Path, out: &Path, jobs: usize, limit: usize) -> Result<()> {
    regress_with_fallthrough(input, out, jobs, limit, false)
}
pub fn regress_with_fallthrough(
    input: &Path,
    out: &Path,
    jobs: usize,
    limit: usize,
    keep_fallthrough: bool,
) -> Result<()> {
    regress_with_options(input, out, jobs, limit, keep_fallthrough, false)
}
pub fn regress_with_options(
    input: &Path,
    out: &Path,
    jobs: usize,
    limit: usize,
    keep_fallthrough: bool,
    disable_jump_tables: bool,
) -> Result<()> {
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
    let gate = Mutex::new(());
    let sizes: Vec<_> = dirs.iter().map(|p| input_size(p)).collect();
    let workers = pool.current_num_threads();
    // Reserve once for the largest planned batch, not the sum of per-lane
    // maxima. Reports never borrow these bytes after the pool joins.
    let capacity = batches(workers, &sizes)
        .map(|b| b.total)
        .max()
        .unwrap_or_default();
    let mut buf = Vec::new();
    let mut rest = dirs.as_slice();
    for Plan {
        count: n,
        first,
        total,
    } in batches(workers, &sizes)
    {
        if total == 0 {
            // Do not pin a full reusable buffer beside an oversized input.
            buf = Vec::new();
        } else if buf.is_empty() && buf.try_reserve_exact(capacity).is_ok() {
            buf.resize(capacity, 0);
        }
        let (left, right) = if buf.is_empty() {
            (&mut [][..], &mut [][..])
        } else {
            buf[..total].split_at_mut(first)
        };
        let slots = [left, right];
        let (chunk, tail) = rest.split_at(n);
        rest = tail;
        let mut jobs = Vec::with_capacity(n);
        for dir in chunk {
            let name = dir
                .file_name()
                .and_then(|s| s.to_str())
                .context("invalid package name")?;
            let raw = fs::read_to_string(dir.join("targets.tsv"));
            jobs.push((dir, name, raw));
        }
        let reports: Vec<_> = pool.install(|| {
            jobs.par_iter()
                .zip(slots.into_par_iter())
                .map(|((dir, name, raw), scratch)| match raw {
                    Ok(src) if !src.trim().trim_start_matches('\u{feff}').trim().is_empty() => {
                        Ok(evaluate(
                            scratch,
                            dir,
                            src,
                            &out.join(name),
                            &gate,
                            limit,
                            (keep_fallthrough, disable_jump_tables),
                        ))
                    }
                    Ok(_) => Err("empty targets.tsv".to_owned()),
                    Err(e) => Err(e.to_string()),
                })
                .collect()
        });
        for ((_, package, _), report) in jobs.iter().zip(reports) {
            let Report {
                targets,
                results,
                seconds,
            } = match report {
                Ok(report) => report,
                Err(message) => {
                    writeln!(log, "{package} {message}")?;
                    write_row(&mut csv, package, None, None, &message)?;
                    failures += 1;
                    continue;
                }
            };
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
                seconds
            );
            writeln!(log, "{summary}")?;
            eprintln!("{summary}");
        }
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
    fn concurrent_model_budget() {
        assert_eq!(group_size(6, Some(1), Some(1)), 2);
        assert_eq!(group_size(1, Some(1), Some(1)), 1);
        assert_eq!(group_size(6, None, Some(1)), 1);
        assert_eq!(group_size(6, Some(1), None), 1);
        assert_eq!(group_size(6, Some(u64::MAX), Some(1)), 1);
        assert_eq!(group_size(6, Some(200 << 20), Some(200 << 20)), 1);
    }

    #[test]
    fn buffer_ranges_follow_the_original_worker_and_input_limits() {
        let sizes = [
            Some(9),
            Some(5),
            None,
            Some(u64::MAX),
            Some(MAX_PAIR - 1),
            Some(1),
            Some(2),
        ];
        let plan = |workers| {
            batches(workers, &sizes)
                .map(|p| (p.count, p.first, p.total))
                .collect::<Vec<_>>()
        };
        let max = MAX_PAIR as usize;
        assert_eq!(
            plan(6),
            [
                (2, 9, 14),
                (1, 0, 0),
                (1, 0, 0),
                (2, max - 1, max),
                (1, 2, 2)
            ]
        );
        assert!(plan(1).iter().all(|&(n, a, b)| n == 1 && a == b));
        assert!(batches(6, &[]).next().is_none());
    }

    #[test]
    fn reusing_input_bytes_rejects_changed_sizes_and_never_reads_a_stale_tail() -> Result<()> {
        let root = std::env::temp_dir().join(format!(
            "khymics-replay-test-{}-{}",
            std::process::id(),
            std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)?
                .as_nanos()
        ));
        fs::create_dir(&root)?;
        let mut elf = crate::native::tests::example();
        elf[0x480..0x48b].copy_from_slice(b"Example.dll");
        let md = crate::metadata::tests::fixture(31, 4);
        fs::write(root.join("libil2cpp.so"), &elf)?;
        let path = root.join("global-metadata.dat");
        fs::write(&path, &md)?;
        let mut buf = vec![0xaa; elf.len() + md.len() + 1];
        // The second package can begin at an unaligned byte offset.
        let model = read_pair(&root, &mut buf[1..])?;
        assert_eq!(model.addresses[0], Some(0x4100));
        drop(model);
        assert_eq!(buf[0], 0xaa);
        let slot = &mut buf[1..];
        fs::write(&path, &md[..md.len() - 1])?;
        assert!(read_pair(&root, slot).is_err());
        fs::write(&path, vec![0; md.len()])?;
        assert!(read_pair(&root, slot).is_err());
        fs::write(&path, &md)?;
        assert!(read_pair(&root, &mut slot[..elf.len() - 1]).is_err());
        assert_eq!(read_pair(&root, slot)?.addresses[0], Some(0x4100));
        fs::remove_dir_all(&root)?;
        Ok(())
    }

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
