//! Compare the Rust front end with instruction and interpreter records from
//! tools/xdec-check. Legacy Khymics word sets may also include a Capstone column.
use anyhow::{Context, Result, ensure};
use khymics::arm64::decode;
use serde::Deserialize;
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

const PC: u64 = 0x1000_0000;

#[derive(Deserialize)]
struct Sample {
    word: String,
    rule: String,
    xdec: String,
    #[serde(default, alias = "assembly")]
    xdec_asm: String,
    #[serde(default, alias = "mnemonic")]
    capstone: String,
}

fn words(source: &Path, result: &Path) -> Result<()> {
    let mut input = csv::Reader::from_path(source)?;
    let mut out = csv::Writer::from_path(result)?;
    let mut summary = BTreeMap::new();
    let mut rules = BTreeSet::new();
    let mut count = 0;
    out.write_record([
        "word", "rule", "xdec", "capstone", "rust", "status", "asm", "xdec_asm",
    ])?;
    for row in input.deserialize::<Sample>() {
        let row = row?;
        let code = u32::from_str_radix(&row.word, 16)?;
        let ins = decode(code, PC);
        out.write_record([
            row.word.as_str(),
            &row.rule,
            &row.xdec,
            &row.capstone,
            &ins.mnemonic,
            ins.status(),
            &ins.asm(),
            &row.xdec_asm,
        ])?;
        if row.rule != "-" {
            rules.insert(row.rule);
        }
        *summary.entry((row.xdec, ins.status())).or_insert(0) += 1;
        count += 1;
    }
    out.flush()?;
    ensure!(count > 0, "empty input");
    println!("{count} samples, {} distinct xdec rules", rules.len());
    for ((x, status), n) in summary {
        println!("{x} -> {status}: {n}");
    }
    Ok(())
}

#[derive(Deserialize)]
struct Vector {
    word: String,
    status: String,
    rule: String,
    width: u8,
    lanes: u8,
    seed: String,
    data: String,
    control: String,
    result: String,
}

fn simd(source: &Path, result: &Path) -> Result<()> {
    let mut input = csv::ReaderBuilder::new()
        .delimiter(b'\t')
        .from_path(source)?;
    let mut out = csv::Writer::from_path(result)?;
    out.write_record([
        "word", "rule", "xdec", "width", "lanes", "seed", "data", "control", "expected", "actual",
        "verdict",
    ])?;
    let mut layouts = BTreeMap::new();
    let mut checked = 0;
    let mut lanes = 0;
    let mut mismatches = 0;
    let mut seen = BTreeSet::new();
    for row in input.deserialize::<Vector>() {
        let row = row?;
        let word = u32::from_str_radix(&row.word, 16)?;
        let ins = decode(word, PC);
        let shift = ins
            .simd_shift
            .with_context(|| format!("not a decoded register shift: {}", row.word))?;
        ensure!(
            shift.bits == row.width && shift.lanes == row.lanes,
            "layout mismatch for {}",
            row.word
        );
        let layout = (shift.signed, shift.bits, shift.lanes);
        let state = layouts
            .entry(layout)
            .or_insert((word, row.status.clone(), 0usize));
        ensure!(
            state.0 == word && state.1 == row.status,
            "inconsistent reference for {}",
            row.word
        );
        state.2 += 1;
        let mut actual = String::new();
        let verdict = if row.status == "lifted" {
            let seed = row.seed.parse::<u8>()?;
            let data = u128::from_str_radix(&row.data, 16)?;
            let control = u128::from_str_radix(&row.control, 16)?;
            let expected = u128::from_str_radix(&row.result, 16)?;
            ensure!(
                seen.insert((word, seed, data)),
                "duplicate case for {} at {seed}",
                row.word
            );
            for i in 0..shift.lanes {
                ensure!(
                    (control >> (shift.bits * i)) as u8 == seed.wrapping_add(43u8.wrapping_mul(i)),
                    "unexpected shift byte for {} at {seed}, lane {i}",
                    row.word
                );
            }
            let value = shift.eval(data, control);
            actual = format!("{value:032x}");
            checked += 1;
            lanes += usize::from(shift.lanes);
            if value == expected {
                "pass"
            } else {
                mismatches += 1;
                "mismatch"
            }
        } else {
            ensure!(
                matches!(row.status.as_str(), "intrinsic" | "unmodelled" | "invalid"),
                "reference failure for {}",
                row.word
            );
            "skipped"
        };
        out.write_record([
            row.word.as_str(),
            &row.rule,
            &row.status,
            &row.width.to_string(),
            &row.lanes.to_string(),
            &row.seed,
            &row.data,
            &row.control,
            &row.result,
            &actual,
            verdict,
        ])?;
    }
    out.flush()?;
    ensure!(
        layouts.len() == 16,
        "expected all 16 register-shift layouts"
    );
    let mut executed = 0;
    for ((signed, _, n), (word, status, count)) in layouts {
        if status == "lifted" {
            ensure!(count == 1024, "incomplete vector set for {word:08x}");
            executed += 1;
        } else {
            // Losing any of the existing seven exact rules is a regression.
            ensure!(
                (signed || n == 1) && count == 1,
                "missing exact USHL rule or duplicate skip at {word:08x}"
            );
            println!("Skipped {word:08x} ({status})");
        }
    }
    println!(
        "Executed {executed}/16 layouts, {checked} vectors, {lanes} lanes, {mismatches} mismatches"
    );
    ensure!(mismatches == 0, "SIMD output disagrees with xdec");
    Ok(())
}

fn main() -> Result<()> {
    let mut args = std::env::args_os().skip(1).peekable();
    let vectors = args.next_if(|a| a == "--simd").is_some();
    let source = args
        .next()
        .context("usage: arm64-check [--simd] input result.csv")?;
    let result = args.next().context("missing output")?;
    ensure!(
        args.next().is_none() && source != result,
        "expected distinct input and output paths"
    );
    if vectors {
        simd(source.as_ref(), result.as_ref())
    } else {
        words(source.as_ref(), result.as_ref())
    }
}
