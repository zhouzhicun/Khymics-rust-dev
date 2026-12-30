#!/usr/bin/env python3
"""Compare two Khymics exports or two regression runs, writing JSON to stdout.

    python3 tools/compare-output.py old/002 new/002 --native
    python3 tools/compare-output.py old/top200 new/top200

Exit 1 signals an integrity issue (identity, source counts, malformed data).
Metric and status changes alone do not change the exit code.
"""
import argparse
import csv
import json
import re
from collections import Counter, defaultdict, namedtuple
from pathlib import Path

SHAPE = ("instructions", "blocks", "edges", "skipped_words")
COSTS = ("invalid", "opaque", "unresolved_calls", "gotos", "native_references", "elapsed_us")
METRICS = SHAPE + ("phis",) + COSTS
OUTPUT = {"emitted", "partial"}
STATUSES = OUTPUT | {"failed", "over_limit", "no_address"}
Method = namedtuple("Method", "identity status metrics")
# The generated subset uses single-line, escaped literals and // comments.
NATIVE = re.compile(rb'''"(?:\\.|[^"\\])*"|'(?:\\.|[^'\\])*'|//.*|\bNative\.([A-Za-z_]\w*)''')


class Issues:
    def __init__(self, limit):
        self.limit = limit
        self.counts = Counter()
        self.examples = defaultdict(list)

    def add(self, reason, detail):
        self.counts[reason] += 1
        if len(self.examples[reason]) < self.limit:
            self.examples[reason].append(detail)


def locate(root):
    paths = [root / name for name in ("manifest.csv", "results.csv") if (root / name).is_file()]
    if len(paths) != 1:
        raise ValueError(f"{root} must contain exactly one manifest.csv or results.csv")
    return paths[0]


def read_table(path, side, issues):
    regression = path.name == "results.csv"
    fields = ("image", "token", "address", "method")
    if not regression:
        fields += ("type_index", "namespace", "type_name")
    required = {"method_index", "status", "source", *METRICS, *fields}
    if regression:
        required.add("package")
    rows, duplicates = {}, set()
    statuses, sources = Counter(), Counter()
    with path.open(encoding="utf-8-sig", newline="") as stream:
        reader = csv.DictReader(stream, strict=True)
        header = reader.fieldnames or []
        if required - set(header) or len(set(header)) != len(header):
            raise ValueError(f"{path} has duplicate columns or missing {sorted(required - set(header))}")
        for row in reader:
            where = f"{side}:{reader.line_num}"
            if None in row or None in row.values():
                raise ValueError(f"{where} has a different field count from the header")
            status = row["status"]
            statuses[status] += 1
            if status not in STATUSES:
                issues.add("unknown_status", where)
            if row["source"]:
                sources[row["source"]] += int(row["native_references"] or 0)
            elif status in OUTPUT:
                issues.add("missing_source_path", where)
            if not row["method_index"].isdigit() or (regression and not row["package"]):
                issues.add("missing_identity", where)
                continue
            key = (row.get("package", ""), int(row["method_index"]))
            if key in rows or key in duplicates:
                issues.add("duplicate_method", [side, key])
                duplicates.add(key)
                rows.pop(key, None)
                continue
            # Regress may report a failed target with blank metric fields.
            values = tuple(int(row[k]) for k in METRICS) if status in OUTPUT else ()
            if any(n < 0 for n in values):
                raise ValueError(f"{where} has a negative metric")
            rows[key] = Method(tuple(row[k] for k in fields), status, values)
    if not statuses:
        issues.add("empty_table", side)
    return rows, statuses, sources


def metrics(pairs):
    summary = {}
    for i, name in enumerate(METRICS):
        before = after = increased = decreased = 0
        for old, new in pairs:
            a, b = old[i], new[i]
            before += a
            after += b
            increased += b > a
            decreased += b < a
        entry = dict(before=before, after=after, delta=after - before,
                     increased=increased, decreased=decreased,
                     unchanged=len(pairs) - increased - decreased)
        if name in COSTS or name == "skipped_words":
            entry["regressions"] = increased
        summary[name] = entry
    return {"methods": len(pairs), "metrics": summary}


def scan_sources(tables, issues):
    # A manifest repeats the type's source for every method. Group references
    # before reading, including when both runs refer to the same physical path.
    files = defaultdict(list)
    totals = {side: Counter() for side in tables}
    stats = {side: Counter() for side in tables}
    for side, (root, sources) in tables.items():
        root = root.resolve()
        for relative, expected in sources.items():
            path = (root / relative).resolve()
            if root not in path.parents or path.suffix != ".cs":
                issues.add("invalid_source", [side, relative])
                continue
            files[path].append((side, relative, expected))
    for path, owners in files.items():
        kinds = Counter()
        raw = size = 0
        try:
            with path.open("rb") as stream:
                for line in stream:
                    size += len(line)
                    if b"Native." not in line:
                        continue
                    raw += line.count(b"Native.")
                    for match in NATIVE.finditer(line):
                        if match[1]:
                            kinds[match[1].decode("ascii")] += 1
        except OSError as exc:
            issues.add("unreadable_source", str(exc))
            continue
        for side, relative, expected in owners:
            if not size:
                issues.add("empty_source", [side, relative])
            # CSV counts all literal Native. substrings in emitted bodies.
            if raw != expected:
                issues.add("native_count_mismatch", [side, relative, expected, raw])
            stats[side].update(files=1, bytes=size, raw_references=raw, code_references=sum(kinds.values()))
            totals[side].update(kinds)
    old, new = totals["before"], totals["after"]
    by_kind = {k: dict(before=old[k], after=new[k], delta=new[k] - old[k]) for k in old.keys() | new.keys()}
    return {"sources": stats, "by_kind": by_kind}


def compare(args, issues):
    before, after = map(locate, (args.before, args.after))
    if before.name != after.name:
        raise ValueError("both directories must use the same CSV format")
    old, old_states, old_sources = read_table(before, "before", issues)
    new, new_states, new_sources = read_table(after, "after", issues)
    for key in sorted(old.keys() - new.keys()):
        issues.add("only_before", key)
    for key in sorted(new.keys() - old.keys()):
        issues.add("only_after", key)
    changes = Counter()
    pairs, same = [], []
    for key in sorted(old.keys() & new.keys()):
        a, b = old[key], new[key]
        if a.identity != b.identity:
            issues.add("identity_mismatch", key)
            continue
        changes[f"{a.status} -> {b.status}"] += 1
        if a.status in OUTPUT and b.status in OUTPUT:
            pair = (a.metrics, b.metrics)
            pairs.append(pair)
            if a.metrics[:len(SHAPE)] == b.metrics[:len(SHAPE)]:
                same.append(pair)
    report = {
        "table": before.name,
        "identity_matches": sum(changes.values()),
        "status": {"before": old_states, "after": new_states, "transitions": changes},
        "emitted_both": metrics(pairs),
        "same_counts": {"fields": SHAPE, **metrics(same)},
        "notes": [
            "Metrics compare identity-matched emitted or partial bodies on both sides.",
            "Equal counts do not establish identical control flow or semantic equivalence.",
            "Regressions count per-method increases in lower-is-better metrics.",
            "Summed elapsed_us is worker time and may include timing noise.",
        ],
    }
    if args.native:
        report["native"] = scan_sources({
            "before": (before.parent, old_sources),
            "after": (after.parent, new_sources),
        }, issues)
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("before", type=Path)
    parser.add_argument("after", type=Path)
    parser.add_argument("--native", action="store_true", help="scan referenced C# files once and count Native.* by kind")
    parser.add_argument("--examples", type=int, default=5, help="maximum examples per integrity issue")
    args = parser.parse_args()
    issues = Issues(args.examples)
    try:
        report = compare(args, issues)
    except (OSError, ValueError, csv.Error) as exc:
        report = {"error": str(exc)}
        issues.add("invalid_input", str(exc))
    report["issues"] = {"counts": issues.counts, "examples": issues.examples}
    print(json.dumps(report, indent=2, sort_keys=True, ensure_ascii=False))
    return int(bool(issues.counts))


if __name__ == "__main__":
    raise SystemExit(main())
