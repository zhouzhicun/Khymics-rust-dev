#!/usr/bin/env bash
set -euo pipefail
if [[ $# -lt 2 || ! -f "$1/specs/arm64.xspec" ]]; then
    echo "Usage: tools/xdec-check/run.sh <xdec-source> <output-directory> [--samples N] [--words file]" >&2
    exit 2
fi
here=$(cd "$(dirname "$0")" && pwd -P)
xdec=$(cd "$1" && pwd -P)
mkdir -p "$2"
out=$(cd "$2" && pwd -P)
shift 2
bash "$here/build-reference.sh" "$xdec" "$out/build" >"$out/build.log" 2>&1 || {
    tail -30 "$out/build.log" >&2; exit 1
}
python3 "$here/sample.py" "$xdec" "$out" "$@" | tee "$out/sample.log"
"$out/build/reference" "$xdec/specs/arm64.xspec" --simd >"$out/simd.tsv"
cd "$here/../.."
cargo run --locked --quiet --release --bin arm64-check -- "$out/words.csv" "$out/result.csv" | tee "$out/words.log"
cargo run --locked --quiet --release --bin arm64-check -- --simd "$out/simd.tsv" "$out/simd.csv" | tee "$out/simd.log"
