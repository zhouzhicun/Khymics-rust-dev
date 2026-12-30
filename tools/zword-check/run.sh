#!/usr/bin/env bash
# Usage: tools/zword-check/run.sh /path/to/zword
set -euo pipefail
if [[ $# != 1 || ! -f "$1/src/aarch64_intrinsic.rs" ]]; then
    echo 'Usage: tools/zword-check/run.sh <local zword source directory>' >&2
    exit 2
fi
here=$(cd "$(dirname "$0")" && pwd -P)
source_dir=$(cd "$1" && pwd -P)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
mkdir -p "$work/src"
ln -s "$source_dir/src/aarch64_intrinsic.rs" "$work/src/reference.rs"
ln -s "$here/../../src/arm64/semantics.rs" "$work/src/semantics.rs"
cp "$here/check.rs" "$work/src/main.rs"
cat > "$work/Cargo.toml" <<'TOML'
[package]
name = "zword-check"
version = "0.0.0"
edition = "2024"
publish = false

[dependencies]
serde = { version = "1", features = ["derive"] }
TOML
cd "$work"
cargo run --quiet
