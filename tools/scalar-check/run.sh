#!/usr/bin/env bash
# Emit methods from the synthetic ELF fixture, then compile their unchanged
# bodies in an isolated .NET project. No game files or network required.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd -P)
repo=$(cd "$here/../.." && pwd -P)
dir=$(mktemp -d)
trap 'rm -rf -- "$dir"' EXIT
cd "$dir"
mkdir harness app
cp "$repo"/Cargo.{toml,lock} harness/
cp -R "$repo/src" harness/
cat "$here/emit.rs" >>harness/src/pipeline_tests.rs
export ROUND_OUT="$dir/rounding.cs"
export MINMAX_OUT="$dir/minmax.cs"
export PRED_OUT="$dir/predicates.cs"
export ARITH_OUT="$dir/generated.cs"
(cd harness && cargo test --offline --locked --lib -- --exact pipeline_tests::generate_arithmetic pipeline_tests::generate_predicates pipeline_tests::generate_minmax pipeline_tests::generate_rounding)
echo '<configuration><packageSources><clear /></packageSources></configuration>' >app/NuGet.Config
echo '<Project Sdk="Microsoft.NET.Sdk"><PropertyGroup><TargetFramework>net10.0</TargetFramework><OutputType>Exe</OutputType><NuGetAudit>false</NuGetAudit></PropertyGroup></Project>' >app/ScalarCheck.csproj
{
    echo 'using System; using System.Numerics; class Program {'
    cat generated.cs predicates.cs minmax.cs rounding.cs
    cat "$here/rounding.cs"
    cat "$here/minmax.cs"
    cat "$here/conditions.cs"
    cat "$here/check.cs"
} >app/Program.cs
export DOTNET_CLI_TELEMETRY_OPTOUT=1
(cd app && dotnet run --project ScalarCheck.csproj -c Release)
