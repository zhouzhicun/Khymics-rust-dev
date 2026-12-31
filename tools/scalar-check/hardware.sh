#!/usr/bin/env bash
# ARM64 hardware oracle for the synthetic ELF fixtures. No game input.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd -P)
root=$(cd "$here/../.." && pwd -P)
case "$(uname -m)" in
  arm64|aarch64) ;;
  *) echo 'This test requires an ARM64 host.' >&2; exit 1 ;;
esac
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
cd "$tmp"
mkdir harness app
cp "$root"/Cargo.{toml,lock} harness/
cp -R "$root/src" harness/
cat "$here/hardware.rs" >>harness/src/pipeline_tests.rs
(cd harness && cargo test --locked --offline --lib -- --exact pipeline_tests::emit_hardware_arithmetic)
cd app
case "$(uname -s)" in
  Darwin) clang -dynamiclib ../harness/oracle.s -o liboracle.dylib ;;
  Linux) clang -shared -fPIC ../harness/oracle.s -o liboracle.so ;;
  *) echo 'Unsupported host OS.' >&2; exit 1 ;;
esac
echo '<configuration><packageSources><clear /></packageSources></configuration>' > NuGet.Config
cat > Test.csproj <<'XML'
<Project Sdk="Microsoft.NET.Sdk">
  <PropertyGroup>
    <TargetFramework>net10.0</TargetFramework>
    <OutputType>Exe</OutputType>
    <NuGetAudit>false</NuGetAudit>
  </PropertyGroup>
  <ItemGroup>
    <None Update="liboracle.*" CopyToOutputDirectory="PreserveNewest" />
  </ItemGroup>
</Project>
XML
sed -e '/^ *\/\/ METHODS$/r ../harness/Arithmetic.cs' -e '/^ *\/\/ CALLS$/r ../harness/calls.cs' "$here/hardware.cs" > Program.cs
dotnet run -c Release
