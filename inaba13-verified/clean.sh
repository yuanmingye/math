#!/usr/bin/env bash
# Rebuild from a source-only copy. Share only third-party dependency caches.
# This is an optional second build after fetch.sh, independent of verify.sh.
set -euo pipefail
cd "$(dirname "$0")"
src=$PWD
test -d "$src/.lake/packages/mathlib" || { echo 'First run bash fetch.sh' >&2; exit 1; }
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
printf 'Start source-only rebuild %s\n' "$(date -u +%FT%TZ)"
lean --version
printf 'LEAN_NUM_THREADS=%s\n' "$LEAN_NUM_THREADS"
mkdir -p "$tmp/.lake" "$tmp/examples" "$tmp/Inaba13/Checks"
cp ./lean-toolchain ./lakefile.toml ./lake-manifest.json ./*.lean "$tmp/"
cp Inaba13/*.lean "$tmp/Inaba13/"
cp Inaba13/Checks/*.lean "$tmp/Inaba13/Checks/"
cp examples/*.lean "$tmp/examples/"
(
  export LC_ALL=C
  sha256sum lean-toolchain lakefile.toml lake-manifest.json ./*.lean \
    Inaba13/*.lean Inaba13/Checks/*.lean examples/*.lean
) > "$tmp/SOURCE_HASHES"
ln -s "$src/.lake/packages" "$tmp/.lake/packages"
cd "$tmp"
sha256sum --check --quiet SOURCE_HASHES
test ! -e .lake/build
printf 'Source hash check OK for %s files. No project build cache present.\n' "$(wc -l < SOURCE_HASHES)"
lake build
printf 'Build OK %s\n' "$(date -u +%FT%TZ)"
lake env lean Audit.lean
lake env lean -s65536 Dependencies.lean
lean Mini.lean
lake env lean QuickCheck.lean
lake env lean examples/Regression.lean
lake env lean examples/Instance.lean
sha256sum --check --quiet SOURCE_HASHES
(cd "$src"; sha256sum --check --quiet "$tmp/SOURCE_HASHES")
printf 'Clean rebuild and checks OK %s\n' "$(date -u +%FT%TZ)"
