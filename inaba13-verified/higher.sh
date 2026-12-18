#!/usr/bin/env bash
# Verify the many-pair improvement. Run after fetch.sh.
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"
printf 'Start strengthened results %s\n' "$(date -u +%FT%TZ)"
lean --version
lake build Inaba13.Many.Main
printf 'Lake build of extension OK %s\n' "$(date -u +%FT%TZ)"

# Elaborate these four modules a second time with only the base oleans.
# Use the rebuilt files in the axiom, dependency and kernel checks.
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
mkdir -p "$tmp/Inaba13/Many"
for f in .lake/build/lib/lean/Inaba13.olean* .lake/build/lib/lean/Inaba13/*.olean* \
         .lake/build/lib/lean/Inaba13/Checks; do
  ln -s "$PWD/$f" "$tmp/${f#.lake/build/lib/lean/}"
done
deps=$(lake env printenv LEAN_PATH | tr : '\n' | \
  grep -Fxv -e "$PWD/.lake/build/lib/lean" -e '.lake/build/lib/lean' | paste -sd :)
export LEAN_PATH="$tmp:$deps"
for name in Angles Counting Groups Main; do
  module=Inaba13/Many/$name
  test ! -e "$tmp/$module.olean"
  lean -s65536 -o "$tmp/$module.olean" "$module.lean"
  printf 'Compiled %s from source.\n' "$module"
done
lean -s65536 audit/Many.lean
lean -s65536 --run audit/ReplayMany.lean
printf 'Strengthened results OK %s\n' "$(date -u +%FT%TZ)"
