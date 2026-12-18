#!/usr/bin/env bash
# After fetch.sh, check the exact statements independently of project notation.
set -euo pipefail
cd "$(dirname "$0")/.."
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"
unset LEAN_PATH
printf 'Start target check %s\n' "$(date -u +%FT%TZ)"
lean --version
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
paths=$(lake env printenv LEAN_PATH)
external=$(printf '%s\n' "$paths" | tr : '\n' | \
  grep -Fxv -e "$PWD/.lake/build/lib/lean" -e '.lake/build/lib/lean' | paste -sd :)
if [[ "$paths" == "$external" ]]; then
  echo "Unable to isolate the project's Lean library directory." >&2
  exit 1
fi
LEAN_PATH="$external" lean --root=audit -o "$tmp/Target.olean" audit/Target.lean
echo 'Three propositions elaborated with Mathlib only, the project library excluded.'
lake build Inaba13.Many.Main
LEAN_PATH="$tmp:$paths" lean --root=audit -s65536 audit/Bind.lean | tee "$tmp/axioms"
for name in CoinTarget.basic CoinTarget.stronger CoinTarget.finiteA CoinTarget.finiteB \
            Inaba13.thirteen_of_table Inaba13.thirteen; do
  grep -Fqx "'$name' depends on axioms: [propext, Classical.choice, Quot.sound]" "$tmp/axioms"
done
echo 'Complex-plane comparison OK: the old conditional theorem did not typecheck at the unconditional type.'
printf 'All four direct proof assignments and axiom lists OK %s\n' "$(date -u +%FT%TZ)"
