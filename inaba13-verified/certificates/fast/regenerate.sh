#!/usr/bin/env bash
# Recreate and compare all generated certificates in a fresh temporary directory.
set -euo pipefail
cd "$(dirname "$0")"
export OMP_NUM_THREADS="${OMP_NUM_THREADS:-2}"
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
"${CXX:-g++}" -O3 -std=c++17 -fopenmp propose.cpp -lgmpxx -lgmp -o "$tmp/propose"
"$tmp/propose" "$tmp/data" < plan.txt
python3 emit.py "$tmp" "$tmp/Checks" >"$tmp/catalog"
awk '/^W/ {cells+=$5} /^M/ {angles+=$4}
     END {print "Representatives",cells,"and angular terms",angles}' "$tmp/catalog"
diff -qr ../../Inaba13/Checks "$tmp/Checks"
echo 'Generated modules match the distributed Lean files.'
