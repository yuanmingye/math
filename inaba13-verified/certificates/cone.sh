#!/usr/bin/env bash
# Regenerate the 240 small-radius boxes and compare the Lean data.
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
"${CXX:-g++}" -O3 -std=c++17 -ffp-contract=off boxes.cpp -o "$tmp/boxes"
"$tmp/boxes" >"$tmp/tree"
python3 emit.py <"$tmp/tree" >"$tmp/ConeData.lean"
cmp ../Inaba13/ConeData.lean "$tmp/ConeData.lean"
echo 'All small-radius boxes and panels match ConeData.lean.'
