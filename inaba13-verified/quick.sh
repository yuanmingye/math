#!/usr/bin/env bash
# Regression test for one cell, one radial interval and three negative controls.
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
lean --version
lake build Inaba13.MassSound Inaba13.Checks.R54
lake env lean QuickCheck.lean
echo 'Regression tests passed. Use bash verify.sh for the full theorem.'
