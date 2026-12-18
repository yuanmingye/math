#!/usr/bin/env bash
# Use the project manifest. Only mathlib modules needed by this project are fetched.
set -euo pipefail
cd "$(dirname "$0")"
export USE_FRO_CACHE="${USE_FRO_CACHE:-1}"
mapfile -t modules < <(sed -n 's/^import \(Mathlib\..*\)$/\1/p' Inaba13/*.lean | sort -u)
lake exe cache get "${modules[@]}"
