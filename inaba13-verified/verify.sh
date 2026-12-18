#!/usr/bin/env bash
# Full check. Limit concurrency on computers with many logical CPUs.
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
printf 'Start %s\n' "$(date -u +%FT%TZ)"
lean --version
printf 'LEAN_NUM_THREADS=%s\n' "$LEAN_NUM_THREADS"
lake build
printf 'Build OK %s\n' "$(date -u +%FT%TZ)"
lake env lean Audit.lean
lake env lean -s65536 Dependencies.lean
lean Mini.lean
lake env lean QuickCheck.lean
lake env lean examples/Regression.lean
lake env lean examples/Instance.lean
printf 'Audits and regression tests OK %s\n' "$(date -u +%FT%TZ)"
printf 'Starting kernel replay %s\n' "$(date -u +%FT%TZ)"
lake env lean -s65536 --run Replay.lean
printf 'Full verification OK %s\n' "$(date -u +%FT%TZ)"
