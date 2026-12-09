#!/usr/bin/env bash
# Reproducible verification of the Flowtract formal specification.
# Usage (from repository root or anywhere):  bash formal/scripts/check.sh [tmpdir]
# Requires elan; the toolchain is pinned by formal/lean-toolchain.
#
# F0.1: compatibility entry point of scripts/verify.sh (see there for the modes and their
# coverage). check.sh runs the complete `phase` mode (FLOWTRACT_QUICK=1: the `daily` mode).
# The exit code is the exit code of verify.sh, unchanged: 0 pass (phase: approved gate passed),
# 3 phase only: technical checks pass but owner approvals are pending, 1 technical failure,
# 2 usage or environment error. A pending approval is never reported as exit 0.
set -uo pipefail
cd "$(dirname "$0")/.."
MODE=phase; [ "${FLOWTRACT_QUICK:-0}" = 1 ] && MODE=daily
bash scripts/verify.sh "$MODE" "${1:-${TMPDIR:-/tmp}/flowtract-check}"
rc=$?
if [ "$rc" = 3 ]; then echo "check.sh: technical checks passed; owner approvals pending (exit 3)"; fi
exit "$rc"
