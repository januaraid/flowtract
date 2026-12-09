#!/usr/bin/env bash
# Reproducible verification of the Flowtract formal specification.
# Usage (from repository root or anywhere):  bash formal/scripts/check.sh [tmpdir]
# Requires elan; the toolchain is pinned by formal/lean-toolchain.
#
# F0.1: compatibility entry point of scripts/verify.sh (see there for the modes and their
# coverage). check.sh runs the complete `phase` mode (FLOWTRACT_QUICK=1: the `daily` mode).
# As before F0.1 its exit code is technical: 0 when every technical check passes, even if owner
# approvals are pending (the approval status is printed; phase transitions need
# `verify.sh phase` = 0, i.e. `gate.sh approved` = 0). 1 technical failure.
set -uo pipefail
cd "$(dirname "$0")/.."
MODE=phase; [ "${FLOWTRACT_QUICK:-0}" = 1 ] && MODE=daily
bash scripts/verify.sh "$MODE" "${1:-${TMPDIR:-/tmp}/flowtract-check}"
rc=$?
if [ "$rc" = 3 ]; then echo "check.sh: technical checks passed; owner approvals pending (verify.sh phase exit 3)"; exit 0; fi
exit "$rc"
