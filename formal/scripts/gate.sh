#!/usr/bin/env bash
# F0-RV-12: technical result and approval gate, as exit codes for CI and phase transitions.
#
#   bash formal/scripts/gate.sh technical   -> 0 technical checks pass, 1 technical failure
#   bash formal/scripts/gate.sh approved    -> 0 technical checks pass AND every required owner
#                                              approval is recorded (baselines, change records,
#                                              exemptions); 3 technical pass but approvals
#                                              pending; 1 technical failure
#   exit 2: usage or environment error
#
# A PENDING baseline (e.g. the genesis v0.6 before the owner approves it) therefore passes
# `technical` but never `approved`. Phase transitions (e.g. F0 -> F1) require `approved` = 0,
# obtained from a complete run: `scripts/verify.sh phase` (which evaluates the same results
# without running the checks twice) or this script.
# Checks: ledger history (append-only), property preservation, reproduction of every
# registered baseline from its source commit, obligation check. The results are evaluated
# strictly by scripts/lib/gate_eval.sh (F0.1): missing results, abnormal exits and missing or
# malformed result lines are technical failures, never approval.
# `--ledgers-only` runs just the property and obligation checks and prints PARTIAL on every
# result line. It exists for the controls in scratch copies only: it requires
# FLOWTRACT_SCRATCH=1 and a FLOWTRACT_BASELINES directory other than the repository's
# baselines/ (exit 2 otherwise).
set -uo pipefail
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
source scripts/lib/ftool.sh
source scripts/lib/gate_eval.sh
source scripts/lib/scratch.sh
MODE="${1:-}"; PARTIAL=""; [ "${2:-}" = "--ledgers-only" ] && PARTIAL=partial
case "$MODE" in technical|approved) ;; *) echo "usage: gate.sh technical|approved [--ledgers-only]"; exit 2;; esac
[ $# -le 2 ] || { echo "usage: gate.sh technical|approved [--ledgers-only]"; exit 2; }
[ -z "${2:-}" ] || [ "$PARTIAL" = partial ] || { echo "usage: gate.sh technical|approved [--ledgers-only]"; exit 2; }
BL="${FLOWTRACT_BASELINES:-baselines}"
if [ "$PARTIAL" = partial ]; then
  [ "${FLOWTRACT_SCRATCH:-0}" = 1 ] || { echo "gate.sh --ledgers-only is for scratch controls only (FLOWTRACT_SCRATCH=1)"; exit 2; }
  [ -n "${FLOWTRACT_BASELINES:-}" ] && [ "$(cd "$BL" 2>/dev/null && pwd -P)" != "$(cd baselines && pwd -P)" ] \
    || { echo "gate.sh --ledgers-only refuses the repository baselines"; exit 2; }
fi
scratch_tmp "${FLOWTRACT_GATE_TMP:-}" "${TMPDIR:-/tmp}/flowtract-gate"
scratch_claim "$SCRATCH_DIR" "$SCRATCH_HOW" || exit 2; TMP="$SCRATCH_DIR"
R="$TMP/results"; rm -rf "$R"; mkdir -p "$R" || exit 2   # never evaluate results of an earlier run
run() { # name command... -> $R/name.out, $R/name.rc
  local name="$1"; shift
  "$@" > "$R/$name.out" 2>&1; echo $? > "$R/$name.rc"
}
if [ -z "$PARTIAL" ]; then
  run ledger bash scripts/LedgerHistory.sh
fi
run pc ftool scripts/PropertyCheck.lean
if [ -z "$PARTIAL" ]; then
  for id in $( { grep -v '^#' "$BL/registry.tsv" 2>/dev/null || true; } | tr -d '\r' | grep -v '^[[:space:]]*$' | cut -f1); do
    run "repro-$id" bash scripts/BaselineReproduce.sh "$id" "$TMP/repro" "$BL"
  done
fi
run oc ftool scripts/ObligationCheck.lean
gate_eval "$MODE" "$R" "$BL/registry.tsv" "$PARTIAL"
