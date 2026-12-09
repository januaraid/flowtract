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
# `technical` but never `approved`. Phase transitions (e.g. F0 -> F1) require `approved` = 0.
# Checks: ledger history (append-only), property preservation, reproduction of every
# registered baseline from its source commit, obligation check.
# `--ledgers-only` (used by the controls in scratch copies only) runs just the property and
# obligation checks and prints PARTIAL; it is not a gate for CI.
set -uo pipefail
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
MODE="${1:-}"; PARTIAL=0; [ "${2:-}" = "--ledgers-only" ] && PARTIAL=1
case "$MODE" in technical|approved) ;; *) echo "usage: gate.sh technical|approved [--ledgers-only]"; exit 2;; esac
TMP="${FLOWTRACT_GATE_TMP:-${TMPDIR:-/tmp}/flowtract-gate}"; mkdir -p "$TMP" || exit 2
BL="${FLOWTRACT_BASELINES:-baselines}"
tech=0
if [ "$PARTIAL" = 0 ]; then
  bash scripts/LedgerHistory.sh > "$TMP/ledger.txt" 2>&1 || { tech=1; cat "$TMP/ledger.txt"; }
fi
lake env lean scripts/PropertyCheck.lean > "$TMP/pc.txt" 2>&1 || { tech=1; grep -A40 "FAILED" "$TMP/pc.txt" | head -40; }
if [ "$PARTIAL" = 0 ]; then
  for id in $(grep -v '^#' "$BL/registry.tsv" | tr -d '\r' | cut -f1); do
    bash scripts/BaselineReproduce.sh "$id" "$TMP/repro" "$BL" > "$TMP/repro-$id.txt" 2>&1 || { tech=1; cat "$TMP/repro-$id.txt"; }
  done
fi
lake env lean scripts/ObligationCheck.lean > "$TMP/oc.txt" 2>&1 || { tech=1; grep -A40 "FAILED" "$TMP/oc.txt" | head -40; }
pend=0
for f in "$TMP/pc.txt" "$TMP/oc.txt"; do
  n="$(grep -oE 'APPROVAL: PENDING [0-9]+' "$f" | awk '{print $3}')"; pend=$((pend + ${n:-0}))
done
[ "$PARTIAL" = 1 ] && echo "PARTIAL GATE (ledgers only; controls)"
if [ "$tech" != 0 ]; then echo "GATE: TECHNICAL FAILURE (exit 1)"; exit 1; fi
echo "TECHNICAL: PASS"
if [ "$pend" = 0 ]; then echo "APPROVAL: COMPLETE"; else echo "APPROVAL: PENDING $pend"; grep -h "^.*pending: " "$TMP/pc.txt" "$TMP/oc.txt" | sed 's/^.*pending: /  pending: /' | head -20; fi
if [ "$MODE" = technical ]; then echo "GATE technical: PASS (exit 0)"; exit 0; fi
if [ "$pend" = 0 ]; then echo "GATE approved: PASS (exit 0)"; exit 0; fi
echo "GATE approved: BLOCKED, $pend approvals pending (exit 3)"; exit 3
