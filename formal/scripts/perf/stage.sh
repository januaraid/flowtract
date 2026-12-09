#!/usr/bin/env bash
# OPT-03: one verification stage (for measurement by measure.ps1, via scripts/perf/run.sh).
# The stage definitions follow the F0.1 tree (native tooling via ftool, regression library);
# the pre-F0.1 numbers in docs were measured with the same stage names on commit 5ef9534,
# where every Lean tool ran interpreted and the Flowtract root included the frozen copies.
# Usage (from formal/): bash scripts/perf/stage.sh <stage> <tmpdir>
set -euo pipefail
cd "$(dirname "$0")/../.."
export PATH="$HOME/.elan/bin:$PATH"
source scripts/lib/ftool.sh
source scripts/lib/scratch.sh
S="$1"; scratch_claim "$2" || exit 2; TMP="$2"
mp() { if command -v cygpath >/dev/null 2>&1; then cygpath -m "$1"; else echo "$1"; fi; }
T="${FLOWTRACT_TARGETS:-Flowtract FlowtractRegression FlowtractTools}"
case "$S" in
  build-clean)  rm -rf .lake/build; lake build $T >/dev/null ;;
  build-noop)   lake build $T >/dev/null ;;
  build-spec-clean) rm -rf .lake/build; lake build Flowtract >/dev/null ;;
  fingerprint)  ftool scripts/PropertyBaseline.lean > "$TMP/fp.tsv" ;;
  fingerprint-interp) FLOWTRACT_NATIVE=0 lake env lean scripts/PropertyBaseline.lean > "$TMP/fpi.tsv" ;;
  axiom-audit)  lake env lean scripts/AxiomAudit.lean > "$TMP/axiom.txt" ;;
  rv-regression) lake env lean scripts/RVRegression.lean > "$TMP/rv.txt" ;;
  ledger-history) bash scripts/LedgerHistory.sh > "$TMP/ledger.txt" ;;
  property-check) ftool scripts/PropertyCheck.lean > "$TMP/pc.txt" ;;
  obligation-check) ftool scripts/ObligationCheck.lean > "$TMP/oc.txt" ;;
  baseline-repro) bash scripts/BaselineReproduce.sh v0.6 "$TMP/repro" > "$TMP/repro.txt" ;;
  leanchecker)  lake env leanchecker --fresh FlowtractRegression > "$TMP/lc.txt" ;;
  leanexport)   lake env leanexport FlowtractRegression > "$TMP/flowtract.export" ;;
  nanoda)
    sed "s|@EXPORT@|$(mp "$TMP/flowtract.export")|" scripts/nanoda.config.template.json > "$TMP/nanoda.json"
    PREFIX="$(lean --print-prefix)"; command -v cygpath >/dev/null 2>&1 && PREFIX="$(cygpath -u "$PREFIX")"
    N="$PREFIX/bin/nanoda_bin"; [ -x "$N.exe" ] && N="$N.exe"
    "$N" "$(mp "$TMP/nanoda.json")" > "$TMP/nanoda.txt" ;;
  frozen-check) bash scripts/FrozenCheck.sh "$TMP/frozen" > "$TMP/frozen.txt" ;;
  gate)         FLOWTRACT_GATE_TMP="$TMP/gate" bash scripts/gate.sh approved > "$TMP/gate.txt" ;;   # exit 3 (approvals pending) is recorded as 3
  controls)     bash scripts/controls/run.sh "$TMP/controls" > "$TMP/controls.txt" ;;
  before)       bash scripts/controls/before.sh "$TMP/before" > "$TMP/before.txt" ;;
  before2)      bash scripts/controls/before2.sh "$TMP/before2" > "$TMP/before2.txt" ;;
  verify-daily)  bash scripts/verify.sh daily "$TMP/vd" > "$TMP/vd.txt" 2>&1 ;;
  verify-commit) bash scripts/verify.sh commit "$TMP/vc" > "$TMP/vc.txt" 2>&1 ;;
  verify-phase)  bash scripts/verify.sh phase "$TMP/vp" > "$TMP/vp.txt" 2>&1 ;;   # exit 3 (approvals pending) is recorded as 3
  check)        bash scripts/check.sh "$TMP/check" > "$TMP/check.txt" 2>&1 ;;
  *) echo "unknown stage $S"; exit 2 ;;
esac
