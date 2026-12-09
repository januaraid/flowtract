#!/usr/bin/env bash
# Verification modes of the Flowtract formal specification (F0.1 / OPT-06).
#
#   bash formal/scripts/verify.sh daily  [tmpdir]   incremental build + all fast checks
#   bash formal/scripts/verify.sh commit [tmpdir]   daily + baseline reproduction, independent
#                                                   kernel replays, controls, gate (technical)
#   bash formal/scripts/verify.sh phase  [tmpdir]   clean build + commit + frozen-copy check,
#                                                   native/interpreted differential, the
#                                                   before-fix controls, gate (approved)
#
# Exit: 0  every stage of the mode passed (phase: and the approved gate passed)
#       1  a stage failed (technical failure)
#       3  phase only: technical checks passed, owner approvals pending
#       2  usage error
# The coverage of the mode is printed at the end; a daily or commit result is never an approval
# and never a phase result. No result is cached between runs: every stage of the mode runs, and
# results are taken only from this run (the gate evaluates the result files written below).
set -uo pipefail
cd "$(dirname "$0")/.."
FORMAL="$(pwd)"
export PATH="$HOME/.elan/bin:$PATH"
source scripts/lib/ftool.sh
source scripts/lib/gate_eval.sh
source scripts/lib/scratch.sh
MODE="${1:-}"
case "$MODE" in daily|commit|phase) ;; *) echo "usage: verify.sh daily|commit|phase [tmpdir]"; exit 2;; esac
# The scratch directory is emptied, but only if it is new, empty or already marked as a
# Flowtract scratch directory (scripts/lib/scratch.sh); any other existing directory is refused.
scratch_tmp "${2:-}" "${TMPDIR:-/tmp}/flowtract-verify-$MODE"; TMP="$SCRATCH_DIR"
scratch_reset "$TMP" "$SCRATCH_HOW" || exit 2
R="$TMP/results"; mkdir -p "$R"
mp() { if command -v cygpath >/dev/null 2>&1; then cygpath -m "$1"; else echo "$1"; fi; }
SUMMARY="$TMP/stages.tsv"; printf 'stage\tresult\texit\tseconds\n' > "$SUMMARY"
FAILED=0
stage() { # name function -> runs the function, records result, exact exit code and wall time; stops on failure
  local name="$1" fn="$2" t0 rc res
  echo "== $name"
  t0=$SECONDS
  "$fn"; rc=$?
  # The exit code is recorded as it is. Only the approved gate may end with 3 (technical pass,
  # approvals pending): that is recorded as `pending`, never as `pass`, and is not a failure.
  if [ "$rc" = 0 ]; then res=pass
  elif [ "$name" = gate ] && [ "$MODE" = phase ] && [ "$rc" = 3 ]; then res=pending
  else res=FAIL; fi
  printf '%s\t%s\t%s\t%s\n' "$name" "$res" "$rc" "$((SECONDS - t0))" >> "$SUMMARY"
  if [ "$res" = FAIL ]; then echo "STAGE FAILED: $name (exit $rc)"; FAILED=1; finish; fi
}
record() { # name command... -> $R/name.out, $R/name.rc, returns the exit code
  local name="$1"; shift
  "$@" > "$R/$name.out" 2>&1; local rc=$?; echo $rc > "$R/$name.rc"; return $rc
}

s_versions() { elan --version && lean --version && lake --version; }
s_tokens() {
  # Proof shortcuts / trust escapes that must not occur in accepted sources (both libraries).
  local pattern='\bsorry\b|\badmit\b|^\s*axiom\b|native_decide|implemented_by|@\[extern|\bunsafe\b|decide\s*:=\s*true|debug\.skipKernelTC|Lean\.ofReduceBool|trustCompiler'
  if grep -rnE "$pattern" Flowtract Flowtract.lean FlowtractRegression.lean; then echo "FORBIDDEN TOKEN FOUND"; return 1; fi
  echo "none"
}
s_separation() {
  # The current specification does not depend on the regression library (OPT-01/02).
  local bad
  bad="$(grep -rlE '^import (Flowtract\.Regression|FlowtractRegression)' Flowtract.lean Flowtract --include=*.lean | grep -v '^Flowtract/Regression/' || true)"
  [ -z "$bad" ] || { echo "current specification imports the regression library: $bad"; return 1; }
  grep -qE '^import Flowtract\.Regression\.' FlowtractRegression.lean || { echo "regression root imports nothing"; return 1; }
  echo "Flowtract root and current modules import no Flowtract.Regression module"
}
s_clean() { rm -rf .lake/build && echo "removed .lake/build (no build cache)"; }
s_build() { lake build Flowtract FlowtractRegression FlowtractTools; }
s_hash() {
  ftool scripts/Sha256Test.lean && ftool scripts/SerTest.lean || return 1
  mkdir -p "$TMP/hash"; : > "$TMP/hash/list"
  local n f HL
  for n in 0 1 55 56 57 63 64 65 119 120 1000 65536 100003; do
    head -c "$n" /dev/urandom > "$TMP/hash/r$n"; echo "$TMP/hash/r$n" >> "$TMP/hash/list"
  done
  if command -v cygpath >/dev/null 2>&1; then while read -r f; do cygpath -m "$f"; done < "$TMP/hash/list" > "$TMP/hash/list.w"; mv "$TMP/hash/list.w" "$TMP/hash/list"; fi
  HL="$(mp "$TMP/hash/list")"
  FLOWTRACT_HASH_LIST="$HL" ftool scripts/HashFiles.lean | tr -d '\r' | awk '{print $1}' > "$TMP/hash/lean.txt"
  while read -r f; do sha256sum "$f" | cut -d' ' -f1; done < "$TMP/hash/list" > "$TMP/hash/sys.txt"
  [ -s "$TMP/hash/sys.txt" ] && cmp "$TMP/hash/lean.txt" "$TMP/hash/sys.txt" && echo "sha256 cross-check: $(wc -l < "$TMP/hash/sys.txt") files identical"
}
s_axiom() { lake env lean scripts/AxiomAudit.lean > "$TMP/axiom.txt" 2>&1 || { tail -20 "$TMP/axiom.txt"; return 1; }; tail -1 "$TMP/axiom.txt"; }
s_negcontrol() {
  cp scripts/NegativeControl.lean.txt NegControl.tmp.lean
  if lake env lean NegControl.tmp.lean > "$TMP/negcontrol.txt" 2>&1; then rm -f NegControl.tmp.lean; echo "NEGATIVE CONTROL NOT REJECTED"; return 1; fi
  rm -f NegControl.tmp.lean; echo "rejected (expected)"
}
s_rv() { lake env lean scripts/RVRegression.lean > "$TMP/rv-regression.txt" 2>&1 || { tail -20 "$TMP/rv-regression.txt"; return 1; }; echo "exit 0 ($(grep -c "" "$TMP/rv-regression.txt") lines)"; }
s_ledger() { record ledger bash scripts/LedgerHistory.sh; local rc=$?; cat "$R/ledger.out"; return $rc; }
s_pc() { record pc ftool scripts/PropertyCheck.lean; local rc=$?
  grep -E "^baseline .*entries|^transition |^TECHNICAL|^APPROVAL|FAILED" "$R/pc.out"; [ $rc = 0 ] || cat "$R/pc.out" | tail -40; return $rc; }
s_oc() { record oc ftool scripts/ObligationCheck.lean; local rc=$?
  grep -E "obligations [0-9]|^PRODUCT CORRECTNESS|^TECHNICAL|^APPROVAL" "$R/oc.out"; [ $rc = 0 ] || grep -v "^def" "$R/oc.out" | tail -40; return $rc; }
s_repro() {
  local id ids rc=0
  ids="$( { grep -v '^#' baselines/registry.tsv || true; } | tr -d '\r' | grep -v '^[[:space:]]*$' | cut -f1)"
  [ -n "$ids" ] || { echo "no registered baseline"; return 1; }
  for id in $ids; do record "repro-$id" bash scripts/BaselineReproduce.sh "$id" "$TMP/repro" || rc=1; cat "$R/repro-$id.out"; done
  return $rc
}
s_leanchecker() {
  # FlowtractRegression imports the whole current specification: one fresh replay covers both.
  lake env leanchecker --fresh FlowtractRegression && echo "leanchecker exit 0 (Flowtract and FlowtractRegression, imports replayed)"
}
s_nanoda() {
  lake env leanexport FlowtractRegression > "$TMP/flowtract.export" || return 1
  local EXPORT_PATH CFG PREFIX NANODA
  EXPORT_PATH="$(mp "$TMP/flowtract.export")"
  sed "s|@EXPORT@|$EXPORT_PATH|" scripts/nanoda.config.template.json > "$TMP/nanoda.json"
  CFG="$(mp "$TMP/nanoda.json")"
  PREFIX="$(lean --print-prefix)"; command -v cygpath >/dev/null 2>&1 && PREFIX="$(cygpath -u "$PREFIX")"
  NANODA="$PREFIX/bin/nanoda_bin"; [ -x "$NANODA.exe" ] && NANODA="$NANODA.exe"
  "$NANODA" "$CFG"
}
s_frozen() { bash scripts/FrozenCheck.sh "$TMP/frozen"; }
s_native_diff() {
  # The native tooling must be byte-identical to the interpreted reference (OPT-05).
  # Both the output and the exit code are compared; the reference run must itself exit 0.
  local f rc=0 ri rn D="$TMP/native-diff"
  mkdir -p "$D"
  same() { # label interpOut interpRc nativeOut nativeRc
    if ! cmp "$2" "$4"; then echo "native differential: $1 output differs"; rc=1; fi
    if [ "$3" != "$5" ]; then echo "native differential: $1 exit code differs (interpreter $3, native $5)"; rc=1; fi
    if [ "$3" != 0 ]; then echo "native differential: $1 interpreter exit $3"; rc=1; fi
    echo "  $1: interpreter exit $3, native exit $5"
  }
  for f in PropertyBaseline Sha256Test SerTest; do
    FLOWTRACT_NATIVE=0 lake env lean "scripts/$f.lean" > "$D/$f-interp.txt" 2>&1; ri=$?
    ftool "scripts/$f.lean" > "$D/$f-native.txt" 2>&1; rn=$?
    same "$f" "$D/$f-interp.txt" "$ri" "$D/$f-native.txt" "$rn"
  done
  # the native results of this run (property-check and obligation-check stages) are the ones the gate evaluates
  FLOWTRACT_NATIVE=0 lake env lean scripts/PropertyCheck.lean > "$D/pc-interp.txt" 2>&1; ri=$?
  same PropertyCheck "$D/pc-interp.txt" "$ri" "$R/pc.out" "$(tr -d ' \r\n' < "$R/pc.rc")"
  FLOWTRACT_NATIVE=0 lake env lean scripts/ObligationCheck.lean > "$D/oc-interp.txt" 2>&1; ri=$?
  same ObligationCheck "$D/oc-interp.txt" "$ri" "$R/oc.out" "$(tr -d ' \r\n' < "$R/oc.rc")"
  [ $rc = 0 ] && echo "PropertyBaseline, PropertyCheck, ObligationCheck, Sha256Test, SerTest: native output and exit code identical to the interpreter"
  return $rc
}
s_controls() { bash scripts/controls/run.sh "$TMP/controls" > "$TMP/controls.txt" 2>&1; local rc=$?
  grep -E "^(PASS|FAIL|== )" "$TMP/controls.txt"; return $rc; }
s_before() { bash scripts/controls/before.sh "$TMP/before" > "$TMP/before.txt" 2>&1; local rc=$?
  grep -E "^(ACCEPTED-BEFORE|UNEXPECTED|== )" "$TMP/before.txt"; return $rc; }
s_before2() { bash scripts/controls/before2.sh "$TMP/before2" > "$TMP/before2.txt" 2>&1; local rc=$?
  grep -E "^(ACCEPTED-BEFORE|UNEXPECTED|== )" "$TMP/before2.txt"; return $rc; }
GATE_RC=1
s_gate() {
  local gm=technical; [ "$MODE" = phase ] && gm=approved
  gate_eval "$gm" "$R" baselines/registry.tsv > "$TMP/gate.txt"; GATE_RC=$?
  cat "$TMP/gate.txt" | grep -vE '^  pending'
  return $GATE_RC
}

coverage() {
  case "$MODE" in
    daily) cat <<'EOF'
COVERAGE daily: incremental build of Flowtract, FlowtractRegression, FlowtractTools; separation;
  forbidden tokens; SHA-256/serialization tests; axiom audit (both libraries); negative control;
  RV regression; ledger history; property check (all properties of the active baseline);
  obligation check.
NOT COVERED: baseline reproduction from Git, independent kernel replays (leanchecker, nanoda),
  controls, frozen-copy check, native/interpreted differential, before-fix controls, approval gate.
A daily result is partial: it is never a commit or phase result and never an approval.
EOF
    ;;
    commit) cat <<'EOF'
COVERAGE commit: daily + reproduction of every registered baseline from its Git commit,
  leanchecker --fresh and nanoda over FlowtractRegression (whole current specification and the
  regression library), controls (scripts/controls/run.sh), technical gate on this run's results.
NOT COVERED: clean build, frozen-copy check against Git, native/interpreted differential,
  before-fix controls (before.sh, before2.sh), approved gate. Not a phase result, not an approval.
EOF
    ;;
    phase) cat <<'EOF'
COVERAGE phase: clean build (no build cache) + every commit stage + frozen-copy check against the
  Git source commits (rebuilding them) + native/interpreted differential + before-fix controls +
  approved gate on this run's results. Exit 0 only if the approved gate passes.
EOF
    ;;
  esac
}
finish() {
  echo "== summary ($MODE)"; column -t -s $'\t' "$SUMMARY" 2>/dev/null || cat "$SUMMARY"
  coverage
  local ec=0
  if [ "$FAILED" != 0 ]; then echo "VERIFY $MODE: TECHNICAL FAILURE (exit 1)"; ec=1
  elif [ "$MODE" = phase ] && [ "$GATE_RC" = 3 ]; then echo "VERIFY phase: TECHNICAL PASS, APPROVALS PENDING (exit 3)"; ec=3
  elif [ "$MODE" = phase ] && [ "$GATE_RC" = 0 ]; then echo "VERIFY phase: PASS, approved gate passed (exit 0)"
  elif [ "$MODE" = phase ]; then echo "VERIFY phase: TECHNICAL FAILURE (gate exit $GATE_RC; exit 1)"; ec=1
  else echo "VERIFY $MODE: TECHNICAL PASS for the coverage above (exit 0; partial, not an approval)"; fi
  # the exit code of this run, recorded exactly (also for callers that only keep the output)
  echo "$ec" > "$TMP/exit-code"
  echo "VERIFY EXIT CODE: $ec"
  exit "$ec"
}

stage versions s_versions
stage forbidden-tokens s_tokens
stage separation s_separation
[ "$MODE" = phase ] && stage clean s_clean
stage build s_build
stage hash-tests s_hash
stage axiom-audit s_axiom
stage negative-control s_negcontrol
stage rv-regression s_rv
stage ledger-history s_ledger
stage property-check s_pc
stage obligation-check s_oc
if [ "$MODE" != daily ]; then
  stage baseline-reproduction s_repro
  stage leanchecker s_leanchecker
  stage nanoda s_nanoda
fi
if [ "$MODE" = phase ]; then
  stage frozen-check s_frozen
  stage native-differential s_native_diff
fi
if [ "$MODE" != daily ]; then stage controls s_controls; fi
if [ "$MODE" = phase ]; then
  stage before-controls s_before
  stage before2-controls s_before2
fi
if [ "$MODE" != daily ]; then stage gate s_gate; fi
finish
