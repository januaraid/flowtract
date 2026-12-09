#!/usr/bin/env bash
# Reproducible verification of the Flowtract formal specification.
# Usage (from repository root or anywhere):  bash formal/scripts/check.sh [tmpdir]
# Requires elan; the toolchain is pinned by formal/lean-toolchain.
set -euo pipefail
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
TMP="${1:-${TMPDIR:-/tmp}/flowtract-check}"
mkdir -p "$TMP"

echo "== versions"
elan --version
lean --version
lake --version

echo "== forbidden token scan (Flowtract/**/*.lean, Flowtract.lean)"
# Proof shortcuts / trust escapes that must not occur in accepted sources.
pattern='\bsorry\b|\badmit\b|^\s*axiom\b|native_decide|implemented_by|@\[extern|\bunsafe\b|decide\s*:=\s*true|debug\.skipKernelTC|Lean\.ofReduceBool|trustCompiler'
if grep -rnE "$pattern" Flowtract Flowtract.lean; then
  echo "FORBIDDEN TOKEN FOUND"; exit 1
fi
echo "none"

echo "== lake build (warningAsError = true)"
lake build Flowtract FlowtractTools

echo "== SHA-256 test vectors and serialization cases (F0-RV-04)"
lake env lean scripts/Sha256Test.lean
lake env lean scripts/SerTest.lean
echo "== SHA-256 cross-check against the system sha256sum (padding boundaries, random bytes)"
mkdir -p "$TMP/hash"; : > "$TMP/hash/list"
for n in 0 1 55 56 57 63 64 65 119 120 1000 65536 100003; do
  head -c "$n" /dev/urandom > "$TMP/hash/r$n"; echo "$TMP/hash/r$n" >> "$TMP/hash/list"
done
if command -v cygpath >/dev/null 2>&1; then while read -r f; do cygpath -m "$f"; done < "$TMP/hash/list" > "$TMP/hash/list.w"; mv "$TMP/hash/list.w" "$TMP/hash/list"; HL="$(cygpath -m "$TMP/hash/list")"; else HL="$TMP/hash/list"; fi
FLOWTRACT_HASH_LIST="$HL" lake env lean scripts/HashFiles.lean | tr -d '\r' | awk '{print $1}' > "$TMP/hash/lean.txt"
while read -r f; do sha256sum "$f" | cut -d' ' -f1; done < "$TMP/hash/list" > "$TMP/hash/sys.txt"
cmp "$TMP/hash/lean.txt" "$TMP/hash/sys.txt" && echo "sha256 cross-check: $(wc -l < "$TMP/hash/sys.txt") files identical"

echo "== axiom audit"
lake env lean scripts/AxiomAudit.lean | tail -1
echo "== axiom audit negative control (sorry / native_decide / project axiom must be rejected)"
cp scripts/NegativeControl.lean.txt NegControl.tmp.lean
if lake env lean NegControl.tmp.lean > "$TMP/negcontrol.txt" 2>&1; then
  rm -f NegControl.tmp.lean; echo "NEGATIVE CONTROL NOT REJECTED"; exit 1
fi
rm -f NegControl.tmp.lean; echo "rejected (expected)"

echo "== RV-01..16 / N-16 regression"
lake env lean scripts/RVRegression.lean > "$TMP/rv-regression.txt" 2>&1 || { tail -20 "$TMP/rv-regression.txt"; exit 1; }
echo "exit 0 ($(grep -c "" "$TMP/rv-regression.txt") lines)"

echo "== ledger history is append-only (F0-RV-01/03)"
bash scripts/LedgerHistory.sh

echo "== property preservation check (registry: active baseline, F0-RV-01..04)"
lake env lean scripts/PropertyCheck.lean > "$TMP/property-check.txt" 2>&1 || { cat "$TMP/property-check.txt"; exit 1; }
grep -E "^baseline .*entries|^transition |^TECHNICAL|^APPROVAL" "$TMP/property-check.txt"

echo "== baseline reproduction from the registered source commit, every registered baseline (F0-RV-01)"
for id in $(grep -v '^#' baselines/registry.tsv | tr -d '\r' | cut -f1); do
  bash scripts/BaselineReproduce.sh "$id" "$TMP/repro"
done

echo "== Rust obligation check (F0-RV-05..07)"
lake env lean scripts/ObligationCheck.lean > "$TMP/obligation-check.txt" 2>&1 || { grep -v "^def" "$TMP/obligation-check.txt"; exit 1; }
grep -E "obligations [0-9]|^PRODUCT CORRECTNESS|^TECHNICAL|^APPROVAL" "$TMP/obligation-check.txt"

echo "== leanchecker --fresh (kernel replay incl. imports)"
lake env leanchecker --fresh Flowtract
echo "leanchecker exit 0"

echo "== nanoda external type checker"
lake env leanexport Flowtract > "$TMP/flowtract.export"
EXPORT_PATH="$TMP/flowtract.export"
command -v cygpath >/dev/null 2>&1 && EXPORT_PATH="$(cygpath -m "$EXPORT_PATH")"
sed "s|@EXPORT@|$EXPORT_PATH|" scripts/nanoda.config.template.json > "$TMP/nanoda.json"
CFG="$TMP/nanoda.json"
command -v cygpath >/dev/null 2>&1 && CFG="$(cygpath -m "$CFG")"
PREFIX="$(lean --print-prefix)"; command -v cygpath >/dev/null 2>&1 && PREFIX="$(cygpath -u "$PREFIX")"
NANODA="$PREFIX/bin/nanoda_bin"
[ -x "$NANODA.exe" ] && NANODA="$NANODA.exe"
"$NANODA" "$CFG"

if [ "${FLOWTRACT_QUICK:-0}" != "1" ]; then
  echo "== F0 controls after the fix (scripts/controls/run.sh)"
  bash scripts/controls/run.sh "$TMP/controls" | tee "$TMP/controls.txt" | grep -E "^(PASS|FAIL|== )"
  [ "${PIPESTATUS[0]}" = 0 ] || exit 1
  echo "== F0 controls before the fix (scripts/controls/before.sh, commit f880af2)"
  bash scripts/controls/before.sh "$TMP/before" | tee "$TMP/before.txt" | grep -E "^(ACCEPTED-BEFORE|UNEXPECTED|== )"
  [ "${PIPESTATUS[0]}" = 0 ] || exit 1
  echo "== F0 controls before the second fix (scripts/controls/before2.sh, commit 8a6743e)"
  bash scripts/controls/before2.sh "$TMP/before2" | tee "$TMP/before2.txt" | grep -E "^(ACCEPTED-BEFORE|UNEXPECTED|== )"
  [ "${PIPESTATUS[0]}" = 0 ] || exit 1
fi

echo "== ALL TECHNICAL CHECKS PASSED"
echo "== approval gate (F0-RV-12; informational here, exit code of gate.sh approved)"
gs=0; FLOWTRACT_GATE_TMP="$TMP/gate" bash scripts/gate.sh approved > "$TMP/gate.txt" 2>&1 || gs=$?
grep -E "^(TECHNICAL|APPROVAL|GATE)" "$TMP/gate.txt" || true
echo "gate.sh approved exit $gs (0 approved, 3 approvals pending, 1 technical failure)"
[ "$gs" = 0 ] || [ "$gs" = 3 ] || exit 1
exit 0

