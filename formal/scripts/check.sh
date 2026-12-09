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

echo "== axiom audit"
lake env lean scripts/AxiomAudit.lean | tail -1

echo "== property preservation check (baseline: $(cat baselines/ACTIVE))"
lake env lean scripts/PropertyCheck.lean | grep -E "baseline " || true
lake env lean scripts/PropertyCheck.lean > /dev/null

echo "== Rust obligation catalog check"
lake env lean scripts/ObligationCheck.lean 2>&1 | grep -E "obligations [0-9]"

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

echo "== ALL CHECKS PASSED"
