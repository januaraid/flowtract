#!/usr/bin/env bash
# Verification of the current formal specification (the only one; earlier versions are in Git).
#   bash formal/scripts/verify.sh commit   build, forbidden tokens, audit (axioms, required
#                                           theorems, counts per requirement), check of the audit itself,
#                                           the module of the page and the tables built into flowtract are
#                                           the ones of these definitions
#   bash formal/scripts/verify.sh phase    commit + independent kernel replays (leanchecker
#                                           --fresh, nanoda) of the whole specification
# During development use `lake build` (incremental) and `lake env lean <file>`.
# Exit 0 = every stage passed, 1 = a stage failed, 2 = usage.
set -uo pipefail
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
MODE="${1:-}"
case "$MODE" in commit|phase) ;; *) echo "usage: verify.sh commit|phase"; exit 2 ;; esac
OUT=.lake/verify; mkdir -p "$OUT"
FAILED=0; SUMMARY=""

stage() { # name command...
  local name="$1"; shift
  echo "== $name"
  local t0=$SECONDS
  "$@"; local rc=$?
  SUMMARY+="$name $([ $rc = 0 ] && echo pass || echo FAIL) $rc $((SECONDS - t0))"$'\n'
  [ $rc = 0 ] || { FAILED=1; echo "STAGE FAILED: $name (exit $rc)"; }
  return $rc
}
finish() {
  echo "== summary ($MODE)"
  printf 'stage result exit seconds\n%s' "$SUMMARY" | { column -t 2>/dev/null || awk '{printf "%-18s %-7s %-5s %s\n", $1, $2, $3, $4}'; }
  echo "VERIFY $MODE: $([ $FAILED = 0 ] && echo PASS || echo FAIL) (exit $FAILED)"
  exit $FAILED
}

s_versions() { elan --version && lean --version && lake --version; }
s_build() { lake build Flowtract; }
s_tokens() {
  # Proof shortcuts and trust escapes that must not occur in the specification sources.
  local pattern='\bsorry\b|\badmit\b|^\s*axiom\b|native_decide|implemented_by|@\[extern|\bunsafe\b|decide\s*:=\s*true|debug\.skipKernelTC|Lean\.ofReduceBool|trustCompiler'
  if grep -rnE "$pattern" Flowtract Flowtract.lean; then echo "FORBIDDEN TOKEN FOUND"; return 1; fi
  echo "none"
}
s_audit() { lake env lean scripts/Audit.lean | tee "$OUT/audit.txt"; return "${PIPESTATUS[0]}"; }
s_dialect_boundary() {
  lake env lean scripts/DialectBoundary.lean || return 1
  # The check is not formally verified: a copy that does not allow Flowtract.Proto, which the area imports, must be
  # rejected, and must report it.
  sed 's/ || (`Flowtract\.Proto)\.isPrefixOf m//' \
    scripts/DialectBoundary.lean > "$OUT/NegBoundary.lean"
  if lake env lean "$OUT/NegBoundary.lean" > "$OUT/negboundary.txt" 2>&1; then echo "NOT REJECTED"; return 1; fi
  local w="imports Flowtract.Proto"
  grep -q "$w" "$OUT/negboundary.txt" || { echo "not reported: $w"; return 1; }
  echo "without Flowtract.Proto among the allowed: rejected and reported (expected)"
}
s_audit_selftest() {
  # The audit is not formally verified: check that it rejects sorry, native_decide and a
  # project axiom (the same audit code, with four bad declarations inserted), and a module no root imports.
  awk '{print} /^import Flowtract$/ {while ((getline l < "scripts/negative-control.txt") > 0) print l}' \
    scripts/Audit.lean | sed 's/found : Array Name := #\[`Flowtract\]/found : Array Name := #[`Flowtract, `Flowtract.NegControl.Unreached]/' > "$OUT/NegControl.lean"
  if lake env lean "$OUT/NegControl.lean" > "$OUT/negcontrol.txt" 2>&1; then echo "NOT REJECTED"; return 1; fi
  for w in "bySorry uses sorryAx" "byNative uses Flowtract.NegControl.byNative._native" "project axiom: Flowtract.NegControl.ax" "byAx uses Flowtract.NegControl.ax" "no root imports Flowtract.NegControl.Unreached"; do
    grep -q "$w" "$OUT/negcontrol.txt" || { echo "not reported: $w"; return 1; }
  done
  echo "rejected with all five violations reported (expected)"
}
s_page_module() {
  # The WebAssembly module in the repository is made from these definitions: SHA-256 of the module and of its
  # inputs against viewer/module.sha256. Needs Python only; a stale module fails here before it is committed.
  local py; for py in python3 python; do "$py" -c "" >/dev/null 2>&1 && break; done
  "$py" ../scripts/check_viewer_module.py identity
}
s_tables() {
  # The two tables built into `flowtract`: the modules that compare them are not built again after an edit of a
  # table alone (lake does not see it), so they are written once more here and compared. So are the steps in CHANGELOG.md
  # and the table of docs/script-forms.md.
  rm -rf "$OUT/tables"; mkdir -p "$OUT/tables/Flowtract/Provision" "$OUT/tables/Flowtract/Help"
  lake env lean --run scripts/WriteTables.lean "$OUT/tables/" || return 1
  cmp "$OUT/tables/Flowtract/Provision/Table.json" Flowtract/Provision/Table.json && cmp "$OUT/tables/Flowtract/Help/Table.json" Flowtract/Help/Table.json && tr -d '\r' < ../CHANGELOG.md | cmp "$OUT/tables/CHANGELOG.md" - && tr -d '\r' < ../docs/script-forms.md | cmp "$OUT/tables/script-forms.md" - && echo "the two tables, the steps in CHANGELOG.md and the table of docs/script-forms.md are those of the definitions"
}
s_leanchecker() { lake env leanchecker --fresh Flowtract && echo "leanchecker --fresh Flowtract: exit 0"; }
s_nanoda() {
  # every constant of Flowtract with all it uses, not everything the library imports (ExportRoots.lean says why)
  local R="$PWD/$OUT/roots" SEP=:; command -v cygpath >/dev/null 2>&1 && { R="$(cygpath -m "$R")"; SEP=';'; }
  mkdir -p "$R"
  lake env lean -o "$R/ExportRoots.olean" scripts/ExportRoots.lean | tee "$OUT/roots.txt"; [ "${PIPESTATUS[0]}" = 0 ] || return 1
  ROOTS="$SEP$R" lake env bash -c 'LEAN_PATH="$LEAN_PATH$ROOTS" leanexport ExportRoots -- Roots.all' > "$OUT/flowtract.export" || return 1
  local P PREFIX NANODA WANT GOT
  P="$OUT/flowtract.export"; command -v cygpath >/dev/null 2>&1 && P="$(cygpath -m "$P")"
  sed "s|@EXPORT@|$P|" scripts/nanoda.config.template.json > "$OUT/nanoda.json"
  PREFIX="$(lean --print-prefix)"; command -v cygpath >/dev/null 2>&1 && PREFIX="$(cygpath -u "$PREFIX")"
  NANODA="$PREFIX/bin/nanoda_bin"; [ -x "$NANODA.exe" ] && NANODA="$NANODA.exe"
  # The deepest terms need about 42 MB of stack (Linux; the usual limit is 8): the most the system allows. Where a
  # shell cannot set it, too small a stack ends nanoda with an error, and the stage fails.
  ( ulimit -s unlimited 2>/dev/null || ulimit -s "$(ulimit -Hs 2>/dev/null)" 2>/dev/null
    exec "$NANODA" "$OUT/nanoda.json" ) > "$OUT/nanoda.txt" || { tail -3 "$OUT/nanoda.txt"; return 1; }
  tail -3 "$OUT/nanoda.txt"
  # leanexport writes nothing for a name it does not find and still ends with 0; nanoda accepts an empty export
  WANT="$(sed -n 's/^\([0-9]*\) constants of Flowtract.*/\1/p' "$OUT/roots.txt" | tr -d '\r')"
  GOT="$(sed -n 's/^Checked \([0-9]*\) declarations.*/\1/p' "$OUT/nanoda.txt" | tr -d '\r')"
  [ "${WANT:-0}" -gt 0 ] && [ "${GOT:-0}" -ge "$WANT" ] || { echo "nanoda checked ${GOT:-0} declarations, expected at least ${WANT:-0}"; return 1; }
}

stage versions s_versions
stage build s_build || finish
stage forbidden-tokens s_tokens
stage audit s_audit
stage audit-selftest s_audit_selftest
stage dialect-boundary s_dialect_boundary
stage page-module s_page_module
stage tables s_tables
if [ "$MODE" = phase ]; then
  stage leanchecker s_leanchecker
  stage nanoda s_nanoda
fi
finish
