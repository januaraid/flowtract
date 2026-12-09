#!/usr/bin/env bash
# F0-RV-01/03: the ledgers are append-only. For every commit that touched a ledger file,
# the data lines of the previous version must be a prefix of the data lines of the next
# version; the working tree is compared with HEAD the same way. Comment lines may change.
# Protecting the git history itself (no force-push) is the external obligation EXT-REPO-01.
#
# Usage: bash scripts/LedgerHistory.sh [repoRoot]
set -euo pipefail
cd "$(dirname "$0")/.."
REPO="${1:-$(git rev-parse --show-toplevel)}"
FILES="formal/baselines/registry.tsv formal/baselines/approvals.tsv formal/baselines/changes.tsv formal/obligations/evidence.tsv formal/obligations/exemptions.tsv"
data() { grep -v '^#' | tr -d '\r' | grep -v '^[[:space:]]*$' || true; }
# whole-line prefix: the first N lines of $2 equal $1 (N = number of lines of $1)
isprefix() {
  [ -z "$1" ] && return 0
  local n; n="$(printf '%s\n' "$1" | wc -l)"
  [ "$(printf '%s\n' "$2" | head -n "$n")" = "$1" ]
}
fail=0
for p in $FILES; do
  prev=""
  commits="$(git -C "$REPO" log --reverse --format=%H -- "$p" 2>/dev/null || true)"
  n=0
  for c in $commits; do
    cur="$(git -C "$REPO" show "$c:$p" 2>/dev/null | data)"
    if ! isprefix "$prev" "$cur"; then
      echo "LEDGER VIOLATION: $p rewritten in commit $c (data lines removed or changed)"; fail=1
    fi
    if [ -z "$cur" ] && [ -n "$prev" ]; then
      echo "LEDGER VIOLATION: $p emptied in commit $c"; fail=1
    fi
    prev="$cur"; n=$((n+1))
  done
  if [ -f "$REPO/$p" ]; then
    work="$(data < "$REPO/$p")"
    if ! isprefix "$prev" "$work"; then
      echo "LEDGER VIOLATION: $p modified in the working tree (data lines removed or changed)"; fail=1
    fi
  elif [ -n "$prev" ]; then
    echo "LEDGER VIOLATION: $p deleted"; fail=1
  fi
  echo "$p: $n commits checked, append-only"
done
[ "$fail" = 0 ] || exit 1
