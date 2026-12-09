#!/usr/bin/env bash
# F0.1 / OPT-01: the frozen copies are faithful to their Git source commits and minimal.
#  1. every frozen module of the regression library is listed in regression/frozen.tsv;
#  2. the tree of each sourceCommit (current tooling overlaid, as in BaselineReproduce.sh) is
#     built completely with the current toolchain: this re-checks the complete earlier
#     specification, its theorems and examples included (lake build fails otherwise);
#  3. every constant of the frozen module, with `Flowtract.V0x` mapped back to `Flowtract`,
#     has the same declaration digest as the constant of that name at sourceCommit;
#  4. minimality: scripts/FrozenPrune.lean prints no `delete` line and the frozen modules
#     contain no `example`.
# Usage (from formal/): bash scripts/FrozenCheck.sh [tmpdir]
set -euo pipefail
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
source scripts/lib/ftool.sh
source scripts/lib/scratch.sh
REPO="${FLOWTRACT_GIT_REPO:-$(git rev-parse --show-toplevel)}"
scratch_tmp "${1:-}" "${TMPDIR:-/tmp}/flowtract-frozen"
scratch_claim "$SCRATCH_DIR" "$SCRATCH_HOW" || exit 2; TMP="$SCRATCH_DIR"
mp() { if command -v cygpath >/dev/null 2>&1; then cygpath -m "$1"; else echo "$1"; fi; }
fail=0
MAN="$(grep -v '^#' regression/frozen.tsv | tr -d '\r' | grep -v '^[[:space:]]*$')"
[ -n "$MAN" ] || { echo "FROZEN CHECK: empty manifest"; exit 1; }
# 1. manifest covers exactly the frozen modules present
have="$(ls Flowtract/Regression/ | grep -E '^V[0-9]+\.lean$' | sed -E 's#\.lean$##; s#^#Flowtract.Regression.#' | sort)"
want="$(cut -f1 <<<"$MAN" | sort)"
[ "$have" = "$want" ] || { echo "FROZEN CHECK: manifest [$(echo $want)] differs from frozen modules [$(echo $have)]"; exit 1; }
FLOWTRACT_FROZEN_MODE=frozen ftool scripts/FrozenDigests.lean > "$TMP/frozen.tsv" 2>&1 || { echo "FROZEN CHECK: FrozenDigests failed"; tail -20 "$TMP/frozen.tsv"; exit 1; }
while IFS=$'\t' read -r mod ns commit; do
  w="$TMP/src-${commit:0:12}"; rm -rf "$w"; mkdir -p "$w"
  git -C "$REPO" cat-file -e "$commit^{commit}" || { echo "FROZEN CHECK: unknown commit $commit"; exit 1; }
  git -C "$REPO" archive "$commit" formal | tar -x -C "$w"
  t="$w/formal"
  cmp -s <(tr -d '\r' < lean-toolchain) <(tr -d '\r' < "$t/lean-toolchain") || { echo "FROZEN CHECK: toolchain of $commit differs"; exit 1; }
  rm -rf "$t/FlowtractTools"; cp -r FlowtractTools FlowtractTools.lean lakefile.toml "$t/"
  [ -f "$t/FlowtractRegression.lean" ] || printf 'import Flowtract\n' > "$t/FlowtractRegression.lean"
  mkdir -p "$t/scripts" "$t/scripts/lib"; cp scripts/FrozenDigests.lean "$t/scripts/"; cp scripts/lib/ftool.sh "$t/scripts/lib/"
  [ -d .lake ] && cp -r .lake "$t/.lake"
  awk -F'\t' -v m="$mod" '$1 == m {print $2}' "$TMP/frozen.tsv" > "$TMP/names-$commit.txt"
  awk -F'\t' -v m="$mod" '$1 == m {print $2 "\t" $3}' "$TMP/frozen.tsv" > "$TMP/want-$commit.tsv"
  [ -s "$TMP/names-$commit.txt" ] || { echo "FROZEN CHECK: $mod has no constants under $ns"; fail=1; continue; }
  (cd "$t" && lake build Flowtract FlowtractRegression FlowtractTools > "$TMP/build-$commit.txt" 2>&1) \
    || { echo "FROZEN CHECK: source commit $commit does not build"; tail -20 "$TMP/build-$commit.txt"; fail=1; continue; }
  (cd "$t" && FLOWTRACT_FROZEN_MODE=historical FLOWTRACT_FROZEN_NAMES="$(mp "$TMP/names-$commit.txt")" \
    ftool scripts/FrozenDigests.lean) > "$TMP/got-$commit.tsv" 2>&1 || { echo "FROZEN CHECK: FrozenDigests failed at $commit"; tail -20 "$TMP/got-$commit.tsv"; fail=1; continue; }
  if cmp -s "$TMP/want-$commit.tsv" "$TMP/got-$commit.tsv"; then
    echo "$mod: $(wc -l < "$TMP/want-$commit.tsv") constants identical to $commit (source commit rebuilt)"
  else
    echo "FROZEN CHECK: $mod differs from $commit:"; { diff "$TMP/want-$commit.tsv" "$TMP/got-$commit.tsv" || true; } | head -20; fail=1
  fi
done <<<"$MAN"
# 4. minimality
lake env lean scripts/FrozenPrune.lean > "$TMP/prune.txt" 2>&1 || { echo "FROZEN CHECK: FrozenPrune failed"; tail -20 "$TMP/prune.txt"; exit 1; }
if grep -q '^delete' "$TMP/prune.txt"; then
  echo "FROZEN CHECK: frozen copies are not minimal:"; { grep '^delete' "$TMP/prune.txt" || true; } | head -20; fail=1
fi
if grep -nE '^example' Flowtract/Regression/V[0-9]*.lean; then echo "FROZEN CHECK: example in a frozen copy"; fail=1; fi
grep '^need' "$TMP/prune.txt"
[ "$fail" = 0 ] || { echo "FROZEN CHECK: FAILED"; exit 1; }
echo "FROZEN CHECK: PASS"
