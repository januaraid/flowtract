#!/usr/bin/env bash
# F0-RV-01: independent authenticity check of a registered baseline.
# Regenerates the baseline from the registered source commit (git tree of that commit,
# with the current fingerprint tooling overlaid) and requires byte equality (after LF
# normalization) with the registered file and the registered SHA-256.
#
# Usage (from formal/):  bash scripts/BaselineReproduce.sh <baselineId> [tmpdir] [baselinesDir]
#   or                   bash scripts/BaselineReproduce.sh --generate <commit> <out> [tmpdir]
set -euo pipefail
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
source scripts/lib/ftool.sh
source scripts/lib/scratch.sh
REPO="$(git rev-parse --show-toplevel)"

generate() { # <commit> <outFile> <tmp>
  local commit="$1" out="$2" tmp="$3"
  rm -rf "$tmp/src"; mkdir -p "$tmp/src"
  git -C "$REPO" cat-file -e "$commit^{commit}" || { echo "unknown commit $commit"; return 1; }
  git -C "$REPO" archive "$commit" formal | tar -x -C "$tmp/src"
  local w="$tmp/src/formal"
  if ! cmp -s <(tr -d '\r' < lean-toolchain) <(tr -d '\r' < "$w/lean-toolchain"); then
    echo "toolchain of $commit differs from the current one"; return 1
  fi
  # overlay the current tooling (the generator is under review; the specification is not changed)
  rm -rf "$w/FlowtractTools"
  cp -r FlowtractTools FlowtractTools.lean lakefile.toml "$w/"
  cp scripts/PropertyBaseline.lean "$w/scripts/"
  mkdir -p "$w/scripts/lib"; cp scripts/lib/ftool.sh "$w/scripts/lib/"
  # trees before F0.1 have no regression library root: their Flowtract root imports it all
  [ -f "$w/FlowtractRegression.lean" ] || printf 'import Flowtract
' > "$w/FlowtractRegression.lean"
  # build cache only (lake rebuilds every module whose source differs)
  [ -d .lake ] && cp -r .lake "$w/.lake"
  # every library the generator imports is built here (a copied .lake must never be used stale)
  (cd "$w" && lake build Flowtract FlowtractRegression FlowtractTools >/dev/null && ftool scripts/PropertyBaseline.lean) > "$out"
}

if [ "${1:-}" = "--generate" ]; then
  scratch_tmp "${4:-}" "${TMPDIR:-/tmp}/flowtract-repro"
  scratch_claim "$SCRATCH_DIR" "$SCRATCH_HOW" || exit 2
  generate "$2" "$3" "$SCRATCH_DIR"
  exit 0
fi

ID="$1"
scratch_tmp "${2:-}" "${TMPDIR:-/tmp}/flowtract-repro"
scratch_claim "$SCRATCH_DIR" "$SCRATCH_HOW" || exit 2; TMP="$SCRATCH_DIR"
DIR="${3:-baselines}"
mkdir -p "$TMP"
LINE="$(grep -v '^#' "$DIR/registry.tsv" | tr -d '\r' | awk -F'\t' -v id="$ID" '$1 == id')"
[ -n "$LINE" ] || { echo "baseline $ID not registered"; exit 1; }
FILE="$(cut -f2 <<<"$LINE")"; SHA="$(cut -f3 <<<"$LINE")"; COMMIT="$(cut -f5 <<<"$LINE")"
generate "$COMMIT" "$TMP/regenerated.tsv" "$TMP"
GOT="$(tr -d '\r' < "$TMP/regenerated.tsv" | sha256sum | cut -d' ' -f1)"
HAVE="$(tr -d '\r' < "$DIR/$FILE" | sha256sum | cut -d' ' -f1)"
echo "baseline $ID: source commit $COMMIT"
echo "  registered sha256   $SHA"
echo "  file sha256         $HAVE"
echo "  regenerated sha256  $GOT"
if [ "$GOT" = "$SHA" ] && [ "$HAVE" = "$SHA" ]; then
  echo "  reproduction: OK ($(grep -vc '^#' "$TMP/regenerated.tsv") entries)"
else
  echo "  reproduction: MISMATCH"
  diff <(tr -d '\r' < "$DIR/$FILE") <(tr -d '\r' < "$TMP/regenerated.tsv") | head -20 || true
  exit 1
fi
