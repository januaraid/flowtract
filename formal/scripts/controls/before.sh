#!/usr/bin/env bash
# F0 controls, BEFORE the fix: the same attacks against the F0 tooling of commit f880af2
# (reviewed as d78f2b4..f880af2). Each case is expected to be ACCEPTED by the old tooling
# (that is the defect reported by F0-RV-01..07). Runs in a scratch copy of that commit.
# Usage: bash formal/scripts/controls/before.sh [tmpdir]
set -uo pipefail
cd "$(dirname "$0")/../.."
FORMAL="$(pwd)"
export PATH="$HOME/.elan/bin:$PATH"
REPO="$(git rev-parse --show-toplevel)"
source "$FORMAL/scripts/lib/scratch.sh"
scratch_tmp "${1:-}" "${TMPDIR:-/tmp}/flowtract-before"
scratch_claim "$SCRATCH_DIR" "$SCRATCH_HOW" || exit 2; TMP="$SCRATCH_DIR"
OLD=f880af2e7eafa750b32028a7c8c36f780a5d3225
B="$TMP/b"; BF="$B/formal"; OUT="$TMP/out.txt"
N=0; FAILS=0
rm -rf "$B"; mkdir -p "$B"
git -C "$REPO" archive "$OLD" formal | tar -x -C "$B"
[ -d .lake ] && cp -r .lake "$BF/.lake"
build() { (cd "$BF" && lake build Flowtract FlowtractTools > "$TMP/build.txt" 2>&1) || { echo "BUILD FAILED"; tail -30 "$TMP/build.txt"; exit 2; }; }
pc() { (cd "$BF" && lake env lean scripts/PropertyCheck.lean) > "$OUT" 2>&1; echo $?; }
oc() { (cd "$BF" && lake env lean scripts/ObligationCheck.lean) > "$OUT" 2>&1; echo $?; }
check() { # id wantExit pattern description gotExit
  N=$((N+1))
  if [ "$5" = "$2" ] && grep -qE -- "$3" "$OUT"; then echo "ACCEPTED-BEFORE $1 (exit $5): $4"
  else echo "UNEXPECTED $1 (exit $5, want $2, pattern '$3'): $4"; tail -6 "$OUT" | sed 's/^/    /'; FAILS=$((FAILS+1)); fi
}
build
BL="$BF/baselines"; cp "$BL/v0.6.tsv" "$TMP/v0.6.orig"
g=$(pc); check B00 0 "unchanged 311" "sanity: unmodified tree passes" "$g"

echo "== F0-RV-01 (before)"
head -1 "$TMP/v0.6.orig" > "$BL/v0.6.tsv"; g=$(pc)
check B01a 0 "unchanged 0, changed-with-record 0, new 321, violations 0" "empty baseline accepted" "$g"
sed '5d' "$TMP/v0.6.orig" > "$BL/v0.6.tsv"; g=$(pc)
check B01b 0 "unchanged 310, .*violations 0" "row deletion accepted (deleted property reported only as 'new')" "$g"
cp "$TMP/v0.6.orig" "$BL/v0.6.tsv"
(cd "$BF" && lake env lean scripts/PropertyBaseline.lean) | sed '5d' > "$BL/v9-unreviewed.tsv"; echo "v9-unreviewed.tsv" > "$BL/ACTIVE"; g=$(pc)
check B01c 0 "baseline v9-unreviewed.tsv: unchanged 320, .*violations 0" "unapproved baseline replacement via ACTIVE accepted" "$g"
echo "v0.6.tsv" > "$BL/ACTIVE"; rm "$BL/v9-unreviewed.tsv"

echo "== F0-RV-02/03 (before)"
cp "$BF/Flowtract/Verdict.lean" "$TMP/Verdict.bak"
sed -i 's/^theorem search_failure_unknown : classify .timeout = .unknown ∧ classify .exhausted = .unknown :=$/theorem search_failure_unknown : classify .timeout = .unknown := rfl\ntheorem search_failure_unknown_old_proof : classify .timeout = .unknown ∧ classify .exhausted = .unknown :=/' "$BF/Flowtract/Verdict.lean"
printf 'import Flowtract.Regression.V05\ntheorem Flowtract.bogus : Flowtract.V05.classify .timeout = .unknown := rfl\n' > "$BF/Flowtract/Bogus.lean"
echo 'import Flowtract.Bogus' >> "$BF/Flowtract.lean"; build
printf 'Flowtract.search_failure_unknown\tbridged\tFlowtract.bogus\tweakened\n' >> "$BL/changes.tsv"; g=$(pc)
check B02 0 "changed-with-record 1, .*violations 0" "weakened property 'bridged' by an unrelated theorem that mentions V05" "$g"
head -1 "$BL/changes.tsv" > "$TMP/c"; mv "$TMP/c" "$BL/changes.tsv"
printf 'Flowtract.search_failure_unknown\tretired\tx\tweakened\n' >> "$BL/changes.tsv"; g=$(pc)
check B03 0 "changed-with-record 1, .*violations 0" "retirement with the arbitrary approval string 'x'" "$g"
head -1 "$BL/changes.tsv" > "$TMP/c"; mv "$TMP/c" "$BL/changes.tsv"
cp "$TMP/Verdict.bak" "$BF/Flowtract/Verdict.lean"; rm "$BF/Flowtract/Bogus.lean"; sed -i '/Flowtract.Bogus/d' "$BF/Flowtract.lean"

echo "== F0-RV-04 (before)"
head -2 "$TMP/v0.6.orig" | tail -1 | cut -f2 > "$OUT"; echo "statement digest length $(tr -d '\n' < "$OUT" | wc -c) hex chars (FNV-1a 64-bit)" >> "$OUT"
check B04 0 "length 16 hex chars" "fingerprints were 64-bit FNV-1a (non-cryptographic)" 0

echo "== F0-RV-05 (before)"
printf 'namespace Flowtract\ndef newDecision (b : Bool) : Bool := !b\nend Flowtract\n' > "$BF/Flowtract/NewProductDecision.lean"
echo 'import Flowtract.NewProductDecision' >> "$BF/Flowtract.lean"; build
g=$(oc); check B05 0 "unregistered 0" "new computable definition without obligation is not detected" "$g"
rm "$BF/Flowtract/NewProductDecision.lean"; sed -i '/NewProductDecision/d' "$BF/Flowtract.lean"

echo "== F0-RV-06/07 (before)"
build; oc >/dev/null; FP="$(awk -F'\t' '$1=="OBL-GATE-001"{print $5}' "$OUT")"
sed -i "s|^def evidence : List Evidence := \[\]|def evidence : List Evidence := [⟨\"OBL-GATE-001\", .formalProof, \"$FP\", \"no-proof-artifact\"⟩]|" "$BF/Flowtract/Obligations.lean"; build
g=$(oc); check B06 0 "OBL-GATE-001.*proved" "self-declared formal proof without any proof artifact counts as proved" "$g"
printf 'import Flowtract\n#print Flowtract.Obligations.Evidence\n' > "$TMP/ev.lean"; (cd "$BF" && lake env lean "$TMP/ev.lean") > "$OUT" 2>&1
grep -qE "rust|translation|tool" "$OUT"; r=$?
check B07 0 "refFingerprint" "evidence binds only the reference fingerprint (no Rust source, translation or tool fields: grep exit $r)" "$([ $r = 1 ] && echo 0 || echo 1)"
echo "== before: $N cases, $FAILS unexpected"
[ "$FAILS" = 0 ]
