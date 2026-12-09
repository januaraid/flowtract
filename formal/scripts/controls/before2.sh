#!/usr/bin/env bash
# F0 controls, BEFORE the second fix: the F0-RV-08..12 attacks against the tooling of commit
# 8a6743e (reviewed in the second F0 review). Each case is expected to be ACCEPTED by that
# tooling (the defects reported by F0-RV-08..12). Runs in a scratch copy of that commit;
# approvals written here are scratch fixtures.
# Usage: bash formal/scripts/controls/before2.sh [tmpdir]
set -uo pipefail
cd "$(dirname "$0")/../.."
FORMAL="$(pwd)"
export PATH="$HOME/.elan/bin:$PATH"
REPO="$(git rev-parse --show-toplevel)"
source "$FORMAL/scripts/lib/scratch.sh"
scratch_tmp "${1:-}" "${TMPDIR:-/tmp}/flowtract-before2"
scratch_claim "$SCRATCH_DIR" "$SCRATCH_HOW" || exit 2; TMP="$SCRATCH_DIR"
OLD=8a6743eff4e336491d28fac59630e7f65177c9b9
mp() { if command -v cygpath >/dev/null 2>&1; then cygpath -m "$1"; else echo "$1"; fi; }
B="$TMP/b"; BF="$B/formal"; OUT="$TMP/out.txt"; FX="$FORMAL/scripts/controls/fixtures"; TR="$FORMAL/scripts/controls/translated"
N=0; FAILS=0
rm -rf "$B"; mkdir -p "$B"
git -C "$REPO" archive "$OLD" formal | tar -x -C "$B"
[ -d .lake ] && cp -r .lake "$BF/.lake"
mkdir -p "$B/rust"
build() { (cd "$BF" && lake build Flowtract FlowtractTools > "$TMP/build.txt" 2>&1) || { echo "BUILD FAILED"; tail -30 "$TMP/build.txt"; exit 2; }; }
pc() { (cd "$BF" && FLOWTRACT_BASELINES="$(mp "$1")" lake env lean scripts/PropertyCheck.lean) > "$OUT" 2>&1; echo $?; }
oc() { (cd "$BF" && FLOWTRACT_REPO="$(mp "$B")" FLOWTRACT_EVIDENCE="$(mp "$TMP/evidence.tsv")" FLOWTRACT_TOOLS="$(mp "$TMP/tools.tsv")" lake env lean "${1:-scripts/ObligationCheck.lean}") > "$OUT" 2>&1; echo $?; }
sha() { tr -d '\r' < "$1" | sha256sum | cut -d' ' -f1; }
approve() { local d="$1" k="$2" i=0
  for g in $(grep -oE "subject sha256 [0-9a-f]{64}" "$OUT" | awk '{print $NF}' | sort -u); do
    i=$((i+1)); printf 'A-%s-%s\towner\t2026-12-09\t%s\t%s\tscratch\n' "$k" "$i$RANDOM" "$k" "$g" >> "$d/approvals.tsv"; done; }
check() { # id wantExit pattern description gotExit
  N=$((N+1))
  if [ "$5" = "$2" ] && grep -qE -- "$3" "$OUT"; then echo "ACCEPTED-BEFORE $1 (exit $5): $4"
  else echo "UNEXPECTED $1 (exit $5, want $2, pattern '$3'): $4"; grep -E "error|FAIL" "$OUT" | head -6 | sed 's/^/    /'; FAILS=$((FAILS+1)); fi
}
build
BL="$BF/baselines"
HDR="$(head -1 "$BL/v0.6.tsv")"
TOOLCHAIN="$(sed -E 's/.*; (lean [^;]*); manifest.*/\1/' <<<"$HDR")"; MANIFEST="$(sed -E 's/.*; manifest ([0-9a-f]{64});.*/\1/' <<<"$HDR")"
reg_line() { printf '%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\tFlowtract.V06\n' "$1" "$2" "$(sha "$4/$2")" "$(grep -vc '^#' "$4/$2")" 0000000000000000000000000000000000000000 "$TOOLCHAIN" "$MANIFEST" "$3"; }

echo "== F0-RV-12 (before)"
g=$(pc "$BL"); check B12 0 "approval PENDING" "PENDING genesis passes the only check there is (exit 0); no approval gate exists" "$g"
[ -f "$BF/scripts/gate.sh" ] && { echo "UNEXPECTED: gate.sh exists"; FAILS=$((FAILS+1)); }

echo "== F0-RV-08 (before)"
D="$TMP/bl8"; rm -rf "$D"; cp -r "$BL" "$D"
pc "$D" >/dev/null; approve "$D" baseline
sed '5d' "$D/v0.6.tsv" > "$D/t2.tsv"; reg_line t2 t2.tsv v0.6 "$D" >> "$D/registry.tsv"
pc "$D" >/dev/null; approve "$D" baseline; g=$(pc "$D")
check B08 0 "baseline t2 .*approved .*violations 0" "approved successor baseline silently drops a v0.6 property" "$g"

echo "== F0-RV-09 (before)"
sed -i 's/  (`Flowtract.Regression, .regression),/  (`Flowtract.Regression, .regression),\n  (`Flowtract.ControlFixture, .example), (`Flowtract.ControlFixtureV06, .regression),\n  (`Flowtract.ControlFixtureBridge, .example),/' "$BF/Flowtract/Obligations.lean"
fixture() { # v brfile
  cp "$FX/CF_$1.lean" "$BF/Flowtract/ControlFixture.lean"
  sed -i '/ControlFixture/d' "$BF/Flowtract.lean"; echo 'import Flowtract.ControlFixture' >> "$BF/Flowtract.lean"
  rm -f "$BF/Flowtract/ControlFixtureV06.lean" "$BF/Flowtract/ControlFixtureBridge.lean"
  if [ -n "${2:-}" ]; then
    { echo 'import Flowtract.ControlFixture'; cat "$FX/CF_V06.lean"; } > "$BF/Flowtract/ControlFixtureV06.lean"
    { echo 'import Flowtract.ControlFixtureV06'; cat "$FX/$2"; } > "$BF/Flowtract/ControlFixtureBridge.lean"
    printf 'import Flowtract.ControlFixtureV06\nimport Flowtract.ControlFixtureBridge\n' >> "$BF/Flowtract.lean"
  fi
  build
}
fixture v1
D0="$TMP/blf"; rm -rf "$D0"; mkdir -p "$D0"; head -2 "$BL/registry.tsv" > "$D0/registry.tsv"; head -3 "$BL/approvals.tsv" > "$D0/approvals.tsv"; head -2 "$BL/changes.tsv" > "$D0/changes.tsv"
(cd "$BF" && lake env lean scripts/PropertyBaseline.lean) > "$D0/t1.tsv"; reg_line t1 t1.tsv - "$D0" >> "$D0/registry.tsv"; pc "$D0" >/dev/null; approve "$D0" baseline
P="Flowtract.Bridges.CF1"; V="Flowtract.V06.CF"
R2="R2	bridged	t1	Flowtract.CF.timeout_unknown	Flowtract.CF.timeout_unknown	$V.timeout_unknown	$P.bridge_timeout	embed:$V.Obs=$P.embedObs;inj:$V.Obs=$P.embedObs_inj;agree:$V.judge=$P.agree_judge;agree:$V.Obs.timeout=$P.agree_timeout	Obs gains cancelled	fixture"
fixture v2w CF_Bridge_w.lean
D="$TMP/bl9a"; rm -rf "$D"; cp -r "$D0" "$D"
printf '%s\n%s\n' "R1	bridged	t1	Flowtract.CF.judge_sound	Flowtract.CF.judge_sound	$V.judge_sound	$P.bridge_judge_sound_old	embed:$V.Obs=$P.embedObs;inj:$V.Obs=$P.embedObs_inj;agree:$V.judge=$P.agree_judge;agree:$V.Valid=$P.agree_ValidOld;replace:$V.Valid=$P.ValidOld	Valid weakened to True	fixture" "$R2" >> "$D/changes.tsv"
pc "$D" >/dev/null; approve "$D" change; g=$(pc "$D")
check B09a 0 "bridged 2, retired 0.*violations 0" "Valid weakened to True, hidden by the stand-in ValidOld (all individual proofs hold)" "$g"
fixture v2 CF_Bridge.lean
D="$TMP/bl9b"; rm -rf "$D"; cp -r "$D0" "$D"
printf '%s\n%s\n' "R1	bridged	t1	Flowtract.CF.judge_sound	Flowtract.CF.judge_sound	$V.judge_sound	$P.bridge_judge_sound	embed:$V.Obs=$P.embedObs2;inj:$V.Obs=$P.embedObs2_inj;agree:$V.judge=$P.agree_judge2;agree:$V.Valid=$P.agree_Valid2	Obs gains cancelled	fixture" "$R2" >> "$D/changes.tsv"
pc "$D" >/dev/null; approve "$D" change; g=$(pc "$D")
check B09b 0 "bridged 2, retired 0.*violations 0" "two records identify the old fragment with different embeddings" "$g"
fixture v1

echo "== F0-RV-10 (before)"
printf 'lean\t4.36.0\nrustc\t1.99.1\ncharon\t-\naeneas\t-\n' > "$TMP/tools.tsv"; head -2 "$BF/obligations/evidence.tsv" > "$TMP/evidence.tsv"
cp "$BF/Flowtract/Obligations.lean" "$TMP/Obl.bak"
sed -i '/"OBL-REQ-001"/,+1d; /^def REQ_001 /d' "$BF/Flowtract/Obligations.lean"; build
g=$(oc); check B10a 0 "unregistered 0.*violations 0" "removing the obligation of requirementsOk is hidden by dependency coverage" "$g"
cp "$TMP/Obl.bak" "$BF/Flowtract/Obligations.lean"
cp "$BF/Flowtract/Sql/Lowering.lean" "$TMP/Low.bak"
sed -i 's/^  | .ok a => some a$/  | .ok a => (fun x => x) (some a)/' "$BF/Flowtract/Sql/Lowering.lean"; build
g=$(oc); check B10b 0 "unregistered 0.*violations 0" "exemption of toOpt stays valid after the definition changed" "$g"
cp "$TMP/Low.bak" "$BF/Flowtract/Sql/Lowering.lean"; build

echo "== F0-RV-11 (before)"
mkdir -p "$BF/Translated"; cp "$TR/Classify.lean" "$TR/Other.lean" "$BF/Translated/"; cp "$TR/Translated.lean" "$BF/"
printf '\n[[lean_lib]]\nname = "Translated"\n' >> "$BF/lakefile.toml"
(cd "$BF" && lake build Translated > "$TMP/build.txt" 2>&1) || { echo "BUILD FAILED"; tail -20 "$TMP/build.txt"; exit 2; }
{ echo 'import Translated'; cat "$BF/scripts/ObligationCheck.lean"; } > "$BF/scripts/ObligationCheckT.lean"
printf 'lean\t4.36.0\nrustc\t1.99.1\ncharon\ttest-rev\naeneas\ttest-rev\n' > "$TMP/tools.tsv"
TOOLS="lean=4.36.0,rustc=1.99.1,charon=test-rev,aeneas=test-rev"
TRANS="formal/Translated/Classify.lean=$(sha "$BF/Translated/Classify.lean")"
ev() { # srcs -> evidence line with recorded = current
  head -2 "$BF/obligations/evidence.tsv" > "$TMP/evidence.tsv"
  printf 'OBL-VERDICT-001\tformalProof\tTranslated.Classify.implClassify_ok\tTranslated.Classify.implClassify\t%s\t%s\t%s\tx\tx\tx\n' "$1" "$TRANS" "$TOOLS" >> "$TMP/evidence.tsv"
  oc scripts/ObligationCheckT.lean >/dev/null; local cb; cb="$(grep -m1 '^current-binding' "$OUT")"
  head -2 "$BF/obligations/evidence.tsv" > "$TMP/evidence.tsv"
  printf 'OBL-VERDICT-001\tformalProof\tTranslated.Classify.implClassify_ok\tTranslated.Classify.implClassify\t%s\t%s\t%s\t%s\t%s\t%s\n' "$1" "$TRANS" "$TOOLS" "$(cut -f3 <<<"$cb")" "$(cut -f4 <<<"$cb")" "$(cut -f5 <<<"$cb")" >> "$TMP/evidence.tsv"; }
ev "rust/ghost.rs=missing"; g=$(oc scripts/ObligationCheckT.lean)
check B11a 0 "OBL-VERDICT-001.*Status.proved" "evidence naming a nonexistent Rust file recorded as 'missing' counts as proved" "$g"
printf 'charon\tother\n' >> "$TMP/tools.tsv"; g=$(oc scripts/ObligationCheckT.lean)
check B11b 0 "violations 0" "duplicate tool pin is not rejected (no error; exit 0)" "$g"
grep -q "PRODUCT CORRECTNESS" "$OUT" && { echo "UNEXPECTED: product line exists"; FAILS=$((FAILS+1)); }
echo "== before2: $N cases, $FAILS unexpected"
[ "$FAILS" = 0 ]
