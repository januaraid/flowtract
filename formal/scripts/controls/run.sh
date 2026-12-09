#!/usr/bin/env bash
# F0 controls (F0-RV-01..07): normal cases (P*) and rejection cases (N*) against the
# CURRENT tooling, run in a scratch copy of formal/ (the repository is not modified).
# Each case states the expected exit code and an expected output pattern.
# Usage: bash formal/scripts/controls/run.sh [tmpdir]
set -uo pipefail
cd "$(dirname "$0")/../.."
FORMAL="$(pwd)"
export PATH="$HOME/.elan/bin:$PATH"
REPO="$(git rev-parse --show-toplevel)"
TMP="${1:-${TMPDIR:-/tmp}/flowtract-controls}"
mp() { if command -v cygpath >/dev/null 2>&1; then cygpath -m "$1"; else echo "$1"; fi; }
W="$TMP/w"; WF="$W/formal"; FX="$FORMAL/scripts/controls/fixtures"; TR="$FORMAL/scripts/controls/translated"
OUT="$TMP/out.txt"
FAILS=0; N=0
rm -rf "$W"; mkdir -p "$W"
cp -r "$FORMAL" "$WF"
mkdir -p "$W/rust" "$W/reports"

log() { echo "$@"; }
check() { # id wantExit pattern description gotExit
  N=$((N+1))
  if [ "$5" = "$2" ] && grep -qE -- "$3" "$OUT"; then
    log "PASS $1 (exit $5): $4"
  else
    log "FAIL $1 (exit $5, want $2, pattern '$3'): $4"; tail -8 "$OUT" | sed 's/^/    /'
    FAILS=$((FAILS+1))
  fi
}
build() { (cd "$WF" && lake build Flowtract FlowtractTools > "$TMP/build.txt" 2>&1) || { echo "BUILD FAILED"; tail -30 "$TMP/build.txt"; exit 2; }; }
pc() { (cd "$WF" && FLOWTRACT_BASELINES="$(mp "$1")" lake env lean scripts/PropertyCheck.lean) > "$OUT" 2>&1; echo $?; }
sha() { tr -d '\r' < "$1" | sha256sum | cut -d' ' -f1; }
approve_pending() { # dir kind -> approve every printed pending subject of that kind as owner
  local d="$1" k="$2" i=0
  for g in $(grep -oE "(subject sha256|bootstrap; subject sha256) [0-9a-f]{64}" "$OUT" | awk '{print $NF}' | sort -u); do
    i=$((i+1)); printf 'A-%s-%s\towner\t2026-12-09\t%s\t%s\tcontrol fixture (scratch)\n' "$k" "$i$RANDOM" "$k" "$g" >> "$d/approvals.tsv"
  done
}

# ---------- scratch-only setup: fixture module, exemptions for fixture modules ----------
fixture() { # v1|v2|v2w|v1r [frozen: V06|V06u|-] [bridge: B|Bw|-]
  local v="$1" fz="${2:--}" br="${3:--}"
  case "$v" in
    v1r) grep -v '^theorem timeout_unknown' "$FX/CF_v1.lean" > "$WF/Flowtract/ControlFixture.lean" ;;
    *) cp "$FX/CF_$v.lean" "$WF/Flowtract/ControlFixture.lean" ;;
  esac
  rm -f "$WF/Flowtract/ControlFixtureV06.lean" "$WF/Flowtract/ControlFixtureBridge.lean"
  sed -i '/ControlFixture/d' "$WF/Flowtract.lean"
  echo 'import Flowtract.ControlFixture' >> "$WF/Flowtract.lean"
  if [ "$fz" != "-" ]; then
    local src="$FX/CF_V06.lean"; [ "$fz" = "V06u" ] && src="$FX/CF_V06_unfaithful.lean"
    { echo 'import Flowtract.ControlFixture'; cat "$src"; } > "$WF/Flowtract/ControlFixtureV06.lean"
    echo 'import Flowtract.ControlFixtureV06' >> "$WF/Flowtract.lean"
  fi
  if [ "$br" != "-" ]; then
    local bsrc="$FX/CF_Bridge.lean"; [ "$br" = "Bw" ] && bsrc="$FX/CF_Bridge_w.lean"
    { echo 'import Flowtract.ControlFixtureV06'; cat "$bsrc"; } > "$WF/Flowtract/ControlFixtureBridge.lean"
    echo 'import Flowtract.ControlFixtureBridge' >> "$WF/Flowtract.lean"
  fi
  build
}
sed -i 's/  (`Flowtract.Regression, .regression),/  (`Flowtract.Regression, .regression),\n  (`Flowtract.ControlFixture, .example), (`Flowtract.ControlFixtureV06, .regression),\n  (`Flowtract.ControlFixtureBridge, .example),/' "$WF/Flowtract/Obligations.lean"
fixture v1

# ---------- baseline t1 of the scratch tree (fixture v1) ----------
B0="$TMP/bl0"; rm -rf "$B0"; mkdir -p "$B0"
(cd "$WF" && lake env lean scripts/PropertyBaseline.lean) > "$B0/t1.tsv"
HDR="$(head -1 "$B0/t1.tsv")"
TOOLCHAIN="$(sed -E 's/.*; (lean [^;]*); manifest.*/\1/' <<<"$HDR")"
MANIFEST="$(sed -E 's/.*; manifest ([0-9a-f]{64});.*/\1/' <<<"$HDR")"
reg_line() { # id file supersedes
  printf '%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\tFlowtract.V06\n' "$1" "$2" "$(sha "$(dirname "$4")/$2")" "$(grep -vc '^#' "$(dirname "$4")/$2")" \
    0000000000000000000000000000000000000000 "$TOOLCHAIN" "$MANIFEST" "$3"
}
head -2 "$FORMAL/baselines/registry.tsv" > "$B0/registry.tsv"; reg_line t1 t1.tsv - "$B0/registry.tsv" >> "$B0/registry.tsv"
head -3 "$FORMAL/baselines/approvals.tsv" > "$B0/approvals.tsv"
cp "$FORMAL/baselines/changes.tsv" "$B0/changes.tsv"
newbl() { rm -rf "$TMP/bl-$1"; cp -r "$B0" "$TMP/bl-$1"; echo "$TMP/bl-$1"; }

echo "== F0-RV-01 baseline authenticity and completeness"
D=$(newbl p01); g=$(pc "$D"); check P01a 0 "approval PENDING \(bootstrap" "unapproved genesis is reported PENDING, never approved" "$g"
approve_pending "$D" baseline; g=$(pc "$D"); check P01b 0 "approval approved A-baseline" "owner approval of the printed subject digest" "$g"
cp "$D/approvals.tsv" "$B0/approvals.tsv"   # from here on an approved baseline exists (no bootstrap)
D=$(newbl n01a); head -1 "$D/t1.tsv" > "$D/x"; mv "$D/x" "$D/t1.tsv"; g=$(pc "$D")
check N01a 1 "file digest .* != registered" "empty baseline file (header only)" "$g"
D=$(newbl n01b); head -1 "$D/t1.tsv" > "$D/x"; mv "$D/x" "$D/t1.tsv"; head -2 "$D/registry.tsv" > "$D/r"; reg_line t1 t1.tsv - "$D/r" >> "$D/r"; mv "$D/r" "$D/registry.tsv"; g=$(pc "$D")
check N01b 1 "registered with zero entries|no entries" "empty baseline with a matching rewritten registry entry" "$g"
D=$(newbl n01c); sed -i '5d' "$D/t1.tsv"; g=$(pc "$D")
check N01c 1 "file digest .* != registered" "one row deleted" "$g"
D=$(newbl n01d); sed -i '5d' "$D/t1.tsv"; head -2 "$D/registry.tsv" > "$D/r"; reg_line t1 t1.tsv - "$D/r" >> "$D/r"; mv "$D/r" "$D/registry.tsv"; g=$(pc "$D")
check N01d 1 "baseline t1: not approved" "row deleted and registry digest/count updated consistently" "$g"
D=$(newbl n01e); cp "$D/t1.tsv" "$D/t2.tsv"; sed -i '5d' "$D/t2.tsv"; reg_line t2 t2.tsv t1 "$D/registry.tsv" >> "$D/registry.tsv"; g=$(pc "$D")
check N01e 1 "baseline t2: not approved" "unapproved replacement (new chain head without approval)" "$g"
D=$(newbl p01e); cp "$D/t1.tsv" "$D/t2.tsv"; reg_line t2 t2.tsv t1 "$D/registry.tsv" >> "$D/registry.tsv"; pc "$D" >/dev/null; approve_pending "$D" baseline; g=$(pc "$D")
check P01e 0 "baseline t2 .*approval approved" "approved replacement becomes the active baseline" "$g"
D=$(newbl n01f); cp "$D/t1.tsv" "$D/t2.tsv"; cp "$D/t1.tsv" "$D/t3.tsv"; reg_line t2 t2.tsv t1 "$D/registry.tsv" >> "$D/registry.tsv"; reg_line t3 t3.tsv t1 "$D/registry.tsv" >> "$D/registry.tsv"; g=$(pc "$D")
check N01f 1 "superseded twice" "fork of the baseline chain" "$g"
D=$(newbl n01g); sed -i '1s/lean 4.36.0/lean 4.35.0/' "$D/t1.tsv"; g=$(pc "$D")
check N01g 1 "header does not match registry|file digest" "header (toolchain) tampered" "$g"
D=$(newbl n01h); printf 'A-X\towner\t2026-12-09\tbaseline\t%s\tself-declared\n' "$(printf x | sha256sum | cut -d' ' -f1)" >> "$D/approvals.tsv"; g=$(pc "$D")
check N01h 1 "approves no subject" "orphan approval line" "$g"
D=$(newbl n01i); cp "$D/t1.tsv" "$D/t2.tsv"; reg_line t2 t2.tsv t1 "$D/registry.tsv" >> "$D/registry.tsv"; pc "$D" >/dev/null; approve_pending "$D" baseline; sed -i '$s/\towner\t/\tai-agent\t/' "$D/approvals.tsv"; g=$(pc "$D")
check N01i 1 "has no approval role" "approval by a principal without the owner role" "$g"
D=$(newbl n01j); printf 'A-Y\towner\t2026-12-09\tbaseline\t%s\t-\n' "$(tail -1 "$D/approvals.tsv" | cut -f5)" >> "$D/approvals.tsv"; g=$(pc "$D")
check N01j 1 "duplicate subject digest|missing external reference" "duplicated approval without external reference" "$g"

echo "== F0-RV-01 source-commit reproduction (real repository, commit 8529857)"
RB="$TMP/repro-bl"; rm -rf "$RB"; mkdir -p "$RB"; cp "$FORMAL/baselines/"*.tsv "$RB/"
(cd "$FORMAL" && bash scripts/BaselineReproduce.sh v0.6 "$TMP/repro" "$(mp "$RB")") > "$OUT" 2>&1; g=$?
check P01r 0 "reproduction: OK" "registered v0.6 reproduces from its source commit" "$g"
sed -i '7s/\t[0-9a-f]\{64\}\t/\t0000000000000000000000000000000000000000000000000000000000000000\t/' "$RB/v0.6.tsv"
awk -F'\t' -v OFS='\t' -v s="$(sha "$RB/v0.6.tsv")" '/^#/ {print; next} {$3=s; print}' "$RB/registry.tsv" > "$RB/r" && mv "$RB/r" "$RB/registry.tsv"
(cd "$FORMAL" && bash scripts/BaselineReproduce.sh v0.6 "$TMP/repro" "$(mp "$RB")") > "$OUT" 2>&1; g=$?
check N01r 1 "reproduction: MISMATCH" "tampered statement digest with consistently updated registry digest" "$g"

echo "== F0-RV-01/03 ledger history is append-only (temporary git repository)"
GR="$TMP/gitledger"; rm -rf "$GR"; mkdir -p "$GR/formal/baselines" "$GR/formal/obligations" "$GR/formal/scripts"
cp "$FORMAL/scripts/LedgerHistory.sh" "$GR/formal/scripts/"
( cd "$GR" && git init -q && git config user.email c@example.invalid && git config user.name control &&
  printf '# h\nv1\ta\n' > formal/baselines/registry.tsv && git add -A && git commit -qm 1 &&
  printf '# h\nv1\ta\nv2\tb\n' > formal/baselines/registry.tsv && git commit -qam 2 )
(bash "$GR/formal/scripts/LedgerHistory.sh" "$GR") > "$OUT" 2>&1; g=$?
check P01l 0 "registry.tsv: 2 commits checked, append-only" "appending lines is accepted" "$g"
( cd "$GR" && printf '# h\nv1\tCHANGED\nv2\tb\n' > formal/baselines/registry.tsv && git commit -qam 3 )
(bash "$GR/formal/scripts/LedgerHistory.sh" "$GR") > "$OUT" 2>&1; g=$?
check N01l 1 "rewritten in commit" "rewriting an approved line in history" "$g"
( cd "$GR" && git reset -q --hard HEAD~1 && printf '# h\nv2\tb\n' > formal/baselines/registry.tsv )
(bash "$GR/formal/scripts/LedgerHistory.sh" "$GR") > "$OUT" 2>&1; g=$?
check N01m 1 "modified in the working tree" "deleting a line in the working tree" "$g"

echo "== F0-RV-02/03 typed bridges and bound approvals (fixture v1 -> v2)"
fixture v2 V06 B
R1="R1	bridged	t1	Flowtract.CF.judge_sound	Flowtract.CF.judge_sound	Flowtract.V06.CF.judge_sound	Flowtract.Bridges.CF1.bridge_judge_sound	embed:Flowtract.V06.CF.Obs=Flowtract.Bridges.CF1.embedObs;inj:Flowtract.V06.CF.Obs=Flowtract.Bridges.CF1.embedObs_inj;agree:Flowtract.V06.CF.judge=Flowtract.Bridges.CF1.agree_judge;agree:Flowtract.V06.CF.Valid=Flowtract.Bridges.CF1.agree_Valid	Obs gains cancelled (mapped to unknown)	control fixture"
R2="R2	bridged	t1	Flowtract.CF.timeout_unknown	Flowtract.CF.timeout_unknown	Flowtract.V06.CF.timeout_unknown	Flowtract.Bridges.CF1.bridge_timeout	embed:Flowtract.V06.CF.Obs=Flowtract.Bridges.CF1.embedObs;inj:Flowtract.V06.CF.Obs=Flowtract.Bridges.CF1.embedObs_inj;agree:Flowtract.V06.CF.judge=Flowtract.Bridges.CF1.agree_judge;agree:Flowtract.V06.CF.Obs.timeout=Flowtract.Bridges.CF1.agree_timeout	Obs gains cancelled (mapped to unknown)	control fixture"
D=$(newbl n02x); g=$(pc "$D")
check N02x 1 "CF.judge_sound: changed without record" "changed properties without records are violations" "$g"
D=$(newbl p02); printf '%s\n%s\n' "$R1" "$R2" >> "$D/changes.tsv"; g=$(pc "$D")
check N02p 1 "change R1: not approved" "valid bridges still need the owner's approval of the subject" "$g"
approve_pending "$D" change; g=$(pc "$D"); cp -r "$D" "$TMP/bl-p02-approved"
check P02 0 "bridged 2, retired 0.*violations 0" "typed bridges with embedding, injectivity and agreements are accepted" "$g"
D=$(newbl n02a); printf '%s\n' "$(sed 's/bridge_judge_sound/unrelated/' <<<"$R1")" "$R2" >> "$D/changes.tsv"; pc "$D" >/dev/null; approve_pending "$D" change; g=$(pc "$D")
check N02a 1 "bridge Flowtract.Bridges.CF1.unrelated: type must be" "unrelated theorem that only mentions the frozen version (even if approved)" "$g"
D=$(newbl n02b); printf '%s\n' "$(sed 's/;agree:Flowtract.V06.CF.Valid=Flowtract.Bridges.CF1.agree_Valid//' <<<"$R1")" "$R2" >> "$D/changes.tsv"; pc "$D" >/dev/null; approve_pending "$D" change; g=$(pc "$D")
check N02b 1 "agreement theorems must be declared exactly" "missing agreement for a changed predicate" "$g"
D=$(newbl n02f); printf '%s\n' "$(sed 's/$/X/; s/\tObs gains/;agree:Flowtract.CF.Res.good=Flowtract.Bridges.CF1.agree_judge\tObs gains/' <<<"$R1")" "$R2" >> "$D/changes.tsv"; pc "$D" >/dev/null; approve_pending "$D" change; g=$(pc "$D")
check N02f 1 "agreement theorems must be declared exactly" "extra (irrelevant) map entry" "$g"
D=$(newbl n02e); printf '%s\n' "$(sed 's/\tObs gains/;replace:Flowtract.V06.CF.Valid=Flowtract.Bridges.CF1.ValidAd\tObs gains/' <<<"$R1")" "$R2" >> "$D/changes.tsv"; pc "$D" >/dev/null; approve_pending "$D" change; g=$(pc "$D")
check N02e 1 "adapter Flowtract.Bridges.CF1.ValidAd depends on frozen Flowtract.V06.CF.Valid" "adapter re-using the old semantics" "$g"

echo "== F0-RV-03 approvals bound to target, old/new version, content and reason"
D=$(newbl n03b); cp "$TMP/bl-p02-approved/changes.tsv" "$TMP/bl-p02-approved/approvals.tsv" "$D/"; sed -i 's/Obs gains cancelled (mapped to unknown)\tcontrol fixture$/Obs gains cancelled (mapped to unknown)\tdifferent reason/' "$D/changes.tsv"; g=$(pc "$D")
check N03b 1 "change R1: not approved" "reason edited after approval" "$g"
D=$(newbl n03c); cp "$TMP/bl-p02-approved/changes.tsv" "$D/"; cp "$TMP/bl-p02-approved/approvals.tsv" "$D/"; sed -i '$s/\towner\t/\treviewer-ai\t/' "$D/approvals.tsv"; g=$(pc "$D")
check N03c 1 "has no approval role" "change approved by a principal without the owner role" "$g"
D=$(newbl n03d); printf '%s\n%s\n' "$R1" "$R2" >> "$D/changes.tsv"; pc "$D" >/dev/null; approve_pending "$D" change
sed -i 's/Flowtract.V06.CF.judge_sound\tFlowtract.Bridges.CF1.bridge_judge_sound/Flowtract.V06.CF.judge_sound\tFlowtract.Bridges.CF1.bridge_judge_sound/' "$D/changes.tsv"
sed -i 's/^R2\t/R2b\t/' "$D/changes.tsv"; g=$(pc "$D")
check N03d 1 "change R2b: not approved" "approval of one record does not carry over to a re-labelled record" "$g"
fixture v1r
D=$(newbl n03a); printf 'R3\tretired\tt1\tFlowtract.CF.timeout_unknown\t-\t-\t-\t-\tremoved\tno longer required\n' >> "$D/changes.tsv"
printf 'A-SELF\towner\t2026-12-09\tchange\t%s\tself-declared approval\n' "$(printf 'approved' | sha256sum | cut -d' ' -f1)" >> "$D/approvals.tsv"; g=$(pc "$D")
check N03a 1 "change R3: not approved" "retirement with a self-declared approval line (arbitrary digest)" "$g"
D=$(newbl p03); printf 'R3\tretired\tt1\tFlowtract.CF.timeout_unknown\t-\t-\t-\t-\tremoved\tno longer required\n' >> "$D/changes.tsv"; pc "$D" >/dev/null; approve_pending "$D" change; g=$(pc "$D")
check P03 0 "retired 1.*violations 0" "retirement with the owner's approval of the bound subject" "$g"

echo "== F0-RV-02 weakened predicate and unfaithful frozen copy"
fixture v2w V06 Bw
D=$(newbl n02c); printf '%s\n%s\n' "$(sed 's/agree:Flowtract.V06.CF.Valid=Flowtract.Bridges.CF1.agree_Valid/agree:Flowtract.V06.CF.Valid=Flowtract.Bridges.CF1.agree_Valid_weak/' <<<"$R1")" "$R2" >> "$D/changes.tsv"; pc "$D" >/dev/null; approve_pending "$D" change; g=$(pc "$D")
check N02c 1 "agreement Flowtract.Bridges.CF1.agree_Valid_weak: type must be" "Valid weakened to True: only a one-way 'agreement' exists" "$g"
fixture v2 V06u -
D=$(newbl n02d); printf '%s\n%s\n' "$R1" "$R2" >> "$D/changes.tsv"; pc "$D" >/dev/null; approve_pending "$D" change; g=$(pc "$D")
check N02d 1 "is not faithful to the baseline entry" "frozen copy that differs from the baselined old version" "$g"
fixture v1

echo "== F0-RV-02 the pre-fix attack on a real property: weakened statement + unrelated bridge"
cp "$WF/Flowtract/Verdict.lean" "$TMP/Verdict.bak"
sed -i 's/^theorem search_failure_unknown : classify .timeout = .unknown ∧ classify .exhausted = .unknown :=$/theorem search_failure_unknown : classify .timeout = .unknown := rfl\ntheorem search_failure_unknown_old_proof : classify .timeout = .unknown ∧ classify .exhausted = .unknown :=/' "$WF/Flowtract/Verdict.lean"
printf 'import Flowtract.Regression.V05\ntheorem Flowtract.bogus : Flowtract.V05.classify .timeout = .unknown := rfl\n' > "$WF/Flowtract/Bogus.lean"
echo 'import Flowtract.Bogus' >> "$WF/Flowtract.lean"; build
D=$(newbl n02g); printf 'R9	bridged	t1	Flowtract.search_failure_unknown	Flowtract.search_failure_unknown	Flowtract.V05.search_failure_unknown	Flowtract.bogus	-	weakened	attack\n' >> "$D/changes.tsv"
pc "$D" >/dev/null; approve_pending "$D" change; g=$(pc "$D")
check N02g 1 "change R9: .*(not the frozen copy|bridge Flowtract.bogus: type must be)" "weakened real property with an unrelated bridge mentioning a frozen version (even if approved)" "$g"
cp "$TMP/Verdict.bak" "$WF/Flowtract/Verdict.lean"; rm "$WF/Flowtract/Bogus.lean"; sed -i '/Flowtract.Bogus/d' "$WF/Flowtract.lean"; build

echo "== F0-RV-05 mechanical identification of Rust reference definitions"
oc() { (cd "$WF" && FLOWTRACT_REPO="$(mp "$W")" FLOWTRACT_EVIDENCE="$(mp "$TMP/evidence.tsv")" FLOWTRACT_TOOLS="$(mp "$TMP/tools.tsv")" lake env lean "${1:-scripts/ObligationCheck.lean}") > "$OUT" 2>&1; echo $?; }
head -2 "$FORMAL/obligations/evidence.tsv" > "$TMP/evidence.tsv"; cp "$FORMAL/obligations/tools.tsv" "$TMP/tools.tsv"
g=$(oc); check P05 0 "unregistered 0.*violations 0" "every computable definition is registered, covered or exempted" "$g"
printf 'namespace Flowtract\n/-- a new product decision function without obligation -/\ndef newDecision (b : Bool) : Bool := !b\nend Flowtract\n' > "$WF/Flowtract/NewProductDecision.lean"
echo 'import Flowtract.NewProductDecision' >> "$WF/Flowtract.lean"; build
g=$(oc); check N05a 1 "unregistered computable definition Flowtract.newDecision" "new computable definition without obligation" "$g"
sed -i '/NewProductDecision/d' "$WF/Flowtract.lean"; rm "$WF/Flowtract/NewProductDecision.lean"
cp "$WF/Flowtract/Obligations.lean" "$TMP/Obligations.bak"
sed -i 's/  (``Flowtract.Sql.toOpt, .specificationOnly),/  (``Flowtract.Sql.toOpt, .specificationOnly), (``Flowtract.gate, .example),/' "$WF/Flowtract/Obligations.lean"; build
g=$(oc); check N05b 1 "stale exemption Flowtract.gate: registered or covered" "exemption of a registered reference" "$g"
cp "$TMP/Obligations.bak" "$WF/Flowtract/Obligations.lean"; build

echo "== F0-RV-06/07 formal proof evidence: artifact check and binding"
mkdir -p "$WF/Translated"; cp "$TR/Classify.lean" "$TR/Other.lean" "$WF/Translated/"; cp "$TR/Translated.lean" "$WF/"
printf '\n[[lean_lib]]\nname = "Translated"\n' >> "$WF/lakefile.toml"
(cd "$WF" && lake build Translated > "$TMP/build.txt" 2>&1) || { echo "BUILD FAILED"; tail -30 "$TMP/build.txt"; exit 2; }
{ echo 'import Translated'; cat "$WF/scripts/ObligationCheck.lean"; } > "$WF/scripts/ObligationCheckT.lean"
printf 'pub fn classify() {}\n' > "$W/rust/classify.rs"; printf 'differential test report\n' > "$W/reports/diff.txt"
printf 'lean\t4.36.0\nrustc\t1.99.1\ncharon\ttest-rev\naeneas\ttest-rev\n' > "$TMP/tools.tsv"
TOOLS="lean=4.36.0,rustc=1.99.1,charon=test-rev,aeneas=test-rev"
SRC="rust/classify.rs=$(sha "$W/rust/classify.rs")"; TRANS="formal/Translated/Classify.lean=$(sha "$WF/Translated/Classify.lean")"
evline() { # obl level artifact impl srcs trans -> writes evidence with recorded = current binding
  head -2 "$FORMAL/obligations/evidence.tsv" > "$TMP/evidence.tsv"
  printf '%s\t%s\t%s\t%s\t%s\t%s\t%s\tx\tx\tx\n' "$1" "$2" "$3" "$4" "$5" "$6" "$TOOLS" >> "$TMP/evidence.tsv"
  oc scripts/ObligationCheckT.lean >/dev/null
  local cb; cb="$(grep -m1 '^current-binding' "$OUT")"
  local ref st art; ref="$(cut -f3 <<<"$cb")"; st="$(cut -f4 <<<"$cb")"; art="$(cut -f5 <<<"$cb")"
  local a3="$3"; [ "$2" != "formalProof" ] && a3="$art"
  local afp="$art"; [ "$2" != "formalProof" ] && afp="-"
  head -2 "$FORMAL/obligations/evidence.tsv" > "$TMP/evidence.tsv"
  printf '%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\n' "$1" "$2" "$a3" "$4" "$5" "$6" "$TOOLS" "$ref" "$st" "$afp" >> "$TMP/evidence.tsv"
}
evline OBL-VERDICT-001 formalProof Translated.Classify.implClassify_ok Translated.Classify.implClassify "$SRC" "$TRANS"
cp "$TMP/evidence.tsv" "$TMP/evidence-ok.tsv"
g=$(oc scripts/ObligationCheckT.lean); check P06 0 "OBL-VERDICT-001.*Status.proved" "verified proof of the exact obligation statement, all bindings current" "$g"
evline OBL-VERDICT-001 formalProof Translated.Classify.noSuchTheorem Translated.Classify.implClassify "$SRC" "$TRANS"
g=$(oc scripts/ObligationCheckT.lean); check N06a 1 "proof theorem Translated.Classify.noSuchTheorem not found" "nonexistent proof" "$g"
evline OBL-VERDICT-001 formalProof Translated.Classify.unrelatedProof Translated.Classify.implClassify "$SRC" "$TRANS"
g=$(oc scripts/ObligationCheckT.lean); check N06b 1 "does not have type Flowtract.Obligations.Stmt.VERDICT_001" "unrelated proof (True)" "$g"
evline OBL-VERDICT-001 formalProof Translated.Classify.otherStmt Translated.Classify.implClassify "$SRC" "$TRANS"
g=$(oc scripts/ObligationCheckT.lean); check N06c 1 "does not have type Flowtract.Obligations.Stmt.VERDICT_001" "proof of another obligation's statement" "$g"
evline OBL-VERDICT-001 formalProof Translated.Classify.implBad_ok Translated.Classify.implBad "$SRC" "$TRANS"
g=$(oc scripts/ObligationCheckT.lean); check N06d 1 "depends on the reference Flowtract.classify" "implementation defined as the reference itself" "$g"
evline OBL-VERDICT-001 formalProof Translated.Classify.implClassify_ok Translated.Classify.implClassify "$SRC" "formal/Translated/Other.lean=$(sha "$WF/Translated/Other.lean")"
g=$(oc scripts/ObligationCheckT.lean); check N06e 1 "is not declared in translation module Translated.Other" "implementation not from the recorded translation artifact" "$g"
cp "$TMP/evidence-ok.tsv" "$TMP/evidence.tsv"; sed -i 's/^aeneas\t.*/aeneas\t-/' "$TMP/tools.tsv"
g=$(oc scripts/ObligationCheckT.lean); check N06f 1 "formal proof with unpinned tools" "formal proof while a translation tool is unpinned" "$g"
sed -i 's/^aeneas\t.*/aeneas\ttest-rev/' "$TMP/tools.tsv"
evline OBL-VERDICT-001 differentialTest "reports/diff.txt=$(sha "$W/reports/diff.txt")" - "$SRC" -
g=$(oc scripts/ObligationCheckT.lean); check P06g 0 "OBL-VERDICT-001.*Status.testedOnly" "differential test evidence is recorded as tested only, never proved" "$g"
cp "$TMP/evidence-ok.tsv" "$TMP/evidence.tsv"; printf '// changed\n' >> "$W/rust/classify.rs"
g=$(oc scripts/ObligationCheckT.lean); check N07a 0 "stale=\[rustSources\].*|OBL-VERDICT-001.*Status.stale" "Rust source changed: proof becomes stale" "$g"
grep -q "OBL-VERDICT-001.*Status.stale" "$OUT" || { echo "    (status not stale)"; FAILS=$((FAILS+1)); }
printf 'pub fn classify() {}\n' > "$W/rust/classify.rs"
printf -- '-- comment\n' >> "$WF/Translated/Classify.lean"; (cd "$WF" && lake build Translated >/dev/null 2>&1)
g=$(oc scripts/ObligationCheckT.lean); check N07b 0 "stale=\[.*translation" "translation artifact changed: proof becomes stale" "$g"
grep -q "OBL-VERDICT-001.*Status.stale" "$OUT" || { echo "    (status not stale)"; FAILS=$((FAILS+1)); }
cp "$TR/Classify.lean" "$WF/Translated/"; (cd "$WF" && lake build Translated >/dev/null 2>&1)
sed -i 's/^charon\t.*/charon\ttest-rev-2/' "$TMP/tools.tsv"
g=$(oc scripts/ObligationCheckT.lean); check N07c 0 "stale=\[tools\]" "tool version changed: proof becomes stale" "$g"
grep -q "OBL-VERDICT-001.*Status.stale" "$OUT" || { echo "    (status not stale)"; FAILS=$((FAILS+1)); }
sed -i 's/^charon\t.*/charon\ttest-rev/' "$TMP/tools.tsv"
g=$(oc scripts/ObligationCheckT.lean); check P06h 0 "OBL-VERDICT-001.*Status.proved" "restored artifacts: proved again" "$g"
# reference definition changed (same behaviour, different definition): stale leanRef
sed -i 's/^  | .timeout => .unknown$/  | .timeout => Verdict.unknown/' "$WF/Flowtract/Verdict.lean"
sed -i 's/^  | .exhausted => .unknown$/  | .exhausted => (fun v => v) .unknown/' "$WF/Flowtract/Verdict.lean"
build; (cd "$WF" && lake build Translated >/dev/null 2>&1)
g=$(oc scripts/ObligationCheckT.lean); check N07d 0 "stale=\[leanRef" "reference definition changed: proof becomes stale" "$g"
grep -q "OBL-VERDICT-001.*Status.stale" "$OUT" || { echo "    (status not stale)"; FAILS=$((FAILS+1)); }

echo "== controls: $N cases, $FAILS failed"
[ "$FAILS" = 0 ]
