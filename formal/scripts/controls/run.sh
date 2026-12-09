#!/usr/bin/env bash
# F0 controls (F0-RV-01..12): normal cases (P*) and rejection cases (N*) against the
# CURRENT tooling, run in a scratch copy of formal/ (the repository is not modified).
# Each case states the expected exit code and an expected output pattern.
# Approvals written here are scratch fixtures standing in for the owner; they are never
# written to the repository ledgers.
# Usage: bash formal/scripts/controls/run.sh [tmpdir]
set -uo pipefail
cd "$(dirname "$0")/../.."
FORMAL="$(pwd)"
export PATH="$HOME/.elan/bin:$PATH"
source "$FORMAL/scripts/lib/ftool.sh"   # native tooling (F0.1 OPT-05); FLOWTRACT_NATIVE=0 interprets
REPO="$(git rev-parse --show-toplevel)"
source "$FORMAL/scripts/lib/scratch.sh"
scratch_tmp "${1:-}" "${TMPDIR:-/tmp}/flowtract-controls"
scratch_claim "$SCRATCH_DIR" "$SCRATCH_HOW" || exit 2; TMP="$SCRATCH_DIR"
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
    log "FAIL $1 (exit $5, want $2, pattern '$3'): $4"; grep -E "error|FAIL|transition|APPROVAL" "$OUT" | head -8 | sed 's/^/    /'
    FAILS=$((FAILS+1))
  fi
}
build() { (cd "$WF" && lake build Flowtract FlowtractRegression FlowtractTools > "$TMP/build.txt" 2>&1) || { echo "BUILD FAILED"; tail -30 "$TMP/build.txt"; exit 2; }; }
pc() { (cd "$WF" && FLOWTRACT_BASELINES="$(mp "$1")" ftool scripts/PropertyCheck.lean) > "$OUT" 2>&1; echo $?; }
sha() { tr -d '\r' < "$1" | sha256sum | cut -d' ' -f1; }
approve_pending() { # dir kind -> approve every printed pending subject of that kind as owner (scratch)
  local d="$1" k="$2" i=0
  for g in $(grep -oE "pending: $k .*subject sha256 [0-9a-f]{64}" "$OUT" | grep -oE "[0-9a-f]{64}" | sort -u); do
    i=$((i+1)); printf 'A-%s-%s\towner\t2026-12-09\t%s\t%s\tcontrol fixture (scratch)\n' "$k" "$i$RANDOM" "$k" "$g" >> "$d/approvals.tsv"
  done
}
fillrec() { # dir -> set columns 11-14 of each live record from the check's computation (author step)
  pc "$1" >/dev/null
  grep -oE "record-current	[^	]+	[^	]+	[^	]+	[^	]*	[^	 ]+" "$OUT" | cut -f2- > "$TMP/rc.tsv"
  awk -F'\t' -v OFS='\t' 'NR==FNR {m[$1]=$2 OFS $3 OFS $4 OFS $5; next}
    /^#/ {print; next} ($1 in m) {print $1,$2,$3,$4,$5,$6,$7,$8,$9,$10,m[$1]; next} {print}' "$TMP/rc.tsv" "$1/changes.tsv" > "$TMP/c" && mv "$TMP/c" "$1/changes.tsv"
}
addrec() { printf '%s\n' "$2" >> "$1/changes.tsv"; }

# ---------- scratch-only fixture switching ----------
fixture() { # v1|v2|v2w|v1r|v2r [frozen: V06|V06u|-] [bridge: B|Bw|-] [ho: HO|-]
  local v="$1" fz="${2:--}" br="${3:--}" ho="${4:--}"
  case "$v" in
    v1r) grep -v '^theorem timeout_unknown' "$FX/CF_v1.lean" > "$WF/Flowtract/ControlFixture.lean" ;;
    v2r) grep -v '^theorem timeout_unknown' "$FX/CF_v2.lean" > "$WF/Flowtract/ControlFixture.lean" ;;
    *) cp "$FX/CF_$v.lean" "$WF/Flowtract/ControlFixture.lean" ;;
  esac
  [ "$ho" = "HO" ] && cat "$FX/CF_HO.lean" >> "$WF/Flowtract/ControlFixture.lean"
  rm -f "$WF/Flowtract/ControlFixtureV06.lean" "$WF/Flowtract/ControlFixtureBridge.lean"
  sed -i '/ControlFixture/d' "$WF/Flowtract.lean"
  echo 'import Flowtract.ControlFixture' >> "$WF/Flowtract.lean"
  if [ "$fz" != "-" ]; then
    local src="$FX/CF_V06.lean"; [ "$fz" = "V06u" ] && src="$FX/CF_V06_unfaithful.lean"
    { echo 'import Flowtract.ControlFixture'; cat "$src"; [ "$ho" = "HO" ] && cat "$FX/CF_HO_V06.lean"; } > "$WF/Flowtract/ControlFixtureV06.lean"
    echo 'import Flowtract.ControlFixtureV06' >> "$WF/Flowtract.lean"
  fi
  if [ "$br" != "-" ]; then
    local bsrc="$FX/CF_Bridge.lean"; [ "$br" = "Bw" ] && bsrc="$FX/CF_Bridge_w.lean"
    { echo 'import Flowtract.ControlFixtureV06'; cat "$bsrc"; } > "$WF/Flowtract/ControlFixtureBridge.lean"
    echo 'import Flowtract.ControlFixtureBridge' >> "$WF/Flowtract.lean"
  fi
  build
}

# ---------- obligation-side scratch ledgers ----------
EX="$TMP/exemptions.tsv"
head -2 "$FORMAL/obligations/evidence.tsv" > "$TMP/evidence.tsv"; cp "$FORMAL/obligations/tools.tsv" "$TMP/tools.tsv"
oc() { # [script] [approvalsDir]
  (cd "$WF" && FLOWTRACT_REPO="$(mp "$W")" FLOWTRACT_EVIDENCE="$(mp "$TMP/evidence.tsv")" FLOWTRACT_TOOLS="$(mp "$TMP/tools.tsv")" \
    FLOWTRACT_EXEMPTIONS="$(mp "$EX")" FLOWTRACT_BASELINES="$(mp "${2:-$B0}")" ftool "${1:-scripts/ObligationCheck.lean}") > "$OUT" 2>&1; echo $?; }
refresh_ex() { # dir -> scratch exemption ledger for the present fixture modules, approved in dir (scratch owner)
  local d="$1"
  cp "$FORMAL/obligations/exemptions.tsv" "$EX"
  for m in ControlFixture ControlFixtureV06 ControlFixtureBridge; do
    [ -f "$WF/Flowtract/$m.lean" ] && printf 'module\tFlowtract.%s\texample\t-\tcontrol fixture module (scratch)\tx\n' "$m" >> "$EX"
  done
  oc scripts/ObligationCheck.lean "$d" >/dev/null
  grep -E "^exemption-current	module	Flowtract.ControlFixture" "$OUT" | cut -f3,4 > "$TMP/exfp.tsv"
  awk -F'\t' -v OFS='\t' 'NR==FNR {m[$1]=$2; next} /^#/ {print; next} ($2 in m) {$6=m[$2]} {print}' "$TMP/exfp.tsv" "$EX" > "$TMP/e" && mv "$TMP/e" "$EX"
  grep -v '	exemption	' "$d/approvals.tsv" > "$TMP/a"; mv "$TMP/a" "$d/approvals.tsv"
  oc scripts/ObligationCheck.lean "$d" >/dev/null; approve_pending "$d" exemption
}
gate() { # dir -> partial approval gate (property + obligation checks) exit code
  (cd "$WF" && FLOWTRACT_BASELINES="$(mp "$1")" FLOWTRACT_REPO="$(mp "$W")" FLOWTRACT_EVIDENCE="$(mp "$TMP/evidence.tsv")" \
    FLOWTRACT_TOOLS="$(mp "$TMP/tools.tsv")" FLOWTRACT_EXEMPTIONS="$(mp "$EX")" FLOWTRACT_GATE_TMP="$(mp "$TMP/gate")" \
    FLOWTRACT_SCRATCH=1 bash scripts/gate.sh approved --ledgers-only) > "$OUT" 2>&1; echo $?; }

fixture v1

# ---------- baseline t1 of the scratch tree (fixture v1) ----------
B0="$TMP/bl0"; rm -rf "$B0"; mkdir -p "$B0"
(cd "$WF" && ftool scripts/PropertyBaseline.lean) > "$B0/t1.tsv"
HDR="$(head -1 "$B0/t1.tsv")"
TOOLCHAIN="$(sed -E 's/.*; (lean [^;]*); manifest.*/\1/' <<<"$HDR")"
MANIFEST="$(sed -E 's/.*; manifest ([0-9a-f]{64});.*/\1/' <<<"$HDR")"
reg_line() { # id file supersedes registryPath
  printf '%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\tFlowtract.V06\n' "$1" "$2" "$(sha "$(dirname "$4")/$2")" "$(grep -vc '^#' "$(dirname "$4")/$2")" \
    0000000000000000000000000000000000000000 "$TOOLCHAIN" "$MANIFEST" "$3"
}
gen() { (cd "$WF" && ftool scripts/PropertyBaseline.lean) > "$1"; }
head -2 "$FORMAL/baselines/registry.tsv" > "$B0/registry.tsv"; reg_line t1 t1.tsv - "$B0/registry.tsv" >> "$B0/registry.tsv"
head -3 "$FORMAL/baselines/approvals.tsv" > "$B0/approvals.tsv"
cp "$FORMAL/baselines/changes.tsv" "$B0/changes.tsv"
newbl() { rm -rf "$TMP/bl-$1"; cp -r "$B0" "$TMP/bl-$1"; echo "$TMP/bl-$1"; }

echo "== F0-RV-01 / RV-12 baseline authenticity, completeness and the approval gate"
refresh_ex "$B0"
D=$(newbl p01); g=$(pc "$D"); check P01a 0 "PENDING\): unchanged .*TECHNICAL: PASS|TECHNICAL: PASS" "unapproved genesis: technical pass, reported PENDING" "$g"
grep -q "APPROVAL: PENDING 1" "$OUT" || { echo "    (approval not pending)"; FAILS=$((FAILS+1)); }
g=$(gate "$D"); check N12a 3 "GATE approved: BLOCKED" "PENDING baseline cannot pass the approved gate (exit 3)" "$g"
(cd "$WF" && FLOWTRACT_BASELINES="$(mp "$D")" FLOWTRACT_REPO="$(mp "$W")" FLOWTRACT_EVIDENCE="$(mp "$TMP/evidence.tsv")" FLOWTRACT_TOOLS="$(mp "$TMP/tools.tsv")" \
  FLOWTRACT_EXEMPTIONS="$(mp "$EX")" FLOWTRACT_GATE_TMP="$(mp "$TMP/gate")" FLOWTRACT_SCRATCH=1 bash scripts/gate.sh technical --ledgers-only) > "$OUT" 2>&1; g=$?
check P12t 0 "GATE technical: PASS" "the same tree passes the technical gate (exit 0)" "$g"
pc "$D" >/dev/null; approve_pending "$D" baseline; g=$(pc "$D"); check P01b 0 "entries, approved\).*" "owner approval of the printed subject digest" "$g"
cp "$D/approvals.tsv" "$B0/approvals.tsv"   # from here on t1 is approved
D=$(newbl p12); g=$(gate "$D"); check P12 0 "GATE approved: PASS" "approved baseline and approved exemptions pass the approved gate (exit 0)" "$g"
D=$(newbl n01a); head -1 "$D/t1.tsv" > "$D/x"; mv "$D/x" "$D/t1.tsv"; g=$(pc "$D")
check N01a 1 "file digest .* != registered" "empty baseline file (header only)" "$g"
g=$(gate "$D"); check N12b 1 "GATE: TECHNICAL FAILURE" "a technical failure is exit 1 of the gate" "$g"
D=$(newbl n01b); head -1 "$D/t1.tsv" > "$D/x"; mv "$D/x" "$D/t1.tsv"; head -2 "$D/registry.tsv" > "$D/r"; reg_line t1 t1.tsv - "$D/r" >> "$D/r"; mv "$D/r" "$D/registry.tsv"; g=$(pc "$D")
check N01b 1 "registered with zero entries|no entries" "empty baseline with a matching rewritten registry entry" "$g"
D=$(newbl n01c); sed -i '5d' "$D/t1.tsv"; g=$(pc "$D")
check N01c 1 "file digest .* != registered" "one row deleted" "$g"
D=$(newbl n01d); sed -i '5d' "$D/t1.tsv"; head -2 "$D/registry.tsv" > "$D/r"; reg_line t1 t1.tsv - "$D/r" >> "$D/r"; mv "$D/r" "$D/registry.tsv"; g=$(pc "$D")
check N01d 1 "approves no subject" "row deleted and registry digest/count updated consistently" "$g"
D=$(newbl n01e); cp "$D/t1.tsv" "$D/t2.tsv"; sed -i '5d' "$D/t2.tsv"; reg_line t2 t2.tsv t1 "$D/registry.tsv" >> "$D/registry.tsv"; g=$(pc "$D")
check N01e 1 "lost without an approved record|does not describe the current tree" "unapproved replacement that drops a property" "$g"
D=$(newbl p01e); cp "$D/t1.tsv" "$D/t2.tsv"; reg_line t2 t2.tsv t1 "$D/registry.tsv" >> "$D/registry.tsv"; pc "$D" >/dev/null; approve_pending "$D" baseline; g=$(pc "$D")
check P01e 0 "baseline t2 .*approved\)" "approved replacement becomes the live baseline" "$g"
D=$(newbl n01f); cp "$D/t1.tsv" "$D/t2.tsv"; cp "$D/t1.tsv" "$D/t3.tsv"; reg_line t2 t2.tsv t1 "$D/registry.tsv" >> "$D/registry.tsv"; reg_line t3 t3.tsv t1 "$D/registry.tsv" >> "$D/registry.tsv"; g=$(pc "$D")
check N01f 1 "superseded twice" "fork of the baseline chain" "$g"
D=$(newbl n01g); sed -i '1s/lean 4.36.0/lean 4.35.0/' "$D/t1.tsv"; g=$(pc "$D")
check N01g 1 "header does not match registry|file digest" "header (toolchain) tampered" "$g"
D=$(newbl n01h); printf 'A-X\towner\t2026-12-09\tbaseline\t%s\tself-declared\n' "$(printf x | sha256sum | cut -d' ' -f1)" >> "$D/approvals.tsv"; g=$(pc "$D")
check N01h 1 "approves no subject" "orphan approval line" "$g"
D=$(newbl n01i); cp "$D/t1.tsv" "$D/t2.tsv"; reg_line t2 t2.tsv t1 "$D/registry.tsv" >> "$D/registry.tsv"; pc "$D" >/dev/null; approve_pending "$D" baseline; sed -i '$s/\towner\t/\tai-agent\t/' "$D/approvals.tsv"; g=$(pc "$D")
check N01i 1 "has no approval role" "approval by a principal without the owner role" "$g"
D=$(newbl n01j); printf 'A-Y\towner\t2026-12-09\tbaseline\t%s\t-\n' "$(grep '	baseline	' "$D/approvals.tsv" | tail -1 | cut -f5)" >> "$D/approvals.tsv"; g=$(pc "$D")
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
( cd "$GR" && git init -q && git config user.email c@example.invalid && git config user.name control && git config core.autocrlf false &&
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

echo "== F0-RV-02/03/09 typed bridges, transfer and bound approvals (fixture v1 -> v2)"
fixture v2 V06 B
P="Flowtract.Bridges.CF1"; V="Flowtract.V06.CF"
MAPS1="embed:$V.Obs=$P.embedObs;inj:$V.Obs=$P.embedObs_inj;agree:$V.judge=$P.agree_judge;agree:$V.Valid=$P.agree_Valid;transfer:$V.judge_sound=$P.transfer_judge_sound"
MAPS2="embed:$V.Obs=$P.embedObs;inj:$V.Obs=$P.embedObs_inj;agree:$V.judge=$P.agree_judge;agree:$V.Obs.timeout=$P.agree_timeout;transfer:$V.timeout_unknown=$P.transfer_timeout"
rec() { # id property frozen bridge maps -> 14-column bridged record (columns 11-14 filled by fillrec)
  printf '%s\tbridged\t%s\t%s\t%s\t%s\t%s\t%s\tObs gains cancelled (mapped to unknown)\tcontrol fixture\tx\tx\tx\tx' "$1" "$6" "$2" "$2" "$3" "$4" "$5"; }
R1="$(rec R1 Flowtract.CF.judge_sound $V.judge_sound $P.bridge_judge_sound "$MAPS1" t1)"
R2="$(rec R2 Flowtract.CF.timeout_unknown $V.timeout_unknown $P.bridge_timeout "$MAPS2" t1)"
D=$(newbl n02x); g=$(pc "$D")
check N02x 1 "CF.judge_sound: changed without record" "changed properties without records are violations" "$g"
D=$(newbl p02); addrec "$D" "$R1"; addrec "$D" "$R2"; fillrec "$D"; g=$(pc "$D")
check N02p 0 "TECHNICAL: PASS" "valid bridges: technical pass, approval pending" "$g"
grep -q "pending: change R1" "$OUT" || { echo "    (R1 not pending)"; FAILS=$((FAILS+1)); }
refresh_ex "$D"; g=$(gate "$D"); check N12c 3 "GATE approved: BLOCKED" "a pending change record blocks the approved gate (exit 3)" "$g"
pc "$D" >/dev/null; approve_pending "$D" change; g=$(pc "$D"); rm -rf "$TMP/bl-p02-approved"; cp -r "$D" "$TMP/bl-p02-approved"
check P02 0 "bridged 2, retired 0.*violations 0" "typed bridges with embedding, injectivity, agreements and transfer are accepted" "$g"
grep -q "APPROVAL: COMPLETE" "$OUT" || { echo "    (approval not complete)"; FAILS=$((FAILS+1)); }
D=$(newbl n02a); addrec "$D" "$(sed 's/bridge_judge_sound/unrelated/' <<<"$R1")"; addrec "$D" "$R2"; fillrec "$D"; g=$(pc "$D")
check N02a 1 "bridge $P.unrelated: type must be" "unrelated theorem that only mentions the frozen version" "$g"
D=$(newbl n02b); addrec "$D" "$(sed "s/;agree:$V.Valid=$P.agree_Valid//" <<<"$R1")"; addrec "$D" "$R2"; fillrec "$D"; g=$(pc "$D")
check N02b 1 "agreement theorems must be declared exactly" "missing agreement for a changed predicate" "$g"
D=$(newbl n02f); addrec "$D" "$(sed "s/;transfer:/;agree:Flowtract.CF.Res.good=$P.agree_judge;transfer:/" <<<"$R1")"; addrec "$D" "$R2"; fillrec "$D"; g=$(pc "$D")
check N02f 1 "agreement theorems must be declared exactly" "extra (irrelevant) map entry" "$g"
D=$(newbl n02e); addrec "$D" "$(sed "s/;transfer:/;replace:$V.Valid=$P.ValidAd;transfer:/" <<<"$R1")"; addrec "$D" "$R2"; fillrec "$D"; g=$(pc "$D")
check N02e 1 "replacement adapters are not supported" "adapter re-using the old semantics" "$g"
D=$(newbl n09c); addrec "$D" "$(sed "s/;transfer:$V.judge_sound=$P.transfer_judge_sound//" <<<"$R1")"; addrec "$D" "$R2"; fillrec "$D"; g=$(pc "$D")
check N09c 1 "exactly one transfer theorem must be declared" "missing transfer theorem" "$g"
D=$(newbl n09d); addrec "$D" "$(sed "s/=$P.transfer_judge_sound/=$P.transfer_wrong/" <<<"$R1")"; addrec "$D" "$R2"; fillrec "$D"; g=$(pc "$D")
check N09d 1 "transfer $P.transfer_wrong: type must be" "transfer stated over the frozen definitions (says nothing about the new ones)" "$g"
MAPS1b="embed:$V.Obs=$P.embedObs2;inj:$V.Obs=$P.embedObs2_inj;agree:$V.judge=$P.agree_judge2;agree:$V.Valid=$P.agree_Valid2;transfer:$V.judge_sound=$P.transfer2_judge_sound"
D=$(newbl n09b); addrec "$D" "$(rec R1 Flowtract.CF.judge_sound $V.judge_sound $P.bridge_judge_sound "$MAPS1b" t1)"; addrec "$D" "$R2"; fillrec "$D"; g=$(pc "$D")
check N09b 1 "inconsistent embeddings" "each record valid on its own, but two embeddings identify the old fragment differently" "$g"
grep -q "valid bridged Flowtract.CF.judge_sound" "$OUT" || { echo "    (R1 alone not valid)"; FAILS=$((FAILS+1)); }

echo "== F0-RV-03 approvals bound to target, old/new version, content and reason"
D=$(newbl n03b); cp "$TMP/bl-p02-approved/changes.tsv" "$TMP/bl-p02-approved/approvals.tsv" "$D/"; sed -i 's/\tcontrol fixture\t/\tdifferent reason\t/' "$D/changes.tsv"; g=$(pc "$D")
check N03b 1 "approves no subject" "reason edited after approval" "$g"
D=$(newbl n03c); cp "$TMP/bl-p02-approved/changes.tsv" "$TMP/bl-p02-approved/approvals.tsv" "$D/"; sed -i '$s/\towner\t/\treviewer-ai\t/' "$D/approvals.tsv"; g=$(pc "$D")
check N03c 1 "has no approval role" "change approved by a principal without the owner role" "$g"
D=$(newbl n03d); cp "$TMP/bl-p02-approved/changes.tsv" "$TMP/bl-p02-approved/approvals.tsv" "$D/"; sed -i 's/^R2\t/R2b\t/' "$D/changes.tsv"; g=$(pc "$D")
check N03d 1 "approves no subject" "approval of one record does not carry over to a re-labelled record" "$g"

echo "== F0-RV-08 generations: t1 -> t2 -> t3 with preserved change approvals"
D=$(newbl p08); cp "$TMP/bl-p02-approved/changes.tsv" "$TMP/bl-p02-approved/approvals.tsv" "$D/"
gen "$D/t2.tsv"; reg_line t2 t2.tsv t1 "$D/registry.tsv" >> "$D/registry.tsv"; g=$(pc "$D")
check P08a 0 "transition t1->t2 \(proposed\): kept [0-9]+, via records 2" "proposed t2: every t1 property kept or covered by its record" "$g"
approve_pending "$D" baseline; g=$(pc "$D"); rm -rf "$TMP/bl-p08-t2"; cp -r "$D" "$TMP/bl-p08-t2"
check P08b 0 "baseline t2 .*approved\): unchanged" "t2 approved: live baseline is t2, t1 records re-verified from the ledgers" "$g"
fixture v2r V06 B
addrec "$D" "$(printf 'R3\tretired\tt2\tFlowtract.CF.timeout_unknown\t-\t-\t-\t-\tremoved\tno longer required\tx\tx\tx\tx')"; fillrec "$D"
pc "$D" >/dev/null; R3DG="$(grep -oE "pending: change R3 \(subject sha256 [0-9a-f]{64}" "$OUT" | grep -oE "[0-9a-f]{64}")"; approve_pending "$D" change
gen "$D/t3.tsv"; reg_line t3 t3.tsv t2 "$D/registry.tsv" >> "$D/registry.tsv"; pc "$D" >/dev/null; approve_pending "$D" baseline; g=$(pc "$D")
check P08 0 "transition t1->t2: kept [0-9]+, via records 2" "three generations: all records and approvals kept and re-verified" "$g"
grep -q "transition t2->t3: kept [0-9]*, via records 1" "$OUT" || { echo "    (t2->t3 not via record)"; FAILS=$((FAILS+1)); }
grep -q "APPROVAL: COMPLETE" "$OUT" || { echo "    (approval not complete)"; FAILS=$((FAILS+1)); }
refresh_ex "$D"; g=$(gate "$D"); check P12b 0 "GATE approved: PASS" "three approved generations pass the approved gate" "$g"
rm -rf "$TMP/bl-p08-t3"; cp -r "$D" "$TMP/bl-p08-t3"
D="$TMP/bl-n08c"; rm -rf "$D"; cp -r "$TMP/bl-p08-t3" "$D"
# remove the approval of R3 (the retirement that justified t2 -> t3)
[ -n "$R3DG" ] && { grep -v "$R3DG" "$D/approvals.tsv" > "$TMP/a"; mv "$TMP/a" "$D/approvals.tsv"; }
g=$(pc "$D"); check N08c 1 "transition t2->t3: Flowtract.CF.timeout_unknown lost: record R3 not approved" "approving t3 alone does not justify the removal (retirement approval missing)" "$g"
fixture v2 V06 B
D=$(newbl n08a); cp "$TMP/bl-p02-approved/changes.tsv" "$TMP/bl-p02-approved/approvals.tsv" "$D/"
gen "$D/t2.tsv"; grep -v '^Flowtract.CF.judge_sound	' "$D/t2.tsv" > "$D/x"; mv "$D/x" "$D/t2.tsv"; reg_line t2 t2.tsv t1 "$D/registry.tsv" >> "$D/registry.tsv"
pc "$D" >/dev/null; approve_pending "$D" baseline; g=$(pc "$D")
check N08a 1 "transition t1->t2: Flowtract.CF.judge_sound: t2 does not contain the version recorded by R1" "approved t2 without the bridged property" "$g"
D=$(newbl n08b); cp "$TMP/bl-p02-approved/changes.tsv" "$TMP/bl-p02-approved/approvals.tsv" "$D/"
gen "$D/t2.tsv"; sed -i '5d' "$D/t2.tsv"; reg_line t2 t2.tsv t1 "$D/registry.tsv" >> "$D/registry.tsv"
pc "$D" >/dev/null; approve_pending "$D" baseline; g=$(pc "$D")
check N08b 1 "lost without an approved record \(approving t2 does not justify removal\)" "approved t2 silently dropping an unrelated property" "$g"

echo "== F0-RV-09 weakened predicate, adapters, unfaithful copy, unsupported shapes"
fixture v2w V06 Bw
D=$(newbl n02c); addrec "$D" "$(sed "s/=$P.agree_Valid;/=$P.agree_Valid_weak;/" <<<"$R1")"; addrec "$D" "$R2"; fillrec "$D"; g=$(pc "$D")
check N02c 1 "agreement $P.agree_Valid_weak: type must be" "Valid weakened to True: only a one-way 'agreement' exists" "$g"
D=$(newbl n09a); addrec "$D" "$(rec R1 Flowtract.CF.judge_sound $V.judge_sound $P.bridge_judge_sound_old "embed:$V.Obs=$P.embedObs;inj:$V.Obs=$P.embedObs_inj;agree:$V.judge=$P.agree_judge;agree:$V.Valid=$P.agree_ValidOld;replace:$V.Valid=$P.ValidOld;transfer:$V.judge_sound=$P.transfer_judge_sound" t1)"
addrec "$D" "$R2"; fillrec "$D"; g=$(pc "$D")
check N09a 1 "replacement adapters are not supported" "weakening hidden by a stand-in predicate (all individual proofs hold)" "$g"
fixture v2 V06u -
D=$(newbl n02d); addrec "$D" "$R1"; addrec "$D" "$R2"; fillrec "$D"; g=$(pc "$D")
check N02d 1 "is not faithful to the baseline entry" "frozen copy that differs from the baselined old version" "$g"
fixture v1 - - HO
DH="$TMP/bl-ho"; rm -rf "$DH"; mkdir -p "$DH"; head -2 "$FORMAL/baselines/registry.tsv" > "$DH/registry.tsv"; head -3 "$FORMAL/baselines/approvals.tsv" > "$DH/approvals.tsv"; cp "$FORMAL/baselines/changes.tsv" "$DH/"
gen "$DH/t1.tsv"; reg_line t1 t1.tsv - "$DH/registry.tsv" >> "$DH/registry.tsv"; pc "$DH" >/dev/null; approve_pending "$DH" baseline
fixture v2 V06 B HO
addrec "$DH" "$(rec R5 Flowtract.CF.applyAll_judge $V.applyAll_judge $P.bridge_timeout "embed:$V.Obs=$P.embedObs;inj:$V.Obs=$P.embedObs_inj;agree:$V.judge=$P.agree_judge;transfer:$V.applyAll_judge=$P.transfer_timeout" t1)"; fillrec "$DH"; g=$(pc "$DH")
check N09e 1 "Flowtract.V06.CF.applyAll: argument or result type outside the supported shapes \(fail closed\)" "higher-order argument of a changed type (applyAll : (Obs -> Res) -> Obs -> Res)" "$g"
fixture v1

echo "== F0-RV-03 retirement"
fixture v1r
D=$(newbl n03a); addrec "$D" "$(printf 'R3\tretired\tt1\tFlowtract.CF.timeout_unknown\t-\t-\t-\t-\tremoved\tno longer required\tx\tx\tx\tx')"; fillrec "$D"
printf 'A-SELF\towner\t2026-12-09\tchange\t%s\tself-declared approval\n' "$(printf 'approved' | sha256sum | cut -d' ' -f1)" >> "$D/approvals.tsv"; g=$(pc "$D")
check N03a 1 "approves no subject" "retirement with a self-declared approval line (arbitrary digest)" "$g"
D=$(newbl p03); addrec "$D" "$(printf 'R3\tretired\tt1\tFlowtract.CF.timeout_unknown\t-\t-\t-\t-\tremoved\tno longer required\tx\tx\tx\tx')"; fillrec "$D"; pc "$D" >/dev/null; approve_pending "$D" change; g=$(pc "$D")
check P03 0 "retired 1.*violations 0" "retirement with the owner's approval of the bound subject" "$g"
fixture v1

echo "== F0-RV-02 the pre-fix attack on a real property: weakened statement + unrelated bridge"
cp "$WF/Flowtract/Verdict.lean" "$TMP/Verdict.bak"
sed -i 's/^theorem search_failure_unknown : classify .timeout = .unknown ∧ classify .exhausted = .unknown :=$/theorem search_failure_unknown : classify .timeout = .unknown := rfl\ntheorem search_failure_unknown_old_proof : classify .timeout = .unknown ∧ classify .exhausted = .unknown :=/' "$WF/Flowtract/Verdict.lean"
printf 'import Flowtract.Regression.V05\ntheorem Flowtract.bogus : Flowtract.V05.classify .timeout = .unknown := rfl\n' > "$WF/Flowtract/Bogus.lean"
echo 'import Flowtract.Bogus' >> "$WF/Flowtract.lean"; build
D=$(newbl n02g); addrec "$D" "$(printf 'R9\tbridged\tt1\tFlowtract.search_failure_unknown\tFlowtract.search_failure_unknown\tFlowtract.V05.search_failure_unknown\tFlowtract.bogus\t-\tweakened\tattack\tx\tx\tx\tx')"
fillrec "$D"; pc "$D" >/dev/null; approve_pending "$D" change; g=$(pc "$D")
check N02g 1 "change R9: .*(not the frozen copy|bridge Flowtract.bogus: type must be)" "weakened real property with an unrelated bridge mentioning a frozen version" "$g"
cp "$TMP/Verdict.bak" "$WF/Flowtract/Verdict.lean"; rm "$WF/Flowtract/Bogus.lean"; sed -i '/Flowtract.Bogus/d' "$WF/Flowtract.lean"; build

echo "== F0-RV-05/10 mechanical identification and exemptions"
refresh_ex "$B0"
g=$(oc); check P05 0 "unregistered 0.*violations 0" "every computable definition is registered, internal or exempted" "$g"
grep -q "APPROVAL: COMPLETE" "$OUT" || { echo "    (exemptions not approved)"; FAILS=$((FAILS+1)); }
printf 'namespace Flowtract\n/-- a new product decision function without obligation -/\ndef newDecision (b : Bool) : Bool := !b\nend Flowtract\n' > "$WF/Flowtract/NewProductDecision.lean"
echo 'import Flowtract.NewProductDecision' >> "$WF/Flowtract.lean"; build
g=$(oc); check N05a 1 "unregistered computable definition Flowtract.newDecision" "new computable definition without obligation" "$g"
sed -i '/NewProductDecision/d' "$WF/Flowtract.lean"; rm "$WF/Flowtract/NewProductDecision.lean"; build
cp "$EX" "$TMP/ex.bak"
printf 'definition\tFlowtract.gate\texample\t-\tbogus\tx\n' >> "$EX"; g=$(oc)
check N05b 1 "exemption Flowtract.gate: definition is registered \(stale\)" "exemption of a registered reference" "$g"
cp "$TMP/ex.bak" "$EX"
oc >/dev/null; INTERNAL="$(awk -F'	' '$1=="def" && $3 ~ /^internal:/ {print $2; exit}' "$OUT")"
printf 'definition\t%s\tspecificationOnly\t-\tbogus\tx\n' "$INTERNAL" >> "$EX"; g=$(oc)
check N10f 1 "exemption $INTERNAL: not needed \(internal helper\)" "exemption of an internal helper (not needed)" "$g"
cp "$TMP/ex.bak" "$EX"
sed -i 's/^\(definition\tFlowtract.Sql.lowerE\tcoveredBy\t\)OBL-SQL-001/\1OBL-DAG-001/' "$EX"; g=$(oc)
check N10c 1 "exemption Flowtract.Sql.lowerE: OBL-DAG-001 does not contain it" "coveredBy an obligation that does not contain the definition" "$g"
cp "$TMP/ex.bak" "$EX"
sed -i 's/^\(definition\tFlowtract.Lifecycle.run\tspecificationOnly\t-\t\)/\1Edited after approval. /' "$EX"; g=$(oc)
check N10e 1 "approves no exemption" "rationale edited after approval" "$g"
cp "$TMP/ex.bak" "$EX"
D=$(newbl n10d); grep -v '	exemption	' "$D/approvals.tsv" > "$D/a"; mv "$D/a" "$D/approvals.tsv"; g=$(gate "$D")
check N10d 3 "GATE approved: BLOCKED" "unapproved exemptions block the approved gate" "$g"
cp "$WF/Flowtract/Obligations.lean" "$TMP/Obligations.bak"
sed -i '/"OBL-REQ-001"/,+1d; /^def REQ_001 /d' "$WF/Flowtract/Obligations.lean"; build
g=$(oc); check N10b 1 "unregistered computable definition Flowtract.requirementsOk: UNREGISTERED \(proven properties mention it" "removing an obligation is not hidden by dependency coverage" "$g"
cp "$TMP/Obligations.bak" "$WF/Flowtract/Obligations.lean"
cp "$WF/Flowtract/Sql/Lowering.lean" "$TMP/Lowering.bak"
sed -i 's/^  | .ok a => some a$/  | .ok a => (fun x => x) (some a)/' "$WF/Flowtract/Sql/Lowering.lean"; build
g=$(oc); check N10a 1 "exemption Flowtract.Sql.toOpt: fingerprint differs from the current definition" "changed definition invalidates its exemption" "$g"
# F0.1: supersession. The ledger is append-only; a NEW line for the same name supersedes the
# earlier one and needs its own owner approval; the earlier approval authorizes nothing.
NEWFP="$(grep -E "^exemption-current	definition	Flowtract.Sql.toOpt	" "$OUT" | cut -f4)"
cp "$EX" "$TMP/ex.bak2"
grep -E "^definition	Flowtract.Sql.toOpt	" "$TMP/ex.bak2" | head -1 | awk -F'	' -v OFS='	' -v fp="$NEWFP" '{$6=fp; print}' >> "$EX"
g=$(oc); check P16a 0 "pending: exemption Flowtract.Sql.toOpt \(subject sha256" "superseding exemption line: technical pass, pending its own approval (old approval is no orphan)" "$g"
grep -q "APPROVAL: PENDING 1$" "$OUT" || { echo "    (superseding line not exactly the one pending item)"; FAILS=$((FAILS+1)); }
D=$(newbl p16b); oc scripts/ObligationCheck.lean "$D" >/dev/null; approve_pending "$D" exemption; g=$(oc scripts/ObligationCheck.lean "$D")
check P16b 0 "APPROVAL: COMPLETE" "superseding exemption line approved by the owner (scratch)" "$g"
cp "$TMP/ex.bak2" "$EX"
grep -E "^definition	Flowtract.Sql.toOpt	" "$TMP/ex.bak2" | head -1 | awk -F'	' -v OFS='	' '{$6="0000000000000000000000000000000000000000000000000000000000000000"; print}' >> "$EX"
g=$(oc); check N16a 1 "exemption Flowtract.Sql.toOpt: fingerprint differs from the current definition" "superseding line with a wrong fingerprint is rejected" "$g"
cp "$TMP/ex.bak2" "$EX"
cp "$TMP/Lowering.bak" "$WF/Flowtract/Sql/Lowering.lean"; build

echo "== F0-RV-06/07/11 formal proof evidence: artifact check, binding and scope"
mkdir -p "$WF/Translated"; cp "$TR/Classify.lean" "$TR/Other.lean" "$WF/Translated/"; cp "$TR/Translated.lean" "$WF/"
printf '\n[[lean_lib]]\nname = "Translated"\n' >> "$WF/lakefile.toml"
(cd "$WF" && lake build Translated > "$TMP/build.txt" 2>&1) || { echo "BUILD FAILED"; tail -30 "$TMP/build.txt"; exit 2; }
{ echo 'import Translated'; cat "$WF/scripts/ObligationCheck.lean"; } > "$WF/scripts/ObligationCheckT.lean"
printf 'pub fn classify() {}\n' > "$W/rust/classify.rs"; printf 'differential test report\n' > "$W/reports/diff.txt"
printf 'lean\t4.36.0\nrustc\t1.99.1\ncharon\ttest-rev\naeneas\ttest-rev\n' > "$TMP/tools.tsv"; cp "$TMP/tools.tsv" "$TMP/tools-ok.tsv"
TOOLS="lean=4.36.0,rustc=1.99.1,charon=test-rev,aeneas=test-rev"
SRC="rust/classify.rs=$(sha "$W/rust/classify.rs")"
TRANS="formal/Translated/Classify.lean=$(sha "$WF/Translated/Classify.lean")"
TRANS2="formal/Translated/Classify.lean=$(sha "$WF/Translated/Classify.lean"),formal/Translated/Other.lean=$(sha "$WF/Translated/Other.lean")"
evline() { # obl level artifact impl srcs trans [tools] -> writes evidence with recorded = current binding
  local tl="${7:-$TOOLS}"
  head -2 "$FORMAL/obligations/evidence.tsv" > "$TMP/evidence.tsv"
  printf '%s\t%s\t%s\t%s\t%s\t%s\t%s\tx\tx\tx\n' "$1" "$2" "$3" "$4" "$5" "$6" "$tl" >> "$TMP/evidence.tsv"
  oc scripts/ObligationCheckT.lean >/dev/null
  local cb; cb="$(grep -m1 '^current-binding' "$OUT")"
  local ref st art; ref="$(cut -f3 <<<"$cb")"; st="$(cut -f4 <<<"$cb")"; art="$(cut -f5 <<<"$cb")"
  local a3="$3"; [ "$2" != "formalProof" ] && a3="$art"
  local afp="$art"; [ "$2" != "formalProof" ] && afp="-"
  head -2 "$FORMAL/obligations/evidence.tsv" > "$TMP/evidence.tsv"
  printf '%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\n' "$1" "$2" "$a3" "$4" "$5" "$6" "$tl" "$ref" "$st" "$afp" >> "$TMP/evidence.tsv"
}
OT="scripts/ObligationCheckT.lean"
evline OBL-VERDICT-001 formalProof Translated.Classify.implClassify_ok Translated.Classify.implClassify "$SRC" "$TRANS"
cp "$TMP/evidence.tsv" "$TMP/evidence-ok.tsv"
g=$(oc $OT); check P06 0 "OBL-VERDICT-001.*Status.proved \(local obligation proof" "verified proof of the exact obligation statement, all bindings current" "$g"
grep -q "PRODUCT CORRECTNESS: NOT ESTABLISHED" "$OUT" || { echo "    (product line missing)"; FAILS=$((FAILS+1)); }
N=$((N+1)); log "PASS P11 (exit 0): a locally proved obligation is not shown as Rust product correctness (PRODUCT CORRECTNESS: NOT ESTABLISHED)"
evline OBL-VERDICT-001 formalProof Translated.Classify.noSuchTheorem Translated.Classify.implClassify "$SRC" "$TRANS"
g=$(oc $OT); check N06a 1 "proof theorem Translated.Classify.noSuchTheorem not found" "nonexistent proof" "$g"
evline OBL-VERDICT-001 formalProof Translated.Classify.unrelatedProof Translated.Classify.implClassify "$SRC" "$TRANS"
g=$(oc $OT); check N06b 1 "does not have type Flowtract.Obligations.Stmt.VERDICT_001" "unrelated proof (True)" "$g"
evline OBL-VERDICT-001 formalProof Translated.Classify.otherStmt Translated.Classify.implClassify "$SRC" "$TRANS"
g=$(oc $OT); check N06c 1 "does not have type Flowtract.Obligations.Stmt.VERDICT_001" "proof of another obligation's statement" "$g"
evline OBL-VERDICT-001 formalProof Translated.Classify.implBad_ok Translated.Classify.implBad "$SRC" "$TRANS"
g=$(oc $OT); check N06d 1 "depends on the reference Flowtract.classify" "implementation defined as the reference itself" "$g"
evline OBL-VERDICT-001 formalProof Translated.Classify.implClassify_ok Translated.Classify.implClassify "$SRC" "formal/Translated/Other.lean=$(sha "$WF/Translated/Other.lean")"
g=$(oc $OT); check N06e 1 "translation files must be exactly" "translation artifact that does not declare the implementation" "$g"
cp "$TMP/evidence-ok.tsv" "$TMP/evidence.tsv"; sed -i 's/^aeneas\t.*/aeneas\t-/' "$TMP/tools.tsv"
g=$(oc $OT); check N06f 1 "formal proof with unpinned tools" "formal proof while a translation tool is unpinned" "$g"
cp "$TMP/tools-ok.tsv" "$TMP/tools.tsv"
evline OBL-VERDICT-001 differentialTest "reports/diff.txt=$(sha "$W/reports/diff.txt")" - "$SRC" -
g=$(oc $OT); check P06g 0 "OBL-VERDICT-001.*Status.testedOnly" "differential test evidence is recorded as tested only, never proved" "$g"
cp "$TMP/evidence-ok.tsv" "$TMP/evidence.tsv"; printf '// changed\n' >> "$W/rust/classify.rs"
g=$(oc $OT); check N07a 0 "stale=\[rustSources\]" "Rust source changed: proof becomes stale" "$g"
grep -q "OBL-VERDICT-001.*Status.stale" "$OUT" || { echo "    (status not stale)"; FAILS=$((FAILS+1)); }
printf 'pub fn classify() {}\n' > "$W/rust/classify.rs"
printf -- '-- comment\n' >> "$WF/Translated/Classify.lean"; (cd "$WF" && lake build Translated >/dev/null 2>&1)
g=$(oc $OT); check N07b 0 "stale=\[.*translation" "translation artifact changed: proof becomes stale" "$g"
grep -q "OBL-VERDICT-001.*Status.stale" "$OUT" || { echo "    (status not stale)"; FAILS=$((FAILS+1)); }
cp "$TR/Classify.lean" "$WF/Translated/"; (cd "$WF" && lake build Translated >/dev/null 2>&1)
sed -i 's/^charon\t.*/charon\ttest-rev-2/' "$TMP/tools.tsv"
g=$(oc $OT); check N07c 0 "stale=\[tools\]" "tool version changed: proof becomes stale" "$g"
grep -q "OBL-VERDICT-001.*Status.stale" "$OUT" || { echo "    (status not stale)"; FAILS=$((FAILS+1)); }
cp "$TMP/tools-ok.tsv" "$TMP/tools.tsv"
g=$(oc $OT); check P06h 0 "OBL-VERDICT-001.*Status.proved" "restored artifacts: proved again" "$g"
# F0-RV-11: files, scope and tools
evline OBL-VERDICT-001 formalProof Translated.Classify.implClassify_ok Translated.Classify.implClassify "$SRC,rust/ghost.rs=missing" "$TRANS"
g=$(oc $OT); check N11a 1 "missing files \[rust/ghost.rs\] \(never valid evidence\)" "nonexistent file recorded as 'missing'" "$g"
printf 'pub fn util() {}\n' > "$W/rust/util.rs"
evline OBL-VERDICT-001 formalProof Translated.Classify.implClassify_ok Translated.Classify.implClassify "$SRC" "$TRANS"
g=$(oc $OT); check N11b 1 "rust sources must be exactly all files under rust" "Rust sources omit a crate file" "$g"
evline OBL-VERDICT-001 formalProof Translated.Classify.implClassify_ok Translated.Classify.implClassify "$SRC,rust/util.rs=$(sha "$W/rust/util.rs")" "$TRANS"
SRC2="$SRC,rust/util.rs=$(sha "$W/rust/util.rs")"
g=$(oc $OT); check P11b 0 "OBL-VERDICT-001.*Status.proved" "Rust sources listing every crate file are accepted" "$g"
cp "$TMP/evidence.tsv" "$TMP/evidence-ok2.tsv"
printf 'charon\tother\n' >> "$TMP/tools.tsv"; g=$(oc $OT); check N11c 1 "tools: duplicate charon" "duplicate tool pin" "$g"
cp "$TMP/tools-ok.tsv" "$TMP/tools.tsv"; sed -i 's/^rustc\t.*/rustc\t/' "$TMP/tools.tsv"; g=$(oc $OT); check N11d 1 "tools: empty or malformed value for rustc" "empty tool value" "$g"
cp "$TMP/tools-ok.tsv" "$TMP/tools.tsv"; sed -i '/^aeneas/d' "$TMP/tools.tsv"; g=$(oc $OT); check N11e 1 "tools: required tool aeneas missing" "required tool missing" "$g"
cp "$TMP/tools-ok.tsv" "$TMP/tools.tsv"
evline OBL-VERDICT-001 formalProof Translated.Classify.implClassify_ok Translated.Classify.implClassify "$SRC2" "$TRANS" "lean=4.36.0,rustc=1.99.1,charon=test-rev"
g=$(oc $OT); check N11f 1 "tools must name exactly lean, rustc, charon, aeneas" "evidence without a required tool" "$g"
evline OBL-VERDICT-001 formalProof Translated.Classify.implClassify_ok Translated.Classify.implClassify "rust/classify.rs,rust/util.rs=x" "$TRANS"
g=$(oc $OT); check N11g 1 "rust sources: malformed pair" "malformed source list" "$g"
evline OBL-VERDICT-004 formalProof Translated.Classify.implKernel_ok Translated.Classify.implKernel "$SRC2" "$TRANS"
g=$(oc $OT); check N11h 1 "translation files must be exactly" "translation scope omits a module the implementation depends on" "$g"
evline OBL-VERDICT-004 formalProof Translated.Classify.implKernel_ok Translated.Classify.implKernel "$SRC2" "$TRANS2"
g=$(oc $OT); check P11h 0 "OBL-VERDICT-004.*Status.proved" "translation scope covering every module reached from the implementation" "$g"
# reference definition changed (same behaviour, different definition): stale leanRef
cp "$TMP/evidence-ok2.tsv" "$TMP/evidence.tsv"
sed -i 's/^  | .timeout => .unknown$/  | .timeout => Verdict.unknown/' "$WF/Flowtract/Verdict.lean"
sed -i 's/^  | .exhausted => .unknown$/  | .exhausted => (fun v => v) .unknown/' "$WF/Flowtract/Verdict.lean"
build; (cd "$WF" && lake build Translated >/dev/null 2>&1)
g=$(oc $OT); check N07d 1 "stale=\[leanRef" "reference definition changed: proof becomes stale (and dependent exemptions are invalidated)" "$g"
grep -q "exemption Flowtract.evidenceVerdict: fingerprint differs" "$OUT" || { echo "    (dependent exemption not invalidated)"; FAILS=$((FAILS+1)); }
grep -q "OBL-VERDICT-001.*Status.stale" "$OUT" || { echo "    (status not stale)"; FAILS=$((FAILS+1)); }

echo "== F0.1 OPT-06 gate hardening: strict evaluation of the check results (scripts/lib/gate_eval.sh)"
geval() { (cd "$WF" && source scripts/lib/gate_eval.sh && gate_eval "${2:-approved}" "$1" "$1/registry.tsv") > "$OUT" 2>&1; echo $?; }
mkres() { # dir -> complete, valid result set (approval complete)
  local d="$1" f; rm -rf "$d"; mkdir -p "$d"
  for f in $(grep -oE '^FILES="[^"]*"' "$WF/scripts/LedgerHistory.sh" | sed -E 's/^FILES="//; s/"$//'); do
    echo "$f: 3 commits checked, append-only"; done > "$d/ledger.out"; echo 0 > "$d/ledger.rc"
  printf '# id\tfile\nb1\tb1.tsv\n' > "$d/registry.tsv"
  printf 'baseline b1\n  reproduction: OK (3 entries)\n' > "$d/repro-b1.out"; echo 0 > "$d/repro-b1.rc"
  for f in pc oc; do printf 'TECHNICAL: PASS\nAPPROVAL: COMPLETE\n' > "$d/$f.out"; echo 0 > "$d/$f.rc"; done
}
R="$TMP/res"
mkres "$R"; g=$(geval "$R"); check P13a 0 "^GATE approved: PASS" "complete and valid results pass the approved gate" "$g"
mkres "$R"; printf 'TECHNICAL: PASS\nAPPROVAL: PENDING 2\npending: a\npending: b\n' > "$R/oc.out"; g=$(geval "$R")
check P13b 3 "^GATE approved: BLOCKED, 2 approvals pending" "pending approvals block (exit 3)" "$g"
mkres "$R"; rm "$R/oc.out"; g=$(geval "$R"); check N13a 1 "missing result of oc" "missing checker output is a technical failure" "$g"
mkres "$R"; echo 1 > "$R/pc.rc"; g=$(geval "$R"); check N13b 1 "pc failed \(exit 1\)" "abnormal exit despite PASS lines is a technical failure" "$g"
mkres "$R"; printf 'TECHNICAL: PASS\n' > "$R/pc.out"; g=$(geval "$R")
check N13c 1 "pc has no unique APPROVAL line" "missing APPROVAL line is not read as approved (was: pending 0)" "$g"
mkres "$R"; printf 'TECHNICAL: PASS\nAPPROVAL: PENDING x\n' > "$R/oc.out"; g=$(geval "$R"); check N13d 1 "malformed APPROVAL line" "unparsable pending count" "$g"
mkres "$R"; printf 'TECHNICAL: PASS\nTECHNICAL: PASS\nAPPROVAL: COMPLETE\n' > "$R/pc.out"; g=$(geval "$R")
check N13e 1 "no unique 'TECHNICAL: PASS'" "duplicated result lines" "$g"
mkres "$R"; printf 'TECHNICAL: PASS\nAPPROVAL: PENDING 2\npending: a\n' > "$R/oc.out"; g=$(geval "$R")
check N13f 1 "reports 2 pending but lists 1" "pending count differs from the listed items" "$g"
mkres "$R"; printf 'baseline b1\n  reproduction: MISMATCH\n' > "$R/repro-b1.out"; g=$(geval "$R")
check N13g 1 "reproduction of b1 not confirmed" "reproduction exit 0 without confirmation line" "$g"
mkres "$R"; printf '# id\tfile\n' > "$R/registry.tsv"; g=$(geval "$R"); check N13h 1 "no registered baseline" "empty registry is no vacuous success" "$g"
mkres "$R"; sed -i '1d' "$R/ledger.out"; g=$(geval "$R"); check N13i 1 "ledger history incomplete" "a ledger missing from the history check" "$g"
mkres "$R"; : > "$R/oc.rc"; g=$(geval "$R"); check N13j 1 "oc failed \(exit unreadable\)" "empty exit code file" "$g"
mkres "$R"; printf 'TECHNICAL: PASS\nAPPROVAL: COMPLETE\npending: a\n' > "$R/pc.out"; g=$(geval "$R")
check N13k 1 "reports COMPLETE but lists 1 pending" "COMPLETE with pending items" "$g"
mkres "$R"; printf 'TECHNICAL: PASS\nAPPROVAL: PENDING 0\n' > "$R/pc.out"; g=$(geval "$R"); check N13l 1 "malformed APPROVAL line" "PENDING 0 is malformed" "$g"
(cd "$WF" && bash scripts/gate.sh approved --ledgers-only) > "$OUT" 2>&1; g=$?
check N13m 2 "for scratch controls only" "partial gate refused outside scratch controls" "$g"
(cd "$WF" && unset FLOWTRACT_BASELINES; FLOWTRACT_SCRATCH=1 bash scripts/gate.sh approved --ledgers-only) > "$OUT" 2>&1; g=$?
check N13n 2 "refuses the repository baselines" "partial gate refused on the repository baselines" "$g"
(cd "$WF" && bash scripts/gate.sh approved --bogus) > "$OUT" 2>&1; g=$?; check N13o 2 "usage" "unknown gate option" "$g"
g=$(gate "$B0"); N=$((N+1))
if grep -q "^PARTIAL GATE (" "$OUT" && ! grep -qE "^(GATE|TECHNICAL|APPROVAL)" "$OUT"; then log "PASS P13c (exit $g): every result line of the partial gate is marked PARTIAL"
else log "FAIL P13c (exit $g): partial gate result lines not marked PARTIAL"; FAILS=$((FAILS+1)); fi

echo "== F0.1 OPT-05 native tooling (scripts/lib/ftool.sh)"
(cd "$WF" && ftool scripts/PropertyBaseline.lean) > "$TMP/bl-native.tsv" 2>&1
(cd "$WF" && FLOWTRACT_NATIVE=0 lake env lean scripts/PropertyBaseline.lean) > "$TMP/bl-interp.tsv" 2>&1
cmp "$TMP/bl-native.tsv" "$TMP/bl-interp.tsv" > "$OUT" 2>&1 && echo "identical" >> "$OUT"; g=$?
check P14a 0 "identical" "native and interpreted baseline generation are byte-identical" "$g"
printf 'def extraTool : Nat := 0\n' > "$WF/FlowtractTools/Extra.lean"
(cd "$WF" && ftool scripts/PropertyCheck.lean) > "$OUT" 2>&1; g=$?
check N14a 2 "differ from the native list" "a tools module outside the native list: no silent fallback" "$g"
rm "$WF/FlowtractTools/Extra.lean"
cp "$WF/FlowtractTools/Fingerprint.lean" "$TMP/Fingerprint.bak"
sed -i 's/^def serStr (s : String) : String := s!"{s.utf8ByteSize}:{s}"$/def serStr (s : String) : String := s!"{s.utf8ByteSize};{s}"/' "$WF/FlowtractTools/Fingerprint.lean"
grep -q 'utf8ByteSize};{s}' "$WF/FlowtractTools/Fingerprint.lean" || echo "    (tooling edit not applied)"
g=$(pc "$B0"); check N14b 1 "FAILED" "a changed tooling source is rebuilt natively before use (no stale native code)" "$g"
cp "$TMP/Fingerprint.bak" "$WF/FlowtractTools/Fingerprint.lean"; build

echo "== F0.1 OPT-01 frozen copies: faithful to their Git source commits and minimal (scripts/FrozenCheck.sh)"
fz() { (cd "$WF" && FLOWTRACT_GIT_REPO="$REPO" bash scripts/FrozenCheck.sh "$TMP/frozen") > "$OUT" 2>&1; echo $?; }
g=$(fz); check P15 0 "FROZEN CHECK: PASS" "frozen copies identical to their source commits and minimal" "$g"
cp "$WF/Flowtract/Regression/V03.lean" "$TMP/V03.bak"
printf '\nnamespace Flowtract.V03\ndef tamperedExtra : Nat := 0\nend Flowtract.V03\n' >> "$WF/Flowtract/Regression/V03.lean"; build
g=$(fz); check N15a 1 "Flowtract.tamperedExtra	MISSING" "a declaration absent from the source commit is rejected" "$g"
grep -q "not minimal" "$OUT" || { echo "    (minimality not reported)"; FAILS=$((FAILS+1)); }
cp "$TMP/V03.bak" "$WF/Flowtract/Regression/V03.lean"
sed -i 's/^  a.kernelChecked && a.noSorryOrAdmit && a.onlyAllowedAxioms && a.independentRecheck$/  a.noSorryOrAdmit \&\& a.kernelChecked \&\& a.onlyAllowedAxioms \&\& a.independentRecheck/' "$WF/Flowtract/Regression/V03.lean"
grep -q '^  a.noSorryOrAdmit && a.kernelChecked' "$WF/Flowtract/Regression/V03.lean" || echo "    (frozen edit not applied)"
build; g=$(fz); check N15b 1 "Flowtract.Regression.V03 differs from 2d47d36" "a changed frozen definition (still elaborating) is rejected" "$g"
cp "$TMP/V03.bak" "$WF/Flowtract/Regression/V03.lean"; build
cp "$WF/regression/frozen.tsv" "$TMP/frozen.bak"; sed -i '/^Flowtract.Regression.V05/d' "$WF/regression/frozen.tsv"
g=$(fz); check N15c 1 "manifest .* differs from frozen modules" "a frozen module missing from the manifest" "$g"
cp "$TMP/frozen.bak" "$WF/regression/frozen.tsv"
sed -i 's/^\(Flowtract.Regression.V04\tFlowtract.V04\t\).*/\12d47d36bf81908818909df82bb299f8526c6e114/' "$WF/regression/frozen.tsv"
g=$(fz); check N15d 1 "Flowtract.Regression.V04 differs from 2d47d36" "a frozen module bound to the wrong source commit" "$g"
cp "$TMP/frozen.bak" "$WF/regression/frozen.tsv"

echo "== F0.1 follow-up: scratch directories are never deleted blindly (scripts/lib/scratch.sh)"
SG="$TMP/scratch-guard"; rm -rf "$SG"; mkdir -p "$SG/user"; echo precious > "$SG/user/data.txt"
(cd "$WF" && bash scripts/verify.sh daily "$SG/user") > "$OUT" 2>&1; g=$?
check N16a 2 "is not a Flowtract scratch directory" "verify.sh refuses an existing non-empty directory without the marker" "$g"
[ "$(cat "$SG/user/data.txt" 2>/dev/null)" = precious ] || { echo "    (user data was deleted)"; FAILS=$((FAILS+1)); }
(cd "$WF" && FLOWTRACT_GATE_TMP="$SG/user" bash scripts/gate.sh technical) > "$OUT" 2>&1; g=$?
check N16b 2 "is not a Flowtract scratch directory" "gate.sh refuses the same directory" "$g"
(cd "$FORMAL" && bash scripts/BaselineReproduce.sh v0.6 "$SG/user") > "$OUT" 2>&1; g=$?
check N16c 2 "is not a Flowtract scratch directory" "BaselineReproduce.sh refuses the same directory" "$g"
[ "$(cat "$SG/user/data.txt" 2>/dev/null)" = precious ] || { echo "    (user data was deleted)"; FAILS=$((FAILS+1)); }
(source "$FORMAL/scripts/lib/scratch.sh"; scratch_reset "$SG/new" && echo x > "$SG/new/old" && scratch_reset "$SG/new" && [ ! -e "$SG/new/old" ] && [ -f "$SG/new/.flowtract-scratch" ] && echo "scratch reset ok") > "$OUT" 2>&1; g=$?
check P16 0 "scratch reset ok" "a new directory is claimed, marked and may then be emptied" "$g"

echo "== controls: $N cases, $FAILS failed"
[ "$FAILS" = 0 ]
