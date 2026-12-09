# Strict evaluation of gate inputs (sourced). F0-RV-12, hardened in F0.1 / OPT-06.
#
#   gate_eval <technical|approved> <resultDir> <registryFile> [partial]
#
# <resultDir> holds, for each check, `<name>.out` (its output) and `<name>.rc` (its exit code):
#   ledger            scripts/LedgerHistory.sh                      (not in partial mode)
#   pc                scripts/PropertyCheck.lean
#   repro-<id>        scripts/BaselineReproduce.sh <id>, for EVERY id of <registryFile>
#                                                                   (not in partial mode)
#   oc                scripts/ObligationCheck.lean
# Fail closed: a missing file, a non-zero or unreadable exit code, a missing, duplicated or
# malformed `TECHNICAL: PASS` / `APPROVAL: COMPLETE|PENDING n` line, a pending count that
# differs from the number of listed pending items, an empty registry, or a reproduction
# without exactly one `reproduction: OK` line is a TECHNICAL FAILURE (exit 1), never success.
# Exit: 0 pass (technical: technical pass; approved: technical pass and no pending approval),
#       3 approved mode, technical pass but approvals pending, 1 technical failure.
gate_eval() {
  local mode="$1" d="$2" reg="$3" partial="${4:-}" tech=0 pend=0 n k ids id want got pre=""
  [ "$partial" = partial ] && pre="PARTIAL "
  ge_ok() { # name -> result files present and exit code exactly 0
    if [ ! -f "$d/$1.out" ] || [ ! -f "$d/$1.rc" ]; then echo "gate input: missing result of $1"; return 1; fi
    local rc; rc="$(tr -d ' \r\n' < "$d/$1.rc")"
    if [ "$rc" != 0 ]; then echo "gate input: $1 failed (exit ${rc:-unreadable})"; grep -A30 "FAILED" "$d/$1.out" | head -30; return 1; fi
  }
  ge_checker() { # name -> strict result lines of PropertyCheck / ObligationCheck; prints pending count
    local t a p
    ge_ok "$1" >&2 || return 1
    t="$(tr -d '\r' < "$d/$1.out" | grep -c '^TECHNICAL: ' || true)"
    if [ "$t" != 1 ] || [ "$(tr -d '\r' < "$d/$1.out" | grep -cx 'TECHNICAL: PASS' || true)" != 1 ]; then
      echo "gate input: $1 has no unique 'TECHNICAL: PASS' line" >&2; return 1; fi
    a="$(tr -d '\r' < "$d/$1.out" | grep '^APPROVAL: ' || true)"
    if [ "$(printf '%s' "$a" | grep -c '' || true)" != 1 ]; then echo "gate input: $1 has no unique APPROVAL line" >&2; return 1; fi
    p="$(tr -d '\r' < "$d/$1.out" | grep -c '^pending: ' || true)"
    if [ "$a" = "APPROVAL: COMPLETE" ]; then
      [ "$p" = 0 ] || { echo "gate input: $1 reports COMPLETE but lists $p pending items" >&2; return 1; }
      echo 0
    elif [[ "$a" =~ ^APPROVAL:\ PENDING\ ([1-9][0-9]*)$ ]]; then
      [ "$p" = "${BASH_REMATCH[1]}" ] || { echo "gate input: $1 reports ${BASH_REMATCH[1]} pending but lists $p" >&2; return 1; }
      echo "${BASH_REMATCH[1]}"
    else
      echo "gate input: $1 has a malformed APPROVAL line: $a" >&2; return 1
    fi
  }
  if [ "$partial" != partial ]; then
    if ge_ok ledger; then
      want="$(grep -oE '^FILES="[^"]*"' scripts/LedgerHistory.sh | sed -E 's/^FILES="//; s/"$//' | wc -w)"
      got="$(tr -d '\r' < "$d/ledger.out" | grep -cE '^formal/[^ ]+: [0-9]+ commits checked, append-only$' || true)"
      if [ "$want" = 0 ] || [ "$got" != "$want" ] || grep -q 'LEDGER VIOLATION' "$d/ledger.out"; then
        echo "gate input: ledger history incomplete ($got of $want ledgers append-only)"; tech=1; fi
    else tech=1; fi
    ids="$( { grep -v '^#' "$reg" 2>/dev/null || true; } | tr -d '\r' | grep -v '^[[:space:]]*$' | cut -f1)"
    if [ -z "$ids" ]; then echo "gate input: no registered baseline in $reg"; tech=1; fi
    for id in $ids; do
      if ge_ok "repro-$id"; then
        [ "$(tr -d '\r' < "$d/repro-$id.out" | grep -c '^  reproduction: OK (' || true)" = 1 ] \
          || { echo "gate input: reproduction of $id not confirmed"; tech=1; }
      else tech=1; fi
    done
  fi
  for k in pc oc; do
    if n="$(ge_checker "$k")"; then pend=$((pend + n)); else tech=1; fi
  done
  [ "$partial" = partial ] && echo "PARTIAL GATE (property and obligation checks only; scratch controls; not a gate)"
  if [ "$tech" != 0 ]; then echo "${pre}GATE: TECHNICAL FAILURE (exit 1)"; return 1; fi
  echo "${pre}TECHNICAL: PASS"
  if [ "$pend" = 0 ]; then echo "${pre}APPROVAL: COMPLETE"; else
    echo "${pre}APPROVAL: PENDING $pend"
    tr -d '\r' < "$d/pc.out" | grep -h '^pending: ' | sed 's/^/  /' | head -20
    tr -d '\r' < "$d/oc.out" | grep -h '^pending: ' | sed 's/^/  /' | head -20
  fi
  if [ "$mode" = technical ]; then echo "${pre}GATE technical: PASS (exit 0)"; return 0; fi
  if [ "$pend" = 0 ]; then echo "${pre}GATE approved: PASS (exit 0)"; return 0; fi
  echo "${pre}GATE approved: BLOCKED, $pend approvals pending (exit 3)"; return 3
}
