#!/usr/bin/env bash
# Run the request bytes saved by redivis_requests.mjs through the module under wasmtime (../wasmtime-harness) and
# compare the answers byte by byte (a) with the answers of bridge_native and (b) with the answers the same
# module gave under Node. Runs wherever the harness was built (the runs recorded here: Windows x86_64).
# usage: run_wasmtime.sh <bridge-wasmtime executable> <module.wasm> <dir with req/ and resp/> <answers of bridge_native>
#                        <new work dir for the answers> <out.json> <label> [<max wasm stack in KiB>]
set -euo pipefail
EXE="$1"; MOD="$2"; SET="$3"; NAT="$4"; OUT="$5"; JSON="$6"; LABEL="$7"; STACK="${8:-}"
H="$(dirname "$0")"; mkdir "$OUT"
"$EXE" "$MOD" "$SET/req" "$OUT" $STACK 2> "$OUT.stderr"
for t in "$OUT"/*.trap.txt; do [ -e "$t" ] && echo "   TRAP $(basename "$t" .trap.txt): $(cat "$t")"; done
python "$H/compare_bridge.py" "$LABEL: bridge_native (A) vs module under wasmtime (B)" "$SET/req" "$NAT" "$OUT" "$JSON" | head -1
python "$H/compare_bridge.py" "$LABEL: module under Node (A) vs module under wasmtime (B)" "$SET/req" "$SET/resp" "$OUT" "${JSON%.json}.node.json" | head -1
