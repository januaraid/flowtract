#!/usr/bin/env bash
# Give the request bytes written by redivis_requests.mjs to bridge_native and compare its answers byte by byte
# with the answers of the WebAssembly module.
# usage: run_bridge.sh <work dir> <googlesql tag> <name> <dir written by redivis_requests.mjs (req/, resp/)> <out.json>
set -euo pipefail
W="$(realpath "$1")"; TAG="$2"; N="$3"; SRC="$4"; OUT="$5"
D="$W/bridge/$N"; rm -rf "$D"; mkdir -p "$D"
cp -r "$SRC/req" "$D/req"; cp -r "$SRC/resp" "$D/wasm"
/usr/bin/time -f "bridge_native $N: wall %es maxrss %MKB" "$W/bin/bridge_native_$TAG" "$D/req" "$D/native"
"$W/bin/bridge_native_$TAG" "$D/req" "$D/native2" > /dev/null
diff -r "$D/native" "$D/native2" > /dev/null && echo "two runs of bridge_native: byte-identical"
python3 "$(dirname "$0")/compare_bridge.py" "$N: bridge_native $TAG (A) vs WebAssembly module (B)" "$D/req" "$D/native" "$D/wasm" "$OUT"
