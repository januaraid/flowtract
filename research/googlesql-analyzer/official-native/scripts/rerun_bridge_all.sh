#!/usr/bin/env bash
# All byte comparisons of this directory in one go (bridge_native against the module answers saved by
# redivis_requests.mjs). Writes results/bridge-*.json and results/bridge-*.hashes.tsv.
# usage: rerun_bridge_all.sh <work dir> <research/googlesql-analyzer> <dir holding the outputs of redivis_requests.mjs>
#   expected sub-directories of the third argument (each with req/ and resp/):
#     nreq_corpus nreq_probes tz_red        redivis v0.3.0 module (2026.10.3), default time zone UTC
#     own12_corpus own12_probes tz_own      module built here (2026.12.2), default time zone UTC
#     tz_own_tokyo tz_own_la                module built here, default time zone Asia/Tokyo / America/Los_Angeles
#     corpus_nofold probes_nofold tz_nofold module built here with FT_NO_FOLD=1 (against bridge_native built the same way)
set -euo pipefail
W="$1"; R="$(realpath "$2")"; S="$(realpath "$3")"; RS="$R/official-native/results"; H="$(dirname "$0")"
b() { bash "$H/run_bridge.sh" "$W" "$1" "$2" "$S/$2" "$RS/$3" | grep -v '^   ' ; }
b 2026.10.3 nreq_corpus  bridge-native-vs-redivis.corpus.json
b 2026.10.3 nreq_probes  bridge-native-vs-redivis.probes.json
b 2026.10.3 tz_red       bridge-native-vs-redivis.probes-tz.json
b 2026.12.2 own12_corpus bridge-native-vs-own-wasm-2026.12.2.corpus.json
b 2026.12.2 own12_probes bridge-native-vs-own-wasm-2026.12.2.probes.json
b 2026.12.2 tz_own       bridge-native-vs-own-wasm-2026.12.2.probes-tz.json
b 2026.12.2 tz_own_tokyo bridge-native-vs-own-wasm-2026.12.2.probes-tz.default-Asia-Tokyo.json
b 2026.12.2 tz_own_la    bridge-native-vs-own-wasm-2026.12.2.probes-tz.default-America-Los_Angeles.json
b 2026.12.2_nofold corpus_nofold bridge-native-vs-own-wasm-2026.12.2.corpus.fold-off.json
b 2026.12.2_nofold probes_nofold bridge-native-vs-own-wasm-2026.12.2.probes.fold-off.json
b 2026.12.2_nofold tz_nofold     bridge-native-vs-own-wasm-2026.12.2.probes-tz.fold-off.json
