#!/usr/bin/env bash
# usage: run_all.sh <work dir with bin/> <repo research dir> <out dir>
set -euo pipefail
W="$(realpath "$1")"; R="$(realpath "$2")"; O="$(realpath -m "$3")"; mkdir -p "$O"
RUN="python3 $R/official-native/scripts/run_corpus.py"
for V in 2026.10.3 2026.12.2; do
  B="$W/bin/execute_query_$V"
  /usr/bin/time -f "$V wall=%es maxrss=%MKB" $RUN "$B" "$R/corpus" "$O/results.native-$V.json" --label "$V" --ast-dir "$O/ast-$V"
  $RUN "$B" "$R/corpus" "$O/results.native-$V.rewritten-paths.json" --label "$V" --rewrite-paths
  $RUN "$B" "$R/official-native/probes" "$O/probes.native-$V.json" --label "$V"
  $RUN "$B" "$R/official-native/probes" "$O/probes.native-$V.utc-script.json" --label "$V" --utc-script
done
