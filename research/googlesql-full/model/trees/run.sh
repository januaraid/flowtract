#!/usr/bin/env bash
# bash trees/run.sh <analyzer bundle dir> <work dir>   (from research/googlesql-full/model)
# Requests for the statements of trees/sql, answers of the pinned analyzer module under Node, compact trees in trees/out.
set -eu
bundle=$1; work=$2
lake build trees < /dev/null
exe=.lake/build/bin/trees; [ -f "$exe" ] || exe=$exe.exe
"$exe" requests "$bundle/flowtract_analyzer.desc" trees/sql "$work/req"
node ../../../analyzer/selftest/run_node.mjs "$bundle/flowtract_analyzer.wasm" "$work/req" "$work/res"
rm -rf trees/out; mkdir trees/out
"$exe" show "$bundle/flowtract_analyzer.desc" "$work/res" trees/out
for f in "$work"/res/*.txt; do [ -e "$f" ] && cp "$f" trees/out/; done
true
