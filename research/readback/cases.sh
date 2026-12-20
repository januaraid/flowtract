#!/usr/bin/env bash
# Reads the constructed propositions of ReadbackCases with the product's generator
# (flowtract-readings of formal/) and prints every reading. Ends with exit code 1 if two
# propositions that cases/must-differ.txt lists as a pair have the same text.
# formal/ must be built already (lake build flowtract-readings in formal/).
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
root="$(cd "$here/../.." && pwd)"
cd "$here"
lake build ReadbackCases
roots=()
for m in ReadbackCases ReadbackCases.Contrast ReadbackCases.Env ReadbackCases.Fourth ReadbackCases.Inst \
    ReadbackCases.Notation ReadbackCases.PrivA ReadbackCases.PrivB ReadbackCases.Rb13 ReadbackCases.Third \
    ReadbackCases.Rev ReadbackCases.RevStd ReadbackCases.RevNoStd \
    ReadbackCases.Rv2 ReadbackCases.Rv3 ReadbackCases.Rv4 ReadbackCases.Rv5 ReadbackCases.Rv6 ReadbackCases.Rv7 \
    ReadbackCases.RevDeep ReadbackCases.RevC2 ReadbackCases.RevC3 ReadbackCases.RevC4a ReadbackCases.RevC4b \
    ReadbackCases.RevC5 ReadbackCases.RevC6 ReadbackCases.Vocab ReadbackCases.Columns \
    ReadbackCases.Nested; do
  roots+=(--root "$m")
done
cd "$root/formal"
lake env "$root/formal/.lake/build/bin/flowtract-readings" \
  --lib "$here/.lake/build/lib/lean" --path "$root/formal/.lake/build/lib/lean" \
  "${roots[@]}" --must-differ "$here/cases/must-differ.txt" --all "$@"
