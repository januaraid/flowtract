#!/usr/bin/env bash
# Builds the prototype and writes the readings of both corpora and of the constructed test
# cases to <repository>/out/readback. Ends with exit code 1 if two propositions that
# cases/must-differ.txt lists as a pair have the same reading in any form.
# The formal package and the fixture project must be built already (lake build in formal/
# and in testdata/shop/dataform/flowtract).
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
root="$(cd "$here/../.." && pwd)"
cd "$here"
lake build readback ReadbackCases
shop="$root/testdata/shop/dataform/flowtract"
lake exe readback \
  --formal-lib "$root/formal/.lake/build/lib/lean" \
  --project-lib "$shop/.lake/build/lib/lean" \
  --project-module Shop.Requirements --project-module Shop.Goals \
  --project-module Shop.PipelineTest.Requirements --project-module Shop.PipelineTest.Goals \
  --project-module Shop.CounterexampleTest.Requirements --project-module Shop.CounterexampleTest.Goals \
  --cases-lib "$here/.lake/build/lib/lean" --cases-module ReadbackCases --cases-module ReadbackCases.Third \
  --cases-module ReadbackCases.PrivA --cases-module ReadbackCases.PrivB --cases-module ReadbackCases.Inst \
  --cases-module ReadbackCases.Fourth --cases-module ReadbackCases.Notation \
  --must-differ "$here/cases/must-differ.txt" \
  --out "$root/out/readback" "$@"
