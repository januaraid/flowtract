#!/usr/bin/env bash
# Builds the prototype and writes the readings of both corpora to <repository>/out/readback.
# The formal package and the fixture project must be built already (lake build in formal/
# and in testdata/shop/dataform/flowtract).
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
root="$(cd "$here/../.." && pwd)"
cd "$here"
lake build readback
shop="$root/testdata/shop/dataform/flowtract"
lake exe readback \
  --formal-lib "$root/formal/.lake/build/lib/lean" \
  --project-lib "$shop/.lake/build/lib/lean" \
  --project-module Shop.Requirements --project-module Shop.Goals \
  --project-module Shop.PipelineTest.Requirements --project-module Shop.PipelineTest.Goals \
  --project-module Shop.CounterexampleTest.Requirements --project-module Shop.CounterexampleTest.Goals \
  --out "$root/out/readback" "$@"
