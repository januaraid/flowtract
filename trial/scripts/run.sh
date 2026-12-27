#!/usr/bin/env bash
# run.sh <folder> <instruct|verify> [options]: run a command of flowtract on one case.
# Needs the Lean executables and target/release/flowtract-dev of this checkout, and lake on the PATH.
set -eu
here=$(cd "$(dirname "$0")" && pwd); root=$(cd "$here/../.." && pwd); bin=$root/formal/.lake/build/bin
name=$1; cmd=$2; shift 2
table=$(python3 -c "import json,sys; t=json.load(open(sys.argv[1]))['operations'][0]['target']; print('.'.join((t['database'],t['schema'],t['name'])))" "$here/$name/altered.json")
[ "$cmd" != instruct ] || set -- --task prove --out "$here/$name/lean/Shop" "$@"
exec "$root/target/release/flowtract-dev" "$cmd" --verifier "$bin/flowtract-verify" --generator "$bin/flowtract-model" \
  --framework dataform --dialect googlesql --engine bigquery --project "$here/$name/lean" --compiled "$here/$name/altered.json" --target "$table" "$@"
