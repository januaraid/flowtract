#!/usr/bin/env bash
# SUPERSEDED by ../../official-native/scripts (the session that was actually run). Kept as a record.
# Two assumptions below turned out to be WRONG for execute_query: it cannot create a table under a
# multi-part name (only ONE name per CREATE TABLE), and --mode=analyze does not accept
# --sql_mode=script. The probe about ICU case folding found no difference (the official native
# binary does not fold non-ASCII case either). See ../../official-native/README.md.
# NOT RUN by this investigation. Proposed first session on WSL2 / Ubuntu 22.04 (x86_64).
# Goal: results of the OFFICIAL binaries on the same corpus, to compare with the two WebAssembly builds.
# usage: wsl_next.sh <corpus dir> <work dir>
set -euo pipefail
CORPUS="$(realpath "$1")"; WORK="$(realpath -m "$2")"; mkdir -p "$WORK"; cd "$WORK"

# 0. prerequisites named by the official README (pre-built binaries "require GCC-9+ and tzdata")
#    sudo apt-get update && sudo apt-get install -y tzdata curl python3 ca-certificates

# 1. official pre-built execute_query (Linux x86_64). 2026.12.2 = latest; 2026.10.3 = the release the
#    Emscripten build (redivis v0.3.0) was made from, for a like-for-like comparison.
for V in 2026.12.2 2026.10.3; do
  [ -f "execute_query_$V" ] || curl -fsSL -o "execute_query_$V" "https://github.com/google/googlesql/releases/download/$V/execute_query_linux"
  chmod +x "execute_query_$V"; sha256sum "execute_query_$V"
done
./execute_query_2026.12.2 --mode=analyze --product_mode=external 'SELECT 1 + 1.5 AS x' || true
./execute_query_2026.12.2 --helpfull 2>&1 | grep -A12 -E 'enabled_language_features|sql_mode|table_spec' | head -80 || true

# 2. catalog: execute_query has no schema-file flag for plain tables (--table_spec is for proto/csv value
#    tables); its documented way is DDL in the same script: CREATE TABLE defines a table, CREATE FUNCTION a UDF.
#    TO CHECK FIRST: whether CREATE TABLE accepts a quoted dotted name and a three-part path, and whether
#    a later `p.d.t` reference finds it (name_path handling of ApplyCreateTableStmt).
python3 - "$CORPUS" > prelude.sql <<'PY'
import json, sys
s = json.load(open(sys.argv[1] + '/schema.json'))
P = s['project']
for t in s['tables']:
    cols = ', '.join('`%s` %s' % (c['name'], c['type']) for c in t['columns'])
    print('CREATE TABLE `%s.%s.%s` (%s);' % (P, t['dataset'], t['name'], cols))
for f in s.get('functions', []):
    args = ', '.join('%s %s' % (a['name'], a['type']) for a in f['arguments'])
    print('CREATE FUNCTION `%s.%s.%s`(%s) RETURNS %s AS (%s);' % (P, f['dataset'], f['name'], args, f['returns'], f['body']))
PY

# 3. one run per case and version: Resolved AST as text (ASCII tree), exit code, stderr
for V in 2026.12.2 2026.10.3; do
  mkdir -p "out_$V"
  for f in "$CORPUS"/cases/*.sql; do
    n="$(basename "$f" .sql)"
    cat prelude.sql "$f" > case.sql
    set +e
    "./execute_query_$V" --mode=analyze --catalog=none --product_mode=external \
        --enabled_language_features=MAXIMUM --sql_mode=script --use_box_glyphs=false \
        --sql_file=case.sql > "out_$V/$n.out" 2> "out_$V/$n.err"
    echo "$n $?" >> "out_$V/exit_codes.txt"
    set -e
  done
done
# determinism: run step 3 twice into different directories and `diff -r`.
# If --sql_mode=script does not print the analysis of each statement, fall back to --sql_mode=query
# with the statements separated by ';' (the tool processes a multi-statement input in order).

# 4. things only the official native build can answer (the WASM builds stub or replace them):
#    - default time zone: TIMESTAMP '2026-01-01 00:00:00' folds to 08:00 UTC (America/Los_Angeles default)
#      unless the default time zone is set; execute_query has no flag for it -> note what it prints.
#    - non-ASCII identifiers: SELECT s.`ä` FROM (SELECT STRUCT(1 AS `Ä`) AS s)   (ICU NFKC case folding)
#    - SELECT COLLATE('a', 'und:ci') = 'A'    (function missing in both WASM runs under MAXIMUM features)

# 5. proto-serialised Resolved AST from the official source: build the local gRPC service (long: Bazel,
#    tens of GB of cache, 30-90 min cold) and call Analyze with the same AnalyzeRequest bytes the Node
#    prototype builds:   sudo apt-get install -y build-essential default-jdk python3 git
#      curl -fsSL -o bazelisk https://github.com/bazelbuild/bazelisk/releases/latest/download/bazelisk-linux-amd64 && chmod +x bazelisk
#      git clone --depth 1 --branch 2026.12.2 https://github.com/google/googlesql.git && cd googlesql
#      ../bazelisk build -c opt //googlesql/tools/execute_query:execute_query //googlesql/local_service:local_service_grpc
#    Record: wall time, peak memory (/usr/bin/time -v), size of ~/.cache/bazel, size of the binaries.
