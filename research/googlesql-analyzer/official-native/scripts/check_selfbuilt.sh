#!/usr/bin/env bash
# Is the execute_query built here from source the same file as the downloaded release binary?
# usage: check_selfbuilt.sh <downloaded release binary> <self-built binary>      (prints sizes, sha256, verdict)
set -euo pipefail
A="$1"; B="$2"
sa=$(sha256sum "$A" | cut -c1-64); sb=$(sha256sum "$B" | cut -c1-64)
echo "release    bytes=$(stat -c %s "$A") sha256=$sa"
echo "self-built bytes=$(stat -c %s "$B") sha256=$sb"
if cmp -s "$A" "$B"; then echo "IDENTICAL (cmp: no differing byte)"; else echo "DIFFERENT"; cmp "$A" "$B" | head -1 | sed 's#^.* differ#first difference#'; exit 1; fi
