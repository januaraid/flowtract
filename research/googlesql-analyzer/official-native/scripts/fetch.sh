#!/usr/bin/env bash
# Fetch the official pre-built execute_query (Linux x86_64) of two release tags. usage: fetch.sh <bin dir>
set -euo pipefail
mkdir -p "$1"; cd "$1"
for V in 2026.10.3 2026.12.2; do
  [ -f "execute_query_$V" ] || curl -fsSL -o "execute_query_$V" "https://github.com/google/googlesql/releases/download/$V/execute_query_linux"
  chmod +x "execute_query_$V"
done
ls -l execute_query_*; sha256sum execute_query_*
