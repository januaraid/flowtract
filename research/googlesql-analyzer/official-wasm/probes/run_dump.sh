#!/usr/bin/env bash
# usage: run_dump.sh <corpus dir> <out dir> [extra gsqldump flags...]
# The wasm-derived analyzer aborts (wasm trap "unreachable") in AnalyzerOptions() when it cannot load
# America/Los_Angeles from a tz database; TZDIR is a guest path = host path relative to the drive root.
R="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
export MSYS2_ENV_CONV_EXCL='TZDIR'
export TZDIR="$(cd "$R/tools/zoneinfo" && pwd | sed -E 's|^/[a-zA-Z]/|/|')"
C="$1"; O="$2"; shift 2
exec "$R/tools/gsqldump.exe" -schema "$C/schema.json" -cases "$C/cases" -cases-json "$C/cases.json" -out "$O" -timing "$O.timing.json" "$@"
