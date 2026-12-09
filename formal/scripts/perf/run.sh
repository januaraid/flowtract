#!/usr/bin/env bash
# OPT-03: measure the verification stages (Windows; wall, CPU, peak memory via a Job object).
# Usage (from formal/): bash scripts/perf/run.sh <out.tsv> <tmpdir> [stage...]
set -uo pipefail
cd "$(dirname "$0")/../.."
OUT="$1"; TMP="$2"; shift 2
STAGES="${*:-build-clean build-noop fingerprint axiom-audit rv-regression ledger-history property-check obligation-check baseline-repro leanchecker leanexport nanoda controls before before2}"
mp() { if command -v cygpath >/dev/null 2>&1; then cygpath -w "$1"; else echo "$1"; fi; }
[ -f "$OUT" ] || printf 'stage\texit\twall_s\tcpu_user_s\tcpu_kernel_s\tpeak_job_MiB\tpeak_process_MiB\n' > "$OUT"
for s in $STAGES; do
  powershell -NoProfile -ExecutionPolicy Bypass -File "$(mp scripts/perf/measure.ps1)" -Name "$s" \
    -Command "cd '$(pwd)' && bash scripts/perf/stage.sh $s '$TMP'" -Out "$(mp "$OUT")" >/dev/null
  tail -1 "$OUT"
done
