#!/usr/bin/env bash
# bash trial/dbt-six/run.sh <flowtract executable> [<model> ...]
# Runs `instruct` and `verify` on the models (all six by default) and prints exit codes and seconds.
# The Lean toolchain has to be on PATH; the answers of the runs go to a temporary directory.
exe=$(realpath "$1") || exit 2; shift
here=$(cd "$(dirname "$0")" && pwd); logs=$(mktemp -d)
[ $# -gt 0 ] || set -- m1_orders m2_customer_days m3_orders_contract m4_days_contract m5_overwrite m6_current_customers
bad=0
for m in "$@"; do
  common=(--framework dbt --dialect googlesql --engine bigquery --project "$here/$m" --compiled "$here/compiled/creation"
    --compiled-incremental "$here/compiled/incremental" --compiled-full-refresh "$here/compiled/full-refresh" --target "flowtract-fixture.staging_mart.$m")
  s=$SECONDS; "$exe" instruct --task prove "${common[@]}" --out "$here/$m/Shop" --overwrite yes > "$logs/$m.instruct" 2>&1; i=$?; a=$((SECONDS - s))
  s=$SECONDS; "$exe" verify "${common[@]}" > "$logs/$m.verify" 2>&1; v=$?
  echo "$m instruct $i (${a}s) verify $v ($((SECONDS - s))s)"
  [ $i = 0 ] && [ $v = 0 ] || bad=1
done
echo "answers: $logs"; exit $bad
