#!/usr/bin/env bash
# Check of the development principles (a project of its own; the product is checked by
# formal/scripts/verify.sh): build, axioms and listed theorems, kernel replay of its modules.
# Exit 0 = every step passed.
set -euo pipefail
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
lake build Principles decide checks
if grep -rnE '\bsorry\b|\badmit\b|^\s*axiom\b|native_decide|\bunsafe\b|debug\.skipKernelTC' Principles; then
  echo "FORBIDDEN TOKEN FOUND"; exit 1
fi
lake env lean scripts/Audit.lean
"$(command -v python || command -v python3)" scripts/decide_cases.py
# One process per module, one after another: four at once ran out of a memory limit of 16 GB, and given two modules at once, leanchecker of Lean 4.36.0 crashed (signal 11) on Windows.
printf 'Principles.%s\n' Statements Structure Decision.Proofs Decision.Table Decision.Report Checks.Proofs Checks.Table Checks.Removed |
  xargs -I M lake env leanchecker M
echo "VERIFY principles: PASS"
