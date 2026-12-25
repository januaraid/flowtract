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
# Every module, one process each, one after another: given two modules in one process (a name that begins the names of
# others is enough), leanchecker of Lean 4.36.0 crashes (Windows and Linux; whatever the stack and the number of threads); four
# processes at once ran out of a memory limit of 16 GB. A crash or a missing module ends the script with an error.
find Principles -name '*.lean' | sed 's/\.lean$//; s#/#.#g' | sort | xargs -I M lake env leanchecker M
echo "VERIFY principles: PASS"
