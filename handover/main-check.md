# Work order

Run on the current `main` the checks that were not run after the last large merges, repair nothing, and report exactly what holds and what does not.

Read first: `CLAUDE.md` (section Verification), `docs/check-inventory.md`, the head comments of the scripts.

1. `bash formal/scripts/verify.sh phase`: build, audit, the independent kernel replays (leanchecker, nanoda). Record per stage pass/fail, time and peak memory. If a stage cannot run in your environment (a tool missing, memory), say so; it is then NOT passed.
2. Build of the fixtures against this `main`: every Lean project under `testdata/shop` (Dataform, dbt, contracts and the others there; the Mathlib one only if it can be fetched). A proof that no longer compiles, or a generated `Goals.lean` that differs from what the product generates now, is a finding: name file, theorem, and the commit of `main` that changed what it rests on.
3. If the analyzer module can be obtained by the committed recipe or a workflow artifact with the pinned SHA-256 (`analyzer/bundle.sha256`), build the command line with it and run, in parallel where they are independent, `scripts/check_read.py`, `check_translate.py`, `check_verify.py`, `check_counterexample.py`, `check_saved_results.py` as `CLAUDE.md` describes; otherwise run those that need no module and list the others as not run. A difference is a finding, never a reason to change an expectation.
4. Look at which saved results, generated tables and documents are stale against this `main` and list them (another worker regenerates them).

Change no file of the specification and no expectation. Commit nothing except, if useful, a plain report in your last message. Done means: a table per check (passed, failed, not run with the reason), the commit that was checked, commands with exit codes, the findings with the smallest reproduction; at most 40 lines.

## Background and constraints

Flowtract (public repository) verifies formally that compiled SQL of Dataform/dbt satisfies a Lean specification. In the current phase several branches were merged into `main` with only the full build, the audit and the commit checks run; the slower checks were postponed on purpose and are now moved to a cloud session because the local computer is short of memory. `main` is at c3907e52 or later: fix the commit at the beginning and check exactly that one. Never push to `main`, no pull request, no tags, no workflow runs that publish, no change of repository settings. No connection to BigQuery. Everything that is pushed is public; there is normally nothing to push here. A check that did not run, stopped, or ran on other content is not a pass and must be called that. Do not try to message other sessions or a computer; the final message is read by the coordinator.
