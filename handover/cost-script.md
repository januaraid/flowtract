# Work order

Prove, for the definitions the product really runs, that translating a script does not read the analyzer's answers again and again: the total size of the answers read grows in proportion to the answers, not with the square of their number.

Read first: `CLAUDE.md`, `research/cost-model/README.md` (chapters 1, 2, 7, 8; row 2 of the table in chapter 8), `docs/lean-spec-conventions.md`, and in `formal/Flowtract/Translate` how `step` asks the analyzer in rounds and takes a script up again (search for the round trip in `Step.lean` and the files it imports).

1. Find out what `main` does today: is a script still read from its beginning at every question, or has that been corrected? Say it with the definitions. Measure one invented script at three sizes (for example 50, 100, 200 statements) if the executables can be built in your environment; otherwise count with a definition that Lean runs.
2. If it is still quadratic: correct it first, with a proof that the answer is the same as before for every input (equal function, or `@[csimp]`), so that nothing the product answers changes.
3. State and prove the bound about the function that `step` runs, with no hypothesis that the product does not meet, and state the chain from `step` to it. Choose the measure (size of the answers read) so that it is a property of the result or of a list the function produces, as the study recommends; use the counting monad only if there is no other way.
4. Look for functions beside it that still go through all statements per question; list them.

Place: in `formal/`, next to the function. Also record, for a decision about whether such proofs are worth it: lines of proof, attempts, what made it hard, how fragile it is: try two plausible harmless refactorings and one harmful change (reading from the beginning again), say which break the build, and undo them.

Another session works on what the script reading MEANS (branch `wip/d20-script`, files under `GoogleSql/Tree/Script`); keep your changes of shared files small and name them, so that merging is easy.

Done means: `lake build` of the six usual targets in `formal/` (`Flowtract.Traceability.Open Flowtract flowtract-model flowtract-read flowtract-translate flowtract-verify`) and `bash formal/scripts/verify.sh commit` pass; the branch `wip/d20-cost-script` is pushed; your last message says in at most 15 lines what is proved, under which premises, what is not, the measurement with its conditions, the effort, and exact commit and commands with exit codes.

## Background and constraints

Flowtract (public repository) verifies formally that compiled SQL of Dataform/dbt satisfies a Lean specification; `formal/Flowtract` is the specification and the executable definitions run in the product. A study showed that growth of size or work can be stated as ordinary Lean theorems about the running code. Three trial cases are now carried out to decide whether to keep the method; this is the second, two sister sessions do nested views and dbt ephemeral models. Start from the current `main` (c3907e52 or later). Branch only: `wip/d20-cost-script`; never push to `main`, no pull request, no tags, no force push, no change of repository settings. Commit in small green steps as januaraid <3210994+januaraid@users.noreply.github.com>, messages end with `Co-Authored-By: Claude Opus 5.6 <noreply@anthropic.com>`. Everything pushed is public: no personal data, no real project data, only invented examples. No sorry, admit, new axioms, no weakening of existing theorems, no edits of `CLAUDE.md`, `docs/approvals.md`, `docs/completion-plan.md`. No connection to BigQuery. Do not try to message other sessions or a computer; the final message is read by the coordinator. Decide technical questions yourself and record them as the implementer's decisions; never describe anything as approved by the owner.
