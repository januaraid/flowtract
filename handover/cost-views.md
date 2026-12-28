# Work order

Prove, for the definitions the product really runs, that the check of nested views keeps no more names per view than there are names in all.

Read first: `CLAUDE.md`, `research/cost-model/README.md` (chapters 1, 3, 7, 8; row 1 of the table in chapter 8), `research/cost-model/OnFlowtract` (`Unfolded`: `doubles`, `kept_small`), `docs/lean-spec-conventions.md`. The product definitions: `momentsInBy` and what it calls and what calls it (search in `formal/Flowtract`).

What is wanted: `kept_small` ASSUMES that the lists already kept lie within the names in all. Prove that assumption along the real computation, from the first view on, so that the final theorem has no unnamed or undischarged hypothesis and speaks about the function that `Translate.step` runs (state the chain from `step` to it). Look also for functions beside it that hold or build the same information in an expanded form (the earlier regression came from a second function next to the proved one, chapter 7): list them, and cover them or say why not.

Place: in `formal/`, next to the function. If the function has to be changed for the proof, the new one must be proved equal, and nothing the product answers may change. Do not list the theorem under a requirement unless a requirement says it.

Also record, for a decision about whether such proofs are worth it: lines of proof, how many attempts, what made it hard, how fragile it is: try two plausible harmless refactorings and one harmful change of the function, say which break the build, and undo them.

Done means: `lake build` of the six usual targets in `formal/` (`Flowtract.Traceability.Open Flowtract flowtract-model flowtract-read flowtract-translate flowtract-verify`) and `bash formal/scripts/verify.sh commit` pass; the branch `wip/d20-cost-views` is pushed; your last message says in at most 15 lines what is proved, under which premises, what is not, the effort, and exact commit and commands with exit codes.

## Background and constraints

Flowtract (public repository) verifies formally that compiled SQL of Dataform/dbt satisfies a Lean specification; `formal/Flowtract` is the specification and the executable definitions run in the product. A study showed that growth of size or work can be stated as ordinary Lean theorems about the running code. Three trial cases are now carried out to decide whether to keep the method; this is the first, two sister sessions do the script round trip and the dbt ephemeral models. Start from the current `main` (c3907e52 or later). Branch only: `wip/d20-cost-views`; never push to `main`, no pull request, no tags, no force push, no change of repository settings. Commit in small green steps as januaraid <3210994+januaraid@users.noreply.github.com>, messages end with `Co-Authored-By: Claude Opus 5.6 <noreply@anthropic.com>`. Everything pushed is public: no personal data, no real project data, only invented examples. No sorry, admit, new axioms, no weakening of existing theorems, no edits of `CLAUDE.md`, `docs/approvals.md`, `docs/completion-plan.md`. No connection to BigQuery. Do not try to message other sessions or a computer; the final message is read by the coordinator. Decide technical questions yourself and record them as the implementer's decisions; never describe anything as approved by the owner.
