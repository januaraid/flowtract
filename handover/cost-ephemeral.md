# Work order

Prove, for the definitions the product really runs, that dbt ephemeral models are each resolved once when they are replaced by what they depend on, instead of once per path through the graph.

Read first: `CLAUDE.md`, `research/cost-model/README.md` (chapters 1, 7, 8; row 3 of the table in chapter 8), `docs/lean-spec-conventions.md`, and `formal/Flowtract/Adapter/Dbt.lean` with what it imports (search for ephemeral).

1. Say with the definitions what `main` does today: is the resolution per path (which can double per layer) or per model? Measure an invented manifest with layers of ephemeral models where each reads two of the layer before (for example 5, 10, 15 layers) if the reader can be built in your environment, otherwise with a definition Lean runs.
2. If it still grows with the number of paths: correct it first, with a proof that the resulting dependencies are the same as before for every manifest (order and multiplicity included where anything depends on them), so that nothing the product answers changes. Take care of cycles: today's behaviour for them must stay.
3. State and prove the bound about the function that the reading runs, with no hypothesis that the product does not meet, and state the chain from the reading (`Adapter`) to it.
4. Look for functions beside it that hold or build the same information per path; list them. Row 4 of the same table (comparing each node with all files of the manifest, nearly quadratic) is NOT part of this task; if you see its cause in passing, name it.

Place: in `formal/`, next to the function. Also record, for a decision about whether such proofs are worth it: lines of proof, attempts, what made it hard, how fragile it is: try two plausible harmless refactorings and one harmful change (per path again), say which break the build, and undo them.

Branch `wip/d20-*` of other sessions touch `Adapter/Dbt.lean` too; keep your changes small and name them.

Done means: `lake build` of the six usual targets in `formal/` (`Flowtract.Traceability.Open Flowtract flowtract-model flowtract-read flowtract-translate flowtract-verify`) and `bash formal/scripts/verify.sh commit` pass; the branch `wip/d20-cost-ephemeral` is pushed; your last message says in at most 15 lines what is proved, under which premises, what is not, the measurement with its conditions, the effort, and exact commit and commands with exit codes.

## Background and constraints

Flowtract (public repository) verifies formally that compiled SQL of Dataform/dbt satisfies a Lean specification; `formal/Flowtract` is the specification and the executable definitions run in the product. A study showed that growth of size or work can be stated as ordinary Lean theorems about the running code. Three trial cases are now carried out to decide whether to keep the method; this is the third, two sister sessions do nested views and the script round trip. Start from the current `main` (c3907e52 or later). Branch only: `wip/d20-cost-ephemeral`; never push to `main`, no pull request, no tags, no force push, no change of repository settings. Commit in small green steps as januaraid <3210994+januaraid@users.noreply.github.com>, messages end with `Co-Authored-By: Claude Opus 5.6 <noreply@anthropic.com>`. Everything pushed is public: no personal data, no real project data, only invented examples. No sorry, admit, new axioms, no weakening of existing theorems, no edits of `CLAUDE.md`, `docs/approvals.md`, `docs/completion-plan.md`. No connection to BigQuery. Do not try to message other sessions or a computer; the final message is read by the coordinator. Decide technical questions yourself and record them as the implementer's decisions; never describe anything as approved by the owner.
