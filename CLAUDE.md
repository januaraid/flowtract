# Flowtract development rules

## Mission
Reduce Dataform/dbt BigQuery delivery effort without weakening quality. Target hypothesis: 50% total effort reduction, not measured. No disposable PoC; incremental production-quality implementation.

## Authority
Read docs/requirements.md (v0.4), docs/concept.md (historical research), docs/formal-spec-review-v0.1.md and formal/draft/PipelineSpec.lean. Later requirements override historical concept. D01–D07 approved; individual details and Lean draft are not fully approved. Human owner approves changes; ChatGPT performs independent design review. Do not silently alter approved requirements, assumptions, observation boundaries or acceptance rules. Record proposed changes and unresolved questions. Japanese reports; English code and identifiers.

## Safety and correctness
- Verify final table and transitive dependencies from official CLI compiled artifacts; never infer absent semantics.
- Separate source/IR semantics; prove preservation, not circular definitions. Model bags, NULL, three-valued logic, type bounds, errors, nondeterminism, state and context. No upfront product exclusion, but unsupported cases fail closed.
- No sorry/admit, unapproved axioms or unsafe proof shortcuts in accepted evidence. Audit dependencies and recheck independently of AI. Distinguish proof, conditional, refuted, unknown, unsupported and error; separate release policy, runtime assumption checks and test replacement.
- Approval and evidence bind exact inputs, dependencies, versions, context and snapshots. No vacuous success, missing required obligations, stale evidence, or silent weakening.
- AI is optional and replaceable; no external transmission of company SQL, schemas, data or credentials without permission. Treat supplied Lean/SQL/HTML as untrusted. No production writes.
- Rust pure core vs I/O shell; evaluate Aeneas suitability and record boundaries, not assume full Rust verification.
- Separate business requirement repositories supported. Persist all active requirements, support delta and equivalence with approved observation scope.
- No external publishing, company assets or license decision until owner approves.

## Workflow
First complete the task in docs/first-task.md. Do not start product implementation before formal specification review approval. Use Git locally; no push without authorization. Report concrete commands, exit codes, proof audit, remaining gaps and exact commit. Do not claim validation you did not perform.
