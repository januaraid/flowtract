# Flowtract development rules

## Mission
Reduce Dataform/dbt BigQuery delivery effort without weakening quality. Target hypothesis: 50% total effort reduction, not measured. No disposable PoC; incremental production-quality implementation.

## Authority
Read docs/requirements.md (v0.4), docs/concept.md (historical research), docs/completion-plan.md, docs/formal-review.md and docs/viewer-design.md (viewer detailed design; basic design passed the design review, first screen review failed, second screen review on hold, third screen review failed; §4/§9 screens are superseded once the redesign is approved), docs/viewer-spa-design.md (redesign as a data-driven SPA with mockup docs/mockups/viewer-spa.html; proposal, unapproved, screen design review by the owner pending), docs/lean-spec-conventions.md (how the Lean specification is written for human review; prototype, unapproved) and docs/requirement-structure-inventory.md. The formal specification is formal/Flowtract (Lean); it is the single source of truth, and there is exactly one. Earlier specifications, drafts and verification results live in Git history only. Later requirements override historical concept. D01–D07 approved; individual details and Lean draft are not fully approved. Human owner approves changes; ChatGPT performs independent design review. Do not silently alter approved requirements, assumptions, observation boundaries or acceptance rules. Record proposed changes and unresolved questions. Japanese reports; English code and identifiers.

## Safety and correctness
- Verify final table and transitive dependencies from official CLI compiled artifacts; never infer absent semantics.
- Separate source/IR semantics; prove preservation, not circular definitions. Model bags, NULL, three-valued logic, type bounds, errors, nondeterminism, state and context. No upfront product exclusion, but unsupported cases fail closed.
- No sorry/admit, unapproved axioms or unsafe proof shortcuts in accepted evidence. Audit dependencies and recheck independently of AI. Distinguish proof, conditional, refuted, unknown, unsupported and error; separate release policy, runtime assumption checks and test replacement.
- Approval and evidence bind exact inputs, dependencies, versions, context and snapshots. No vacuous success, missing required obligations, stale evidence, or silent weakening.
- AI is optional and replaceable; no external transmission of company SQL, schemas, data or credentials without permission. Treat supplied Lean/SQL/HTML as untrusted. No production writes.
- Rust pure core vs I/O shell; evaluate Aeneas suitability and record boundaries, not assume full Rust verification.
- Separate business requirement repositories supported. Persist all active requirements, support delta and equivalence with approved observation scope.
- No external publishing, company assets or license decision until owner approves.

## Development principles (owner directive 2026-12-10; they apply to Flowtract's own development)
- What can be proved is guaranteed by proof, not by tests. A defect is prevented from recurring by a general theorem, not by a regression example. No test duplicates a property a general theorem already gives.
- Tests exist only for the trust boundary that proofs do not cover (e.g. the audit script itself), and are kept minimal.
- The object of verification is the current specification. No frozen copies of earlier versions, no re-verification of earlier artifacts, no reproduction of past defects in the working tree: Git has them.
- Specification changes are tracked by Git; the changed propositions and definitions are what the review looks at. The current propositions are not final: a wrong specification is corrected, not protected. Final semantic approval is the owner's, using the review viewer.
- Bridge theorems only where meaning preservation is itself a current requirement.
- Approvals are recorded per commit in docs/approvals.md. Never record an approval the owner did not give.
- Keep the verification infrastructure simple; use Git and Lean as they are. Do not build management or verification mechanisms of our own, also not in order to replace one.
- These principles are about development management. Product features (evidence binding, requirement coverage, delta verification, release gate, ...) are requirements and stay.

## What proofs do not establish (owner directive 2026-12-10)
- Whether a natural-language requirement is the right requirement, and whether its Lean formalization is faithful to it, cannot be guaranteed by formal proof. Both need an independent AI review and the final approval of a human.
- A successful proof never means the specification itself is valid. Do not report it as such.
- State explicitly what only a human can judge, and keep the human review load minimal: everything else is decided by proof or by deterministic checks.
- The formal specification is written to be understood and reviewed by people, not only to be provable: prefer readable statements and definitions.

## AI boundary (design decision 2026-12-10)
- Flowtract does not call an AI. External AI uses the Flowtract CLI to formalize requirements, amend them, write proofs, check products and read machine-readable results. Back-translation, explanation and semantic review are done by people and external AI outside Flowtract; Flowtract neither produces, stores nor checks them.
- The core of Flowtract depends on no particular AI or AI API. SQL-to-Lean translation, generation of proof goals and proof checking are deterministic.
- The CLI gives machine-readable output for humans and AI alike. Skills and prompt templates for external AI are provided later.
- Design principle (owner, 2026-12-10): usability for humans is the viewer's job, usability for AI is the CLI's job. The CLI gives external AI a standard work interface (instructions, templates, schemas, available definitions, machine-readable results, self-description); product-specific skills stay a thin layer over it. AI output is untrusted input; AI never approves; instructions and explanations cannot change propositions, proofs or verdicts. Work item of F4 (docs/completion-plan.md §20.5).

## Scope of responsibility (owner directive 2026-12-10)
- Flowtract does formal verification and the mechanical visualization of formal specifications. It does not manage requirements, approvals or history, and it does not interpret natural language.
- No approval function: no approval state, approver identity or authority, approval history, expiry, or organizational release policy. Approval, authentication and authorization belong to external systems (e.g. GitHub) and to the organization. The gates decide technical conditions only; a pass never means that a requirement is valid, reviewed or organizationally released, and nothing may display it that way.
- No history: only the current requirements are the source of truth. No ledger, no stored earlier versions, no accumulated snapshots. Earlier versions come from Git or any other system; Flowtract analyses, compares and verifies the artifacts it is given. Baseline identification, evidence binding and preservation proofs of delta/equivalence verification stay.
- No dependency on a particular AI, Git, GitHub or approval platform.
- Owner decisions 2026-12-10 (F4 re-review): no organizational release approval and no management of residual-check certificates, but checks a formal proof cannot replace and unconfirmed assumptions are reported. A removed requirement is shown by the comparison; whether the removal is right is decided outside. Work for external AI: four tasks and two product kinds, where proofs include preservation proofs. Owner-decided requirement changes are integrated into the body of docs/requirements.md; only unapproved proposals stay in the proposal document.

## Lean is the only source of truth of requirements (owner decision 2026-12-10; overrides earlier text where they conflict, including the original D07)
- The Lean formal specification is the only source of truth of a requirement. Natural-language input happens in the dialogue with an external AI; Flowtract does not manage how a requirement is arrived at. Purpose, background and remarks may be written as Lean docstrings or comments, optionally. No natural-language requirement file or dialogue history has to be kept.
- Abolished, with their structures, theorems, gate conditions, report items and Rust obligations: keeping the natural-language source text, checking source text against clauses, the correspondence between clauses and Lean propositions, coverage of the source text, management of excluded clauses and of open questions.
- Kept and never weakened: checks of type and structure of Lean propositions, uniqueness of requirement IDs, correspondence of target table and requirement, no requirement of the given set left unverified, identity and binding of requirement, implementation and evidence, management and checking of stated assumptions, rejection of vacuous proofs from contradictory assumptions, soundness of proofs, the guarantees of delta/equivalence verification, the distinction between proof results and data-check results.
- Completeness of the requirements themselves (is a needed requirement missing?) is judged by people with the viewer and external AI. Completeness of verification over a given requirement set is guaranteed mechanically. Never confuse the two.
- AI work packages: unavailable dependency information is never treated as no dependencies; it is reported as a machine-readable diagnostic, and such a package is not complete. The dependency traversal is shared with the catalog (formal/Flowtract/Reach.lean).

## Executable specification runs as Lean (owner decision 2026-12-10, viewer design review V-RV-01; applies to all of Flowtract)
- An executable pure function of the formal specification is run in the product as the Lean definition itself. It is not implemented a second time in Rust with an obligation to agree.
- Lean builds the result (e.g. the display model of the catalog) and hands it to Rust as data; Rust does the CLI, I/O, process control, isolation, data transfer and HTML rendering.
- Rust is chosen for such a function only if the Lean definition is not computable or its measured performance is impractical; the reason is recorded. Never choose a duplicate implementation on a guess. First make the Lean definition fast (a proved-equal implementation, `@[csimp]`).
- The trust boundaries this leaves are stated: execution of compiled Lean code, reading the Lean environment, serialization, HTML rendering, fidelity of external input.
- Untrusted Lean code is never processed where a safe isolation cannot be enforced. `flowtract docs` refuses to run until an isolation mechanism exists; `flowtract-dev` is for Flowtract's own trusted code only and is not a product.

## Purpose of the viewer and reviewable Lean (owner directive 2026-12-10, first screen review)
- The viewer is not a browser of Lean code and proofs. It exists so that a person can understand what a requirement is for, what it is about, what it assumes, what it guarantees, what it does not guarantee, and whether it is incomplete or wrong. Being fluent in Lean is never assumed. Clarity never costs rigor or fidelity.
- The Lean specification is written to be reviewed (docs/lean-spec-conventions.md): propositions that state a requirement directly are told apart from supporting theorems; title, purpose, subject, guarantees, scope, what is not guaranteed and trust boundaries are written in Lean by the author. For Flowtract's own specification these texts are Japanese; the product shows whatever language the user wrote.
- These texts explain the propositions; they are not a second source of truth. Their agreement with the propositions is judged by independent AI review and by people, and is never reported as mechanically guaranteed. The catalog marks what the author wrote and what was extracted mechanically, and shows missing information as not written.
- Technical detail (referenced definitions, dependencies, supporting theorems, axioms, complete form, identities, generated declarations) stays available but is never the centre of the first view.
- Whether the screen review passes is the owner's judgement, never the implementer's.

## Viewer after the second screen review (owner directive 2026-12-11; review on hold)
- The viewer is a document tool for reviewing validity and completeness from business purpose to requirements, propositions, definitions and results: overview first, detail on demand.
- Normal display of a proposition is Lean's standard concise notation (Lean's own pretty printer, no string replacement of our own); source, complete form, dependencies, axioms and identity stay in the detail display.
- Generic hierarchy: project → verification target (final table/view) → optional category → requirement; general requirements without a target; the same requirement ID under different targets is never confused. Display filing is distinct from proof identity. Nothing specific to Flowtract's own specification is hard-coded.
- Purpose tree (purpose → goal → requirement) is optional structured Lean data; structural problems are detected and reported but are never a gate condition. Purpose tree, pipeline structure and Lean dependencies are three different relations. Proved propositions never mean a purpose is achieved or requirements are complete; counts are never shown as an achievement rate.
- Difference: text (split and unified, intraline, folding, navigation) and structure (kinds of change), with directly changed / possibly affected / unconfirmed kept apart and the cause and dependency path shown. A structural difference is not a semantic one; no claim of (in)equivalence without proof; distinct from DELTA/EQUIVALENCE verification; only against an explicitly given baseline.
- Screen: achromatic base, one brand colour, red/green for differences and pass/fail, never colour alone; hierarchy by typography, spacing and folding; no cards, badges or per-concept backgrounds.
- A fictional business sample (samples/sales, with a baseline) is kept for screen review; it contains no real data and shows no fabricated verification result.

## Viewer after the third screen review (owner directive 2026-12-11; review failed)
- Flowtract's own specification is the first real project of the viewer; the fictional sample only shows that several projects and targets work and is not extended.
- Architecture: data-driven SPA. Lean builds the display model; Rust does CLI, I/O, catalog data and site assembly; JavaScript only renders, navigates, searches and filters; no proof, semantic judgement, dependency traversal or difference judgement in the browser. Catalog data (JSON) is separate from the application; a definition is held once and referred to.
- Two outputs from one UI and one data model: a static site (no backend, no routing configuration, works under a sub-path, no external resources, lazy loading per project) and a single HTML file (opens directly, offline). Only data access differs.
- One entry: project selection; only explicitly named projects; catalogs are generated per project and aggregated without re-extracting unchanged projects. No server, database or history.
- Normal and difference display are one catalog; no separate difference catalog. The old per-page HTML renderer is removed, not kept alongside.
- Publishing is never a default action of the CLI; access control belongs to the hosting; hiding in the front end is not access control. Embedded data and JSON are untrusted input (XSS, script-closing strings, URLs, DOM insertion, no external traffic).
- Design principle (owner, third design review): minimise what a person has to check while making explicit what only a person can judge; neither the number of functions nor the amount of information is a goal.
- No search (header, sidebar, project list, full-text index, cross search) in the current scope; navigation is by structure (project → purpose → goal → requirement; project → target → requirement; difference → changed requirement → impact; proposition → definition). Filters a review task needs (only what differs) stay.
- Wording of the requirement view: "conditions to satisfy" (満たすべき条件), not "guarantees"; a stated proposition is not a guaranteed one; "guarantee" is used only for what verification results support. Lean names are not renamed for wording.
- Diagrams are views derived mechanically from the Lean specification, never a second specification: no diagram-only data, no inferred actor, order or flow, no AI interpretation; a conjunction is never drawn as a sequence, a reference never as a data flow; what cannot be drawn stays visible as the proposition. Prototype code (prototypes/diagrams) is not part of the product until approved.
- Stage 1 is design and mockups, stopping at the owner's screen design review; stage 2 (SPA, Flowtract's own purpose tree in Lean, conventions for all 43 requirements) starts only after approval.

## Viewer: requirement catalog
A core function on a par with the verification engine: a catalog of all requirements of a project (comparable to dbt docs), generated by the CLI as self-contained HTML, deterministic, without AI, server or proof. Lean is the only source of truth; per requirement it shows the Lean statement as written and its mechanically extracted logical structure (quantifiers, premises, conclusion, definitions with links), documentation comments if present, assumptions and conclusion, the kind of guarantee (success vs. postcondition), referenced definitions with transitive dependencies, examples if present, proof results, data-check results, the requirement difference and identities; no natural-language description is required per requirement and no AI interpretation or explanation is generated; missing information is shown as not performed or undefined, never guessed. Nothing is hidden or simplified in a way that changes meaning. With a second set of requirement artifacts named by the user it shows the difference (added, changed, removed, changed assumptions and definitions, possibly affected propositions); detecting a dependency change is not a proof of semantic inequivalence. A stored result is shown with what it is about (this requirement and implementation, another implementation, another requirement revision, correspondence unconfirmed, not performed); the catalog can be generated without naming an implementation. In the comparison, unavailable dependency information means impact unconfirmed, never unchanged, and duplicate targets or ambiguous references are never resolved first-wins. No approval operation or state. Formal model: formal/Flowtract/Catalog.lean; implementation belongs to the viewer phase.

## Verification
- While developing: `lake build` in formal/ (incremental) and checks of the changed files. Do not run the phase check during development; on a failure, check the failing part first.
- Before a commit: `bash formal/scripts/verify.sh commit` — build of the whole specification, forbidden tokens, audit (axioms; required theorems of formal/Flowtract/Traceability.lean; status report), self-test of the audit.
- At phase completion, once the deliverable is finished: `bash formal/scripts/verify.sh phase` — commit checks plus independent kernel replays (leanchecker --fresh, nanoda), then report requirement coverage, unproven items and external trust boundaries. Target: under 3 minutes, never by dropping a needed guarantee.
- Never run the same check twice on the same artifact. A change of comments or documents only, which affects neither the formal specification nor the verification settings, does not repeat the phase check (owner decision 2026-12-10).
- A new theorem that establishes a requirement is added to Traceability.lean; a new computable definition the product must implement gets an obligation in formal/Flowtract/Obligations.lean, in the same change.

## Workflow
First complete the task in docs/first-task.md. Do not start product implementation before formal specification review approval. Use Git locally; no push without authorization. Report concrete commands, exit codes, proof audit, remaining gaps and exact commit. Do not claim validation you did not perform.
