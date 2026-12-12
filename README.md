# Flowtract

Formal verification for data pipelines built with Dataform or dbt on BigQuery, using
Lean 4 for requirements and proofs and Rust for the command line.

> **Status: early development. Flowtract cannot verify a pipeline yet.** What exists
> today is the formal specification of the product, written and machine-checked in
> Lean, and a requirement catalog viewer. The verification engine is not implemented.
> See [Current status](#current-status).

## The problem

A data pipeline is a chain of SQL transformations. Whether the final table is right is
usually checked with tests: a test tries some inputs and says nothing about the others.
Tests have to be written, run on every change, reviewed and maintained, and a change in
one model can silently break a table several steps downstream.

Flowtract's aim is to **keep the quality of a data pipeline while reducing the effort
spent on development and verification**. The idea is to state what a final table must
satisfy as a precise proposition, and to prove that the SQL of the whole pipeline
satisfies it for every input that meets the stated assumptions, instead of sampling
inputs with tests.

The size of the effort reduction is a hypothesis. It has not been measured.

## Why Dataform, dbt and BigQuery

Dataform and dbt compile a project into SQL plus an explicit dependency graph. That
compiled output is what actually runs, so it is a well-defined object to reason about:
Flowtract is designed to read the final table and all of its transitive dependencies
from the compiled artifacts of the frameworks' official command lines, and never to
guess at semantics that are not there. BigQuery (GoogleSQL) is the first SQL dialect to
be formalized; anything outside the formalized fragment is rejected, not approximated.

## How it is meant to work

1. **Requirements are Lean propositions.** A requirement on a final table is written in
   Lean 4. The Lean specification is the only source of truth of a requirement; there
   is no separate natural-language requirement document.
2. **SQL is translated deterministically** into a Lean model with a formal semantics
   (bags, NULL and three-valued logic, type bounds, errors, non-determinism).
   Unsupported constructs fail closed.
3. **Proof goals are generated**, not chosen by whoever writes the proof. Proofs and
   counterexamples are written outside Flowtract, by an external AI or by people. A
   proof is accepted only if the Lean kernel checks it against the generated goal, it
   passes an axiom audit, and its assumptions are the stated ones and are satisfiable.
4. **Every formalized condition is verified on every run**, against the whole
   dependency closure of the final table, from the current Lean specification and the
   current compiled artifacts. Nothing is carried over from an earlier run.
5. **The result per proposition is one of three**: proved (with the assumptions it
   rests on), not proved (with the reason), or counterexample (a checked counterexample
   on the formal model). A technical failure is never reported as a counterexample, and
   a verification with no proposition is never reported as a success.
6. **Results identify exact inputs** (specification, implementation, dependencies, tool
   versions) so that evidence that does not belong to the run does not pass.

A separate, auxiliary check is **equivalence verification**: given the old and the new
compiled artifacts, stated assumptions and a stated observation scope, prove that both
versions produce the same observed output. It is meant for refactoring and performance
work and for pipelines that have no specification yet. It never means that a business
requirement is right, and an empty observation scope is not a pass.

### What Flowtract does not do

- **No access to real data.** Flowtract does not connect to BigQuery, runs no check
  queries and handles no database credentials. An assumption that a formal proof cannot
  establish is reported as an assumption to confirm outside, for example with dbt or
  Dataform tests and assertions; Flowtract neither fetches nor manages those results.
- **No judgement about tests.** A passing test is never counted as a proof. Flowtract
  reports what is proved and under which assumptions; whether a test can be dropped
  because of that is decided by the people who own the pipeline.
- **No release decision.** Flowtract reports the technical result of proof checking
  with an exit code and machine-readable output. What a CI system accepts is its own
  decision. Approval, authentication and authorization belong to the systems an
  organization already uses.
- **No history and no version control.** Choosing commits, fetching sources and
  compiling are done by people, CI and dbt/Dataform. Flowtract reads the artifacts it
  is given and keeps no requirement repository, no stored verification results and no
  proof cache.
- **No AI inside.** Flowtract calls no AI and generates no translation, summary or
  explanation.

## Who is responsible for what

| | Responsible for |
|---|---|
| **People** | Whether a purpose, a requirement and its conditions are the *right* ones; whether something is missing; whether an assumption is acceptable; final approval. |
| **External AI** (any model; optional and replaceable) | Drafting Lean propositions from a conversation with people, amending them, writing proofs. Its output is untrusted input and it never approves anything. |
| **Flowtract** | Deterministic work only: translating SQL, generating proof goals, checking proofs and structure, reporting results, and showing the specification mechanically. It calls no AI, interprets no natural language, and manages no approvals or history. |

**What a formal proof does not establish.** A proof shows that an implementation
satisfies a formal proposition. It does not show that the proposition is the right
requirement, nor that the Lean formalization faithfully says what was meant in words.
Those need review by people (supported by an independent AI review, which is not a
mathematical guarantee either). A successful proof never means the specification
itself is valid.

## The requirement catalog

Because the validity of requirements is a human judgement, people need to be able to
read them without being fluent in Lean. The catalog viewer generates one self-contained
HTML page from a Lean project:

- purposes → goals → means → requirements → conditions → formal propositions;
- each proposition in mathematical notation, with the symbols it uses explained, its
  variables and the definitions it refers to opened in place, and the Lean source;
- a comparison with a baseline (what was added, changed, removed, possibly affected);
- conditions that have no formal proposition yet, shown as not formalized;
- facts only: what is written, what is stated formally, what has been checked. No
  ratings, no approval state, nothing inferred or generated by AI.

The page needs no server and no network access and can be opened as a local file. It
shows which revision it was generated from and which revision it is compared with.

The explanatory texts in the catalog are written by the authors of the specification;
their agreement with the propositions is not checked mechanically.

## Current status

Available now:

- The **formal specification of Flowtract itself** in Lean 4 (`formal/Flowtract`): the
  model of requirement verification and of equivalence verification, verdicts, the
  identification of evidence, reports and exit codes, the command-line contract, the
  permitted effects, the work interface for external AI, the catalog, and a first
  fragment of SQL semantics (see [Modules of the specification](#modules-of-the-specification)).
  Theorems in it are checked by the Lean kernel, with no `sorry` and an axiom audit,
  and replayed with independent kernel checkers. These are theorems *about the
  specification's model*, not about a product implementation.
- The **requirement catalog viewer**: `flowtract docs-site` and the development command
  `flowtract-dev catalog`, used on Flowtract's own specification and on a small
  fictional sample (`samples/sales`).

Not implemented:

- The verification engine as a product: reading Dataform/dbt artifacts, translating
  real SQL, generating goals, checking proofs and counterexamples, and reporting. No
  pipeline can be verified today.
- Coverage of GoogleSQL beyond the small formalized fragment.
- The commands `verify` and `equiv`, and the work interface for external AI
  (`describe`, `instruct`, `check`): specified in `formal/Flowtract/Cli.lean`, not
  built.
- `flowtract docs` for arbitrary Lean projects: it refuses to run, because it would
  load untrusted Lean code and the required isolation does not exist yet.

The specification was restructured after the owner's design decisions of 2026-12-12
and is under semantic review; the propositions, the texts in the catalog and the
purpose tree are not final.

### Modules of the specification

| Module (`formal/Flowtract/…`) | Content |
|---|---|
| `Core/`, `Sql/`, `Pipeline`, `Dependency` | Outcomes; GoogleSQL values, source semantics, IR, lowering, typing and the function registry; the pipeline as a composition over the dependency closure of a final table. |
| `Adapter` | From the official compiled artifact of dbt or Dataform to the common graph. |
| `Identity`, `Obligation`, `Verdict` | Identities of specification and implementation, generated proof goals and their meaning, the classification of checked evidence. |
| `Verification`, `Rejections` | Requirement verification (`verify`, `VerifyValid`) and what every sound verification rejects. |
| `Equivalence`, `Preservation` | Equivalence verification of two versions (`equivalent`, `EquivValid`) and what it establishes. |
| `Report`, `Cli`, `Effects`, `Html` | Reports and results (proved / not proved / counterexample), the command-line contract and exit codes, what an operation may do to the outside world, escaping. |
| `Assist` | The work interface for external AI. |
| `Term`, `Catalog`, `Extract`, `Reach`, `Table`, `ReviewModel`, `RequirementDiff` | The requirement catalog: display model, dependencies, the comparison of two sets of requirements. |
| `Traceability`, `Purposes` | The requirements of Flowtract itself with the theorems they cite, and the purpose tree. |
| `TrustBoundary`, `Obligations` | External obligations as explicit hypotheses; proof obligations of the functions implemented in Rust. |

### Commands in the command-line contract

| Command | What it is for | State |
|---|---|---|
| `describe` | Describes the command line itself (operations, options, exit codes, default limits). | specified |
| `instruct` | Gives an external AI the work package of a task (formalize, amend, prove, repair). | specified |
| `check` | Checks a requirement draft or proof evidence without deciding a verification. | specified |
| `verify` | Requirement verification of one final table. | specified |
| `equiv` | Equivalence verification of an old and a new version. | specified |
| `docs` | Catalog data of one project. | refuses to run until isolation exists |
| `docs-site` | Assembles catalog data into one self-contained page. | implemented |

Exit codes of the contract: 0 success, 1 not established, 2 usage error, 3 unusable
input, 4 unsupported, 5 tool failure or interruption by a resource limit.

## Building and generating the catalog

Requirements: [elan](https://github.com/leanprover/elan) (the Lean toolchain is pinned
in `formal/lean-toolchain`), Rust via rustup (pinned in `rust-toolchain.toml`),
Python 3 for the check script. Linux, macOS, or Windows with Git Bash.

```sh
# 1. the specification (Lean checks every proof) and the catalog model generator
cd formal
lake build
lake build flowtract-model
cd ..

# 2. the command line
cargo build --release

# 3. catalog data of Flowtract's own specification
#    (development command: it loads this repository's own Lean code without isolation)
./target/release/flowtract-dev catalog --requirements formal --out out/data/flowtract \
  --generator formal/.lake/build/bin/flowtract-model --trusted-own-code yes \
  --revision "$(git rev-parse HEAD)"

# 4. one self-contained page
./target/release/flowtract docs-site --catalogs out/data --out out/page

# 5. check the page against the data
python scripts/check_catalog.py out/page/flowtract-catalog.html out/data
```

Open `out/page/flowtract-catalog.html` in a browser. To compare with an earlier
revision, check that revision out into another directory, build its `formal/` the same
way, and add `--baseline <that directory>/formal --baseline-revision <its commit>` in
step 3. On Linux the generator may need
`LD_LIBRARY_PATH="$(lean --print-prefix)/lib/lean"`; on Windows add
`$(lean --print-prefix)/bin` to `PATH`.

Checks used during development are described in `CLAUDE.md` (section Verification):
`bash formal/scripts/verify.sh commit` and `bash formal/scripts/verify.sh phase`.

### Reading the catalog online

A workflow (`.github/workflows/catalog.yml`) builds the catalog on every push to
`main`, checks it and hands it to GitHub Pages. The latest catalog is at
<https://januaraid.github.io/flowtract/>; a link to a requirement (the part of the
address after `#`) opens that requirement. The catalog shows a specification under
development: being published means neither that a requirement is approved nor that the
product is correct.

## Repository layout

| Path | Content |
|---|---|
| `formal/Flowtract` | The formal specification (Lean). The single source of truth. |
| `formal/Generator` | Builds the catalog's display model by running the specification's own definitions. |
| `crates/` | Rust: command line, I/O, catalog data, page assembly, viewer assets. |
| `samples/sales` | A fictional sample project for the viewer. No real data. |
| `scripts/check_catalog.py` | Checks a generated page against its data. |
| `docs/` | Requirements (`requirements.md`), the current plan, design notes and approval records, mostly in Japanese. Earlier records are in the Git history. |
| `CLAUDE.md` | Development rules of this repository. |

Most requirement texts and documents are currently written in Japanese; code and
identifiers are in English.

## License

Flowtract is licensed under the [Apache License, Version 2.0](LICENSE).

The license covers the contents of this repository. It says nothing about the state of
the product: Flowtract is under development, the verification engine is not implemented,
and the effort reduction is a hypothesis that has not been measured (see
[Current status](#current-status)). The software is provided as is, without warranties,
as the license states.
