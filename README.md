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
   on the formal model). "Proved" means proved under the stated assumptions; it never
   means that an assumption was confirmed on real data. A technical failure is never
   reported as a counterexample, and a verification with no proposition is never
   reported as a success.
6. **Results identify exact inputs** (specification, implementation, dependencies, tool
   versions) so that evidence that does not belong to the run does not pass.

The measure of correctness is the current formal specification, not an earlier
implementation: Flowtract has one kind of verification, and no check that an old and a
new implementation are equivalent.

**Formalization can be incremental.** A condition may be written in words before it has
a formal proposition. Three things are kept apart: the structure of a requirement is
right; a condition is formalized; a formalized condition is proved. A draft without any
proposition can pass the structural check. A verification needs at least one
proposition; when every proposition is proved, the verification is established even if
unformalized conditions remain, and those are listed in the report and in the catalog.

**External tables, functions and processes are described by assumptions stated in
Lean**; there is no separate contract mechanism. Flowtract builds the stated assumptions
into the proof goals, rejects proofs that use an unstated assumption, and reports the
assumptions that have to be confirmed outside. Writing an assumption never makes an
unsupported SQL feature verifiable. Within one pipeline project the upstream tables are
part of the formal model; a table supplied by another project is an external input.

**Incremental updates** are modelled with the table state before the update as part of
the input, without a verification method of their own. The state before the update is
kept apart from the state after it, and "the table does not exist yet" differs from "the
table exists and is empty". The formal specification gives a meaning to first creation
and full refresh (the table is replaced), to appending, and to update-and-insert by key
(MERGE); every other update method is rejected as unsupported. A reference of an
incremental query to its own table is a reference to the previous state, not a
dependency; other self-references and cycles are rejected. What is needed of the
previous state is an assumption the user states, and a proof under such an assumption is
not a proof about all past runs. Properties such as idempotence or agreement with a full
refresh are not imposed; a user states them as requirements where needed. **This is a
formal model inside the specification only.** Reading the update method from real
Dataform or dbt artifacts belongs to the verification engine, which does not exist, and
the model has not been compared with real artifacts or with BigQuery: Flowtract cannot
verify an incremental update today.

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
- **No running or operating of pipelines.** Compiling is the job of Dataform and dbt,
  and the correctness of their compilers is not a proof target. Scheduling, re-runs,
  recovery and switching to a full refresh are operation and out of scope.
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
- a comparison with a baseline (what was added, changed, removed, possibly affected),
  including conditions that have no formal proposition. It is a review aid: a
  structural difference is not a proof of a difference in meaning;
- conditions that have no formal proposition yet, shown as not formalized;
- facts only: what is written, what is stated formally, what has been checked. No
  ratings, no approval state, nothing inferred or generated by AI.

The page needs no server and no network access and can be opened as a local file. It
shows which revision it was generated from and which revision it is compared with.

The explanatory texts in the catalog are written by the authors of the specification;
their agreement with the propositions is not checked mechanically.

Requirements and verification results are meant to be read in the same viewer, keeping
apart: proved, not proved, counterexample, not formalized, assumptions that need
confirmation outside (a proof accepted in that run depends on them), assumptions not
used by the proofs of that run (which does not mean they were shown to hold), technical
failure, and "verification result not provided". Without a
verification report the page is the plain requirement catalog, which is the only form
that exists today (there is no verification engine yet).

## Trust boundary of running Flowtract

This section keeps two things apart: the rules the specification states, and what the
commands that exist today actually do.

### Rules the specification states

These are rules of the formal specification (`formal/Flowtract/Effects.lean`,
`formal/Flowtract/Cli.lean`). They describe what Flowtract itself is permitted to do;
that a product implementation follows them is checked on the implementation, not proved
here.

- Flowtract does not modify its input files, writes only into the output directory that
  is named, and does not replace an existing file unless told to.
- Flowtract communicates with nothing outside, never connects to BigQuery and never runs
  SQL.
- Flowtract starts only the programs fixed for each operation.
- Every operation that runs a program works under a time limit and a memory limit
  (provisional defaults: 3600 seconds and 8192 MB, changed with command-line options, to
  be adjusted after measurements on real pipelines). Exceeding a limit or being
  interrupted is neither a failed requirement nor a counterexample.

**Flowtract does not sandbox Lean code.** A specification and its proofs are Lean code,
and Lean can run arbitrary code while it elaborates and checks them. Flowtract does not
claim to restrict the side effects of Lean code supplied by the user, and it does not
require an operating-system sandbox, Docker or WSL in order to run. If you process code
you do not trust, preparing an isolated environment (a container, a virtual machine, a
restricted account) is your responsibility or your organization's.

Isolation of the environment and the logical soundness of proofs are different matters.
The checks of soundness (kernel check, axiom audit, generated goals, stated
assumptions only) are the same in every environment. The axioms a proof may depend on
are the three standard Lean axioms `propext`, `Classical.choice` and `Quot.sound`.

### What the implemented commands do today

Only the catalog commands exist: `flowtract docs`, `flowtract docs-site` and the
development command `flowtract-dev catalog`.

- `flowtract docs` and `flowtract-dev catalog` start the model generator
  (`flowtract-model`), which loads the compiled Lean modules of the project given and
  builds the catalog's display model from the declarations it finds there. The generator
  elaborates no source text and is not written to run code of the project. This is not a
  safety guarantee: it reads files produced from Lean code the user supplies, there is
  no sandbox, and Flowtract does not restrict what Lean code of the project can do when
  it is built or loaded. Run it only on projects you trust, or inside an isolation that
  you or your organization prepare. The usage text of the commands states this boundary.
- `flowtract docs-site` reads generated catalog data only and runs no Lean code.
- These commands write only into the named output directory, refuse an output directory
  that is inside or contains an input, replace an earlier catalog only with
  `--overwrite yes`, and open no network connection themselves (the Lean toolchain
  manager may try to download a toolchain that the project names and that is not installed).
- **No resource limit is enforced today.** The implemented commands wait for the
  generator without a time limit and set no memory limit. The limit options of the
  command-line contract (`--time-limit`, `--memory-limit`) are refused as not available
  in this version (exit code 3); limit the process from outside if a limit is needed.
- Exit codes of the implemented commands: 0 the catalog was written; 2 wrong use; 3 the
  input is not usable (manifest, compiled modules, output directory, an option this
  version does not have, a project the generator refuses); 5 a failure of the processing
  itself: the generator could not be started, reported a failure of its own processing
  (its exit code 5: the Lean toolchain is not installed or the distribution cannot be
  loaded, the model cannot be written, an internal error after the project was read), ended without an exit code
  or with a code it does not define, the model it wrote cannot be read or is malformed
  (the model is the generator's own output; malformed catalog data given to `docs-site`
  is input, 3), a worker thread
  failed, or writing into the prepared output directory failed. 5 is used only where the
  cause is not the input. Not every failure can be told apart: while the generator loads
  the project's compiled modules, an unreadable module of the Lean distribution looks
  like an unreadable module of the project and is reported as unusable input (3); an
  error raised while the project's declarations and sources are extracted is reported as
  3 even if its cause is a defect of the generator; a generator that is missing
  where it is expected is reported as unusable input (3). A required toolchain that is
  not installed is a problem of the execution environment and ends with 5 — also when it
  is the project's `lean-toolchain` that names it (decided behaviour; that this path
  gives 5 is read from the code and was not exercised by a run, which would make the
  toolchain manager try a download). 1 and 4 belong to operations
  that are not implemented.
- No command connects to a database or runs SQL; there is no code for it.

## Current status

Available now:

- The **formal specification of Flowtract itself** in Lean 4 (`formal/Flowtract`): the
  model of requirement verification, verdicts, the
  identification of evidence, reports and exit codes, the command-line contract, the
  permitted effects, the work interface for external AI, the catalog, a first
  fragment of SQL semantics, and a model of incremental updates (see [Modules of the specification](#modules-of-the-specification)).
  Theorems in it are checked by the Lean kernel, with no `sorry` and an axiom audit;
  at the completion of a phase they are replayed with independent kernel checkers.
  These are theorems *about the specification's model*, not about a product
  implementation.
- The **requirement catalog viewer**: `flowtract docs` (catalog data of one Lean
  project), `flowtract docs-site` (one self-contained page from that data) and the
  development command `flowtract-dev catalog` (the same as `docs`, with revision labels
  given by the caller), used on Flowtract's own specification and on a small fictional
  sample (`samples/sales`).

Not implemented:

- The verification engine as a product: reading Dataform/dbt artifacts, translating
  real SQL, generating goals, checking proofs and counterexamples, and reporting. No
  pipeline can be verified today.
- Coverage of GoogleSQL beyond the small formalized fragment.
- The command `verify` and the work interface for external AI (`describe`, `instruct`,
  `check`): specified in `formal/Flowtract/Cli.lean`, not built.
- Resource limits: no limit is enforced by any implemented command (see
  [What the implemented commands do today](#what-the-implemented-commands-do-today)).
- The checks that need a real product (see `docs/requirements.md`, chapter 13).

The specification was restructured after the owner's design decisions of 2026-12-12
and is under semantic review. The owner's review of the requirement system and the
basic policy is finished, and the current 31 requirements are the baseline for
developing the verification engine; that is a decision about the design, not an
approval of any individual proposition or of the product. The fidelity of the
individual propositions, the texts in the catalog and the purpose tree are not
approved and not final. Reviews by AI reviewers independent of the implementer are
recorded in `docs/requirement-restructuring.md`, chapter 6; such a review is neither a
mathematical guarantee nor the owner's approval. Of the 204 conditions of the 31
requirements, 23 have no formal proposition; when each is formalized or inspected, and
the development plan of the verification engine, are in `docs/completion-plan.md`.
Of that plan only the first phase has been worked on: prerequisites in the formal
specification (no product code). Reading Dataform/dbt artifacts and every later phase
have not been started.

### Modules of the specification

| Module (`formal/Flowtract/…`) | Content |
|---|---|
| `Core/`, `Sql/`, `Pipeline`, `Dependency` | Outcomes; GoogleSQL values, source semantics, IR, lowering, typing and the function registry; the pipeline as a composition over the dependency closure of a final table, including incremental nodes whose previous table state is part of the input. |
| `Adapter` | From the official compiled artifact of dbt or Dataform to the common graph. |
| `Identity`, `Obligation`, `Verdict` | Identities of specification and implementation, generated proof goals and their meaning, the classification of checked evidence. |
| `Verification`, `Rejections` | Requirement verification (`verify`, `VerifyValid`) and what every sound verification rejects. |
| `Report`, `Cli`, `Effects` | Reports and results (proved / not proved / counterexample), the command-line contract and exit codes, what an operation may do to the outside world. |
| `Assist` | The work interface for external AI. |
| `Term`, `Catalog`, `Extract`, `Reach`, `Table`, `ReviewModel`, `RequirementDiff` | The requirement catalog: display model, dependencies, the comparison of two sets of requirements. |
| `Traceability`, `Purposes` | The requirements of Flowtract itself with the theorems they cite, and the purpose tree. |
| `Examples/` | Worked examples checked by Lean, among them an end-to-end verification and incremental updates. |
| `TrustBoundary`, `Obligations` | External obligations as explicit hypotheses; the seven obligations on the Rust shell of the product (reading the command line, exit code, self-description, resource limits, handing over the verification outcome, permitted effects and their execution). All are open: most of that shell is not built. Executable definitions of the specification are run as Lean and carry no obligation; the assembly and drawing of the catalog page have no reference definition in the specification and are checked on the implementation. |

### Commands in the command-line contract

| Command | What it is for | State |
|---|---|---|
| `describe` | Describes the command line itself (operations, options, exit codes, default limits). | specified |
| `instruct` | Gives an external AI the work package of a task (formalize, amend, prove, repair). | specified |
| `check` | Checks a requirement draft or proof evidence without deciding a verification. | specified |
| `verify` | Requirement verification of one final table. | specified |
| `docs` | Catalog data of one project. Starts the model generator, which loads the project's compiled Lean modules (see [Trust boundary](#trust-boundary-of-running-flowtract)). | implemented without `--results`, `--project`, `--framework` and without resource limits |
| `docs-site` | Assembles catalog data into one self-contained page. Runs no Lean code. | implemented |

Exit codes of the contract:

| Code | Meaning |
|---|---|
| 0 | Formal verification established: at least one proposition, every proposition properly proved, input and evidence consistent. Unformalized conditions or assumptions left to confirm outside do not deny it. |
| 1 | An unproved proposition or a counterexample exists, on usable input inside the supported range and with consistent evidence. A specification with no proposition at all and no evidence also ends here: it is never 0. Stated assumptions shown to be contradictory end here too, with two exceptions that are 5: a confirmed counterexample together with a proof of the same proposition that passed the proof check and the audit using only stated assumptions; and a valid satisfiability witness and a valid proof of contradiction for the same set of assumptions, each attached to such a checked proof, anywhere in the evidence. Otherwise it is 1: in particular, a contradiction of the stated set attached to a proof that uses an assumption the specification does not state is not counted, so it ends here even when a valid witness for the same set exists, and next to a confirmed counterexample the proposition is refuted (1). A witness for a set next to a contradiction of a strict subset of it, with no witness for that subset, ends here as well. Evidence in which its author reports a tool failure, a timeout or an unsupported construct of their own search leaves the proposition not proved. |
| 2 | Wrong use of the command line. Nothing was run. |
| 3 | Input invalid or unusable: artifacts missing, unreadable or inconsistent; evidence made for another specification or tool version; evidence that corresponds to no proposition of the specification (this includes a specification with no proposition that comes with evidence); an inconsistent or incomplete declaration of an incremental node; a statement that does not fit the target; a stated assumption that declares a table which is not a legitimate input of the verification target (a source read in its dependency closure, or the previous state of an incremental node of the closure). |
| 4 | An unsupported feature is involved (execution environment, dependency closure, node kind, function, update method of an incremental node, a declared feature without a formal meaning, an implementation identity whose semantics digest is not that of the running tool). A proof and a counterexample given under unsupported settings stay here. |
| 5 | Processing error of Flowtract itself, interruption, a resource limit exceeded, or conflicting evidence: a proof that passed the proof check and the audit using only stated assumptions, and a confirmed counterexample, for the same model, proposition and assumptions. Whether a witness for the satisfiability of the assumptions exists does not change this. The same holds when a satisfiability witness and a proof of contradiction are both judged valid for the same assumption set among the evidence of the request: with evidence of the same proposition or of different propositions, about the stated set or about the set a proof used; the same set means the same assumption identities, whatever the order and repetition. Only witnesses and contradiction proofs attached to a proof that passed the checks and uses only stated assumptions are counted, so only assumption sets within the stated assumptions take part; what is attached to a proof that uses an assumption the specification does not state is not counted. A run that ends with 5 is a technical failure as a whole: no row of its report, "proved" included, is a result to rely on. Neither is preferred; the propositions, the assumption set and the conflicting evidence are given as diagnostics. A required toolchain that is not installed is a problem of the execution environment and also ends here. |

When several apply to a verification that reaches a report, the order is fixed
(`formal/Flowtract/Report.lean`): conflicting evidence (5) comes first, whatever else is
wrong with the request; then the usability of the input (3); then the supported range
(4); then statements that do not fit the target (3); then missing proofs (1). A conflict
is counted only where the proposition can be checked at all (a checked, supported
implementation and a fitting statement). A failure of Flowtract's own checking is never
turned into evidence or into the result of a proposition: it ends with 5. The report
names the condition that decided the exit class (`Report.exitReason`). Evidence that
belongs to a proposition but was made under another semantics digest, for another
implementation version or for another proof goal is not used as a proof or a counterexample of the current one, does not
prevent an established verification when a valid proof exists, and is listed with its
reason (`Report.unused`).

Codes 2 to 5 never mean that a requirement fails or that a counterexample exists. The
detailed reason is part of the verification report.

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
#    (the generator loads the compiled Lean modules of the project given; no sandbox)
./target/release/flowtract-dev catalog --requirements formal --out out/data/flowtract \
  --generator formal/.lake/build/bin/flowtract-model \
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

The product command for any Lean project is
`flowtract docs --requirements <dir> --out <dir> [--baseline <dir>] [--overwrite yes]`.
It expects the generator `flowtract-model` beside the `flowtract` executable and takes
no revision labels; `flowtract-dev catalog` is the same operation with an explicit
`--generator` and the labels. Both start the generator on the project's compiled Lean
modules without a sandbox and without a resource limit (see
[Trust boundary](#trust-boundary-of-running-flowtract)).

Checks used during development are described in `CLAUDE.md` (section Verification):
`bash formal/scripts/verify.sh commit` and `bash formal/scripts/verify.sh phase`.

### Reading the catalog online

A workflow (`.github/workflows/catalog.yml`) builds the catalog on every push to
`main`, checks it and hands it to GitHub Pages. The latest catalog is at
<https://januaraid.github.io/flowtract/>; a link to a requirement (the part of the
address after `#`) opens that requirement. The catalog shows a specification under
development: being published means neither that a requirement is approved nor that the
product is correct.

## Recommended layout of a user's repository

This is a recommendation for projects that will use Flowtract, not something Flowtract
enforces, and the product commands that would use it are not built yet. Keeping the
specification and the proofs in the same Git repository as the Dataform or dbt project
is recommended. For Dataform, for example:

```
dataform-project/
  definitions/
  includes/
  workflow_settings.yaml
  flowtract/
    requirements/
    proofs/
    flowtract.toml
    lakefile.toml
    lean-toolchain
  .gitignore
```

- The layout is not enforced. Keeping the formal specification in a separate repository
  is allowed.
- Inputs and outputs are named on the command line.
- SQL, specification and proofs can be managed in the same commit.
- History and approvals are left to Git and the systems around it.
- Compiled results, generated Lean code, build caches and HTML are generated files and
  are normally not committed.
- Delivering the catalog is left to the CI and hosting you already have.
- The aim is that Flowtract can be adopted without changing existing Dataform or dbt
  settings. Whether adding the `flowtract/` directory leaves the compiled result
  unchanged is to be checked when the product is implemented, separately for the local
  command line and for managed Dataform.

## Layout of this repository

| Path | Content |
|---|---|
| `formal/Flowtract` | The formal specification (Lean). The single source of truth. |
| `formal/Generator` | Builds the catalog's display model by running the specification's own definitions. |
| `crates/` | Rust: command line, I/O, catalog data, page assembly, viewer assets. |
| `samples/sales` | A fictional sample project for the viewer. No real data. |
| `scripts/check_catalog.py` | Checks a generated page against its data. |
| `docs/` | Requirements (`requirements.md`), the current plan (`completion-plan.md`), design notes, the feedback guide (`feedback-guide.md`) and approval records, mostly in Japanese. Earlier records are in the Git history. |
| `.github/ISSUE_TEMPLATE/` | Issue templates: bug report, feature request, usability feedback. |
| `.github/workflows/catalog.yml` | Builds, checks and delivers the catalog page. |
| `CLAUDE.md` | Development rules of this repository. |

Most requirement texts and documents are currently written in Japanese; code and
identifiers are in English.

## Feedback

Bug reports, feature requests and usability feedback are welcome as
[issues](https://github.com/januaraid/flowtract/issues/new/choose), in English or
Japanese. The issue tracker is public: before posting from a work environment, read the
[feedback guide](docs/feedback-guide.md) (no real business data, SQL, specifications or
internal names; a fictional minimal reproduction instead). Flowtract has no telemetry
and no automatic reporting. Security problems that should not be public go to
[private vulnerability reporting](https://github.com/januaraid/flowtract/security/advisories/new).

## License

Flowtract is licensed under the [Apache License, Version 2.0](LICENSE).

The license covers the contents of this repository. It says nothing about the state of
the product: Flowtract is under development, the verification engine is not implemented,
and the effort reduction is a hypothesis that has not been measured (see
[Current status](#current-status)). The software is provided as is, without warranties,
as the license states.
