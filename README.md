# Flowtract

Formal verification for data pipelines built with Dataform or dbt on BigQuery, using
Lean 4 for requirements and proofs and Rust for the command line.

> **Status: early development.** What exists today: the formal specification of the
> product, written and machine-checked in Lean; a requirement catalog viewer; a command
> that reads the compiled artifacts of Dataform and dbt (`flowtract read`); a command
> that converts the compiled SQL of a table and of its dependencies into the formal model
> for a small fragment of GoogleSQL (`flowtract translate`); and, since phase E3, the
> first version of the verification itself: `flowtract instruct` generates the proof
> goals and a work package, `flowtract check` checks drafts, and `flowtract verify`
> checks Lean proofs with the Lean kernel. One table of the fictional test project
> (`mart.valid_orders`) was verified end to end from real Dataform and dbt artifacts.
> The supported SQL is very small (one table, a filter, two value types), incremental
> tables are refused, counterexamples are not checked, there is no distribution, and the
> verification commands were run only on one Windows development machine and in a few
> runs on GitHub runners (Linux, Windows, macOS). On 2026-12-15 the owner approved the
> basic design and the direction of the implementation of phase E3 — not the validity
> of the individual propositions, of the formalization or of the implementation — and
> decided changes that are not implemented yet (phase E3.5, then counterexample
> checking in E4; see
> [Decided on 2026-12-15, not implemented yet](#decided-on-2026-12-15-not-implemented-yet)).
> What a successful verification means and does not mean today is stated under
> [Verifying](#verifying-a-final-table). See [Current status](#current-status).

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
table exists and is empty". What is verified is the behaviour of the pipeline code as a
whole, not one run: for an incremental table both the first creation / full refresh and
the incremental update are objects of verification, also for upstream incremental
tables. Whether a run is a full refresh is not an input: on an existing table the model
permits the incremental run and, where the project allows a full refresh, the full
refresh as well, so a proposition about an existing table has to hold for both, and one
of the two queries alone never establishes an incremental table. Whether a full refresh
is possible is a declaration of the project, not a run setting. The formal specification
gives a meaning to first creation and full refresh (the table is replaced), to appending,
and to update-and-insert by key (MERGE); every other update method is rejected as
unsupported. A reference of an incremental query to its own table is a reference to the
previous state, not a dependency; other self-references and cycles are rejected. What is
needed of the previous state is an assumption the user states, none is added implicitly,
and a proof under such an assumption is not a proof about all past runs: a property
after repeated updates needs a proof about the initial state and a proof of preservation
together. Properties such as idempotence or agreement with a full refresh are not
imposed; a user states them as requirements where needed. **State of the product:**
`flowtract read` reads the creation query, the incremental query and (for dbt) the
query rendered under an explicit full refresh, the declared update method with its key
and the full-refresh declaration from real Dataform and dbt artifacts. The specification
has a formal semantics of the statements the frameworks send (`CREATE OR REPLACE TABLE …
AS`, `INSERT … SELECT`, `MERGE` by key) and theorems that they agree with the update
model under stated premises; nothing in the product uses them: `flowtract translate`
refuses every target whose dependency closure contains an incremental table, and so do
`flowtract instruct`, `check` and `verify`: Flowtract cannot verify an incremental
update today, and cannot translate one either.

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
- **No running or operating of pipelines, and no compiling.** Compiling is done by the
  user or by an external AI with Dataform or dbt; Flowtract runs neither, interprets no
  Jinja and no JavaScript, and never completes a missing artifact by guessing. The
  correctness of the compilers is not a proof target. Scheduling, re-runs,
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
that exists today: `flowtract verify` prints its report as text or JSON, and showing a
report in the viewer is a later phase (E5).

## Trust boundary of running Flowtract

This section keeps two things apart: the rules the specification states, and what the
commands that exist today actually do.

### Rules the specification states

These are rules of the formal specification (`formal/Flowtract/Effects.lean`,
`formal/Flowtract/Cli.lean`). They describe what Flowtract itself is permitted to do;
that a product implementation follows them is checked on the implementation, not proved
here.

- Flowtract does not modify its input files, writes only into the output directory that
  is named, and does not replace an existing file unless told to — with one exception
  added in phase E3: a file whose first line is the marker of generated files (the
  generated goals module) is replaced by the next run of `instruct` or `verify` without
  `--overwrite yes`. The check looks at the first line only: a file of your own that
  begins with that line is treated as generated. (Decided on 2026-12-15, not
  implemented yet: a generated file is updated automatically only when it can be
  confirmed that no change of the user is lost, never in reliance on a marker comment
  alone.)
- **Not covered by these rules** (a stated limit, not approved by the owner): `verify`,
  `check` and `instruct` run `lake build` in the Lean project they are given and remove
  that project's build directory (`.lake/build`) before every run. The specification's
  model of effects has no removal, and no theorem covers it. After such a run the build
  directory holds only what the run built: run `lake build` in the project again before
  `translate`, `docs` or an editor reads its compiled modules. (Decided on 2026-12-15,
  not implemented yet: this removal is abolished; Flowtract will build in an area of
  its own and leave the user's build environment alone.)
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

The catalog commands exist (`flowtract docs`, `flowtract docs-site` and the development
command `flowtract-dev catalog`), the command that reads compiled artifacts
(`flowtract read`, with the development forms `flowtract-dev read` and
`flowtract-dev read-input`), and the command that converts compiled SQL into the formal
model (`flowtract translate`, with the development forms `flowtract-dev translate` and
`flowtract-dev translate-input`), and the verification commands (`flowtract instruct`,
`flowtract check`, `flowtract verify`, with development forms of the same names in
`flowtract-dev`).

- `flowtract docs` and `flowtract-dev catalog` start the model generator
  (`flowtract-model`), which loads the compiled Lean modules of the project given and
  builds the catalog's display model from the declarations it finds there. The generator
  elaborates no source text and is not written to run code of the project. This is not a
  safety guarantee: it reads files produced from Lean code the user supplies, there is
  no sandbox, and Flowtract does not restrict what Lean code of the project can do when
  it is built or loaded. Run it only on projects you trust, or inside an isolation that
  you or your organization prepare. The usage text of the commands states this boundary.
- `flowtract docs-site` reads generated catalog data only and runs no Lean code.
- `flowtract read` reads the artifact files named on the command line, starts the
  reader (`flowtract-read`, expected beside the executable), hands it one document on
  standard input and prints its answer. It writes no file, runs neither Dataform nor
  dbt, loads no Lean code of a project and opens no connection. See
  [Reading compiled artifacts](#reading-compiled-dataform-and-dbt-artifacts).
- `flowtract translate` reads the artifact files as `read` does, starts the model
  generator (`flowtract-model`) in the project named with `--project` to obtain the
  schemas the project declares (it loads the compiled Lean modules of that project and
  reads one constant as a literal; no code of the project is evaluated by it, and the
  boundary stated for `docs` applies all the same), runs the analyzer module that is
  built into the executable (WebAssembly without any import: it reaches no file, clock,
  environment or network) and starts the translator (`flowtract-translate`), which
  decides everything. It runs no compiler, executes no SQL anywhere, connects to nothing,
  and writes at most one file, into the directory `--out` names (never the project directory itself
  nor a place the invocation reads — the artifact paths, `flowtract.toml`, the library
  directory of the project and its `.lake` directory —, and an existing file only with
  `--overwrite yes`). See
  [Translating compiled SQL](#translating-compiled-sql-into-the-formal-model).
- `flowtract verify`, `flowtract check` and `flowtract instruct` read the artifact files
  and the project's `flowtract.toml`, **remove the build directory of the Lean project
  (`<project>/.lake/build`) and run `lake build` there** — which executes the project's
  lakefile and Lean code with your rights, without a sandbox, and may make the Lean
  toolchain manager fetch a toolchain or a dependency the project names —, run the
  analyzer module as `translate` does, and start the verifier (`flowtract-verify`),
  which decides everything: it translates the SQL again, reads the requirement systems
  and the evidence from the compiled modules as literals (no code of the project is
  evaluated by it), asks the Lean kernel about every theorem, and builds the report.
  The build directory is removed (only when `.lake` and `.lake/build` are real
  directories inside the project; a link or junction is refused and nothing is
  removed) so that the project's own compiled modules are the compilation of its
  sources of that run. The build has two phases, the specification first and the
  proofs second, with an empty artifact cache. After the first phase the verifier
  computes an identification (SHA-256) of the declarations it loaded as the
  specification; the verifier that judges loads the compiled modules into memory of
  its own, computes the identification again and ends the run with exit code 3 unless
  the two are equal, so that a compiled specification changed after the first phase —
  left changed or put back — is not what is judged (what this does not close is under
  [Verifying](#verifying-a-final-table)). Sources,
  `flowtract.toml` and `.lake/packages` are not touched. The compiled modules of
  Flowtract's formal package and of the Lean distribution are taken as found; a
  project that uses any other Lean package is refused. `verify` and `instruct` write
  files only with `--out`, under the rules of `translate`, with the exception for
  generated files stated above. See [Verifying](#verifying-a-final-table) and
  `docs/verify-guide.md`.
- The catalog commands write only into the named output directory, refuse an output directory
  that is inside or contains an input, replace an earlier catalog only with
  `--overwrite yes`, and open no network connection themselves (the Lean toolchain
  manager may try to download a toolchain that the project names and that is not installed).
- **Resource limits.** `read`, `translate`, `docs`, `verify`, `check` and `instruct` accept `--time-limit <seconds>`
  (default 3,600; one deadline for the whole run, at which a started program is killed
  and the work of `flowtract` itself is abandoned) and `--memory-limit <megabytes>`
  (default 8,192; for each program the command starts). `docs-site` has no limit. The
  time limit is enforced on Windows, Linux and macOS. The memory limit is applied on
  Windows and Linux only, by sampling the memory of a started program every few
  milliseconds and killing it at the limit (on Windows the system in addition refuses
  memory beyond the limit plus one eighth; on Linux memory taken between two samples is
  not prevented); **there is no memory limit on macOS** (the owner accepted this on
  2026-12-14, on the condition that the difference is stated and no limit is presented
  as enforced where it is not). The analyzer module of `translate` always runs under
  fixed limits (stack 8 MiB, memory 1 GiB, a fuel budget per statement), which the
  options do not change; a statement that exceeds one ends the run with exit code 5,
  which says nothing about the SQL. The memory limit does not bound the `flowtract`
  process itself, which needs about 1 GiB while it compiles the analyzer module. Not
  covered by the time limit: the printing of the end, and the first judgement of the
  command line by `translate`. If `flowtract` itself is killed, a program it started
  ends with it on Windows; on Linux and macOS it may be left running. A run stopped by
  a limit ends with exit code 5, delivers no answer and writes no partial file (an
  output file is written whole or not at all). That a limit really stops a run is the
  work of this code and of the operating system; it is not proved. For `verify`, `check`
  and `instruct` on Linux, the compilers that `lake` starts are not under the memory
  limit and may be left running when `lake` is stopped. The stop was tested with
  stand-in programs on one Windows development machine and, as part of `cargo test`, on
  GitHub runners for Linux x86_64, Windows x86_64, macOS arm64 and macOS x86_64, where
  the tests passed (on macOS they test the time limit; there is no memory limit there).
- Exit codes of the catalog commands: 0 the catalog was written; 2 wrong use; 3 the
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
  toolchain manager try a download). 1 is used by `verify` and `check` only, 4 by `read`,
  `translate` and the verification commands (see below).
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
- **Reading of compiled artifacts**: `flowtract read` reads the output of
  `dataform compile --json` or the `target` directories of `dbt compile` and reports
  nodes, compiled SQL, declared dependencies, the update method of incremental nodes and
  what is outside the supported range, with warnings and the premises to confirm outside
  (see [Reading compiled artifacts](#reading-compiled-dataform-and-dbt-artifacts)). It is
  the first step of the verification engine and verifies nothing by itself: exit code 0
  of `read` means the reading succeeded, never that a verification was established.
- **Conversion of compiled SQL into the formal model** (phase E2; implemented; the owner
  approved its basic policy and work on 2026-12-14, which is not a confirmation by a
  person that any definition, theorem or piece of code is correct): `flowtract translate` takes the same
  artifacts, the schemas of the external input tables declared in Lean, and one target;
  it analyses the SQL of every table and view in the dependency closure of the target
  with an embedded GoogleSQL analyzer and converts it into the query model of the formal
  specification, or refuses with a reason. The supported fragment is small: one table
  per statement, a select list of columns and expressions, an optional WHERE, values of
  type BOOL and INT64, eight functions. Joins, aggregation, every other type that is
  read or output, every incremental table, a view over a table as the target and a view
  whose query can fail at run time are refused (see
  [Translating compiled SQL](#translating-compiled-sql-into-the-formal-model) and
  `docs/translate-guide.md`). Of the fictional test projects exactly one table
  (`mart.valid_orders`) is translated, from Dataform and from dbt, to the same query.
  Exit code 0 of `translate` means that the conversion was delivered; **it is never a
  verification result**.
- The **analyzer** used for that: Flowtract's own WebAssembly build of the official
  GoogleSQL source (`analyzer/`), embedded in the command line and run in an embedded
  WebAssembly runtime, the same module on every operating system, with the IANA time
  zone database built in. Google does not provide this build and guarantees nothing
  about it. The owner adopted this approach conditionally (2026-12-13); whether the
  conditions are met has not been judged. What was done about them: the build was
  reproduced byte for byte on a GitHub-hosted runner; a self-test of the module passed
  with identical answers on Linux x86_64, Windows x86_64, macOS arm64 and macOS x86_64;
  its answers were compared with a native build of the official source and with real
  BigQuery on a finite number of statements (which is not a proof). Still open: paths
  of the Unicode library (ICU) that depend on its data were not reached by the
  comparisons, the licence notices are a draft, there is no distribution, and the
  module is compiled at every run.
- A **formal semantics of the statements that write a table** (`CREATE OR REPLACE TABLE
  … AS`, `INSERT … SELECT`, `MERGE` by key) and theorems that they agree with the update
  model, under stated premises (`formal/Flowtract/Sql/Dml.lean`, `Sql/DmlEquiv.lean`).
  No product command uses them. That a framework actually sends these statements is not
  proved by them and stays a trust boundary.
- **The first version of the verification** (phase E3; implemented by AI, nothing of it
  approved by the owner): `flowtract instruct --task prove`, `flowtract check` and
  `flowtract verify` (see [Verifying](#verifying-a-final-table)). For the fictional test
  project, `verify` ended with exit code 0 for `mart.valid_orders` from the real
  Dataform artifact and from the real dbt compile results, with three propositions
  (every amount is positive; no row that does not come from a qualifying order; every
  qualifying order is output) whose Lean proofs were written by a separate AI session
  from the generated work package alone. A second such session, given the second
  version of the work package and not the first proofs, wrote the proofs again (140
  lines, one build; the committed proofs are those of the first session, 251 lines).
  Both sessions were started by the implementing AI on the same machine: this is not
  an independent user study. Cases that must not be established (no proof, a wrong
  proof, `sorry`, an extra axiom, the filter removed from the SQL with the old proof
  left, unsupported SQL, no proposition, an unstated assumption, an edited generated
  file, a statement defined in a proof module, replaced compiled files, a build
  directory or a requirement module outside the project's own build, a prepared
  artifact cache, a proof file that replaces compiled files while it is built or
  starts a program that keeps swapping one) end
  with a code other than 0 in `scripts/check_verify.py`. All of this was run on one
  Windows development machine and on GitHub runners for Linux x86_64, Windows x86_64,
  macOS arm64 and macOS x86_64 (run A on `f6b97dd`, run B on `1a3a692`; finite runs).
  In run A one case on Linux — a proof file that replaces compiled files after a delay —
  ended with 5 where the script expected 3 or 1 (never 0); the script was changed in
  `1a3a692`. Details: docs/completion-plan.md §3.9, 「E3 の状態を GitHub のランナーで
  動かした結果」.

Not implemented:

- Checking of counterexamples (phase E4; ordered by the owner on 2026-12-15, to follow
  phase E3.5; nothing of it is built): `verify` reports a proposition as proved or
  not proved, never as refuted. The report in the viewer (E5). The work interface for
  external AI beyond the minimum (`describe`, the tasks of `instruct` other than
  `prove`; E6).
- Verification, and translation, of incremental tables and of SQL outside the small
  fragment.
- Product output of the expected schema of existing tables and of the outside premises
  of a verification: `translate` and the report of `verify` list the declared schemas of
  the external input tables to confirm; for the expected schema of an existing table
  only definitions in the formal specification exist.
- BigQuery user-defined functions: a call of a function outside the registry is
  unsupported; nothing else is implemented.
- Distribution for Windows, macOS and Linux (a product requirement, REQ-48): no
  distribution form is decided, and no operating system is claimed as supported. The
  officially supported systems are, by the owner's decision of 2026-12-15, Windows
  x86_64, Linux x86_64 and macOS arm64. macOS x86_64 (Intel Mac) is no longer
  officially supported and leaves the required checks of CI: nothing is added that
  forbids running there, and nothing specific to it is supported or guaranteed. The
  results on macOS x86_64 below are facts of earlier runs. What
  was actually run: the catalog commands on Windows (development) and on Linux (CI, for
  the committed state), never on macOS; `read` on Windows, on Linux and, by
  `scripts/check_read.py` in the runs for commits `770b215`, `f6b97dd` and `1a3a692`, on
  macOS arm64 and x86_64;
  the analyzer module by its
  self-test on GitHub runners for Linux x86_64, Windows x86_64, macOS arm64 and macOS
  x86_64; `flowtract translate` on one Windows development machine and, for commit
  `770b215`, on GitHub runners: its checks passed on Linux x86_64, macOS arm64 and macOS
  x86_64 and failed on Windows x86_64 in one check out of 253 (an error message printed
  the resolved form of a path instead of the path as typed; every exit code and answer
  was the expected one there too). The answers for `mart.valid_orders` from the three
  passing systems are byte-identical (compared by hand); the workflow job that compares
  all four systems did not run because of that failure. The message is fixed.
  `flowtract verify`, `check` and `instruct`, and everything else changed in phase E3,
  were run on one Windows x86_64 development machine and on GitHub runners for the four
  systems (run A on `f6b97dd`, run B on `1a3a692`): the whole job passed on Windows
  x86_64 and macOS arm64 in both runs, on macOS x86_64 in run A and, on a second attempt after a cancellation by the time
  limit, in run B, and on Linux x86_64 in run B; in run A Linux failed one check of `scripts/check_verify.py` (exit code 5
  instead of 3 or 1, never 0), and the script was changed in `1a3a692`. The answers of
  `translate` and the reports of `verify` for `mart.valid_orders` were byte-identical on
  the four systems when compared by hand (macOS x86_64 from run A, the others from
  run B) and, after that second attempt, by the workflow job that compares the four
  systems in run B. These are finite runs on shared runners; the account per system is in
  docs/completion-plan.md §3.9 (「E3 の状態を GitHub のランナーで動かした結果」).
  That one module is used everywhere is not taken as proof that every system gives the
  same result.
- Coverage of GoogleSQL beyond the small formalized fragment.
- The command `describe`, and the tasks of `instruct` other than `prove` (formalize,
  amend, repair): specified in `formal/Flowtract/Cli.lean`, not built.
- A memory limit on macOS, and any resource limit of `docs-site`: see
  [What the implemented commands do today](#what-the-implemented-commands-do-today).
- The checks that need a real product (see `docs/requirements.md`, chapter 13).

The specification was restructured after the owner's design decisions of 2026-12-12
and is under semantic review. The owner's review of the requirement system and the
basic policy is finished, and the then 31 requirements became the baseline for
developing the verification engine; that is a decision about the design, not an
approval of any individual proposition or of the product. On 2026-12-13 the owner
decided further design points after reading the reports of E1 and of the
investigation E1.5 (the sentence of responsibility, writers outside the dependency
closure, three dbt compile results, the compiled artifact as the authoritative object
with a planned formal semantics of DML, the expected schema of existing tables, macros
and compile conditions, user-defined functions, versions, the principles for choosing a
SQL parser, the supported operating systems as a product requirement), and, after
reading the report on that work and the investigation of GoogleSQL analyzers, the
conditional adoption of an analyzer, schemas of external input tables defined in Lean,
unused columns of unsupported types, that theorems are not classified mechanically and
requirements are not rated, the exit codes of `read` for missing input, and the start
of phase E2. On 2026-12-14, after reading the completion report of E2, the owner
approved the basic policy and the work of E2 (stating that this does not mean that a
person confirmed the validity of the individual propositions, the fidelity of the
formalization or the correctness of the implementation) and decided: that Flowtract
itself guarantees formally the path from the SQL to the proof goal, with no theorem
left unconnected to what the product really runs as a permanent trust boundary; that
the validity of the compiled SQL in BigQuery is an outside premise; that tables and
logical views are told apart in the formal semantics, with materialized views to be
supported later; a time limit on every supported operating system and a best-effort
memory limit; a semantics of AND and OR that assumes no evaluation order; a principle
for Flowtract's own tests (no test that only repeats what a theorem gives, and no test
dropped merely because a theorem exists); and the content of phase E3. Those decisions
are approved; what was written to reflect them (definitions, theorems, product code,
requirement texts including the new REQ-48, design proposals) was written by AI and is
not approved. The fidelity of the individual propositions, the texts in the catalog and
the purpose tree are not approved and not final. Reviews by AI reviewers independent of
the implementer are recorded in `docs/requirement-restructuring.md`, chapter 6; such a
review is neither a mathematical guarantee nor the owner's approval. The work of phase
E2 was reviewed twice by AI reviewers independent of the implementer (the second
review found no critical or major problem and 5 minor ones; the changes made in answer
to it were not reviewed again; `docs/formal-review.md`). The work of E3 was reviewed by
two AI reviewers independent of the implementer, one on the formal specification and
one on the verifier: no critical finding, three major ones and ten minor ones. Two of
the major findings were answered by changes (a query over a logical view may fail in
more cases than the model allowed; compiled files of the user's project were trusted to
be the build of its sources). The third is not closed and is reported to the owner as
a new significant trust boundary: that the goal a proof is compared with is the goal
of the SQL of this run is established by program code of the verifier and by the Lean
kernel, not by a theorem. A re-review of the fixes judged the first finding resolved
and the second only partly fixed: a build directory named in the project's lakefile
still gave a wrong exit code 0. After that fix, a confirmation review found three
further ways to a wrong exit code 0 with unchanged requirement sources and ran each:
Lake's artifact cache, a replaced compiled module of Flowtract's formal package, and
one `#eval` line in the proof file. The cache and the proof file were answered by
changes (an empty cache per run; a build in two phases with a record of the compiled
specification). The formal package is answered only in part: a compiled module of it
that was altered before the run is not detected unless declarations covered by the
semantics digest differ. A second confirmation review found the cache closed and a
proof file that leaves compiled files replaced detected, and reported that a program
started by a proof file, which keeps swapping a compiled module and putting it back,
obtained a wrong exit code 0. The implementer found that the runs given as evidence
had used a copy of the formal package still altered from the reviewer's previous
experiment, and with clean inputs could not reproduce a wrong exit code 0; the
argument was nevertheless valid in principle (a comparison of file bytes at certain
moments cannot exclude it), and the judgement is now bound to the content the verifier
itself loaded after the first phase. Not closed, stated trust boundaries and open
items for the owner: a formal package altered before the run; a program already
running when the run begins; code of the lakefile or of the specification modules;
changes of Flowtract's executables, of the Lean toolchain or of the memory of a
running program — building a project runs its code without a sandbox. A further
confirmation review was running when this text was written; the record is
`docs/formal-review.md`. Whether a review is passed is
the owner's judgement, and no review is called passed. Of the 244
conditions of the 32 requirements, 210 have formal propositions attached and 34 have none (not yet
formalized, left to the inspection of the product, or left to human judgement). These
are counts, not a rating: Flowtract does not judge how complete a requirement is, and
whether an attached proposition faithfully states its condition is for review by people
and AI. When each remaining condition is formalized or inspected, and the development
plan of the verification engine, are in `docs/completion-plan.md`.
Of that plan four phases have been worked on: prerequisites in
the formal specification (E0; its basic policy and work were approved by the owner on
2026-12-13, which is not an approval of the semantic validity of every proposition),
reading the compiled artifacts of Dataform and dbt (E1; its content is not approved by
the owner), SQL analysis with conversion into the formal model (E2; implemented for
a small fragment; basic policy and work approved on 2026-12-14, the validity of what
was written not), and the generation of proof goals with proof checking (E3; ordered
by the owner on 2026-12-14; its basic design and the direction of its implementation
were approved on 2026-12-15, which is not a confirmation by a person of the validity
of the individual formal propositions, of the fidelity of the formalization or of the
correctness of the implementation). The current work is phase E3.5 and then E4; no
result of either is described in this file yet. Later phases have not been started.

### Decided on 2026-12-15, not implemented yet

The owner reviewed the state of phase E3 (commit `2216d8f`) and decided the following.
These are decisions; the product described in the rest of this file is still the one of
that commit, and the places that will change say so. Nothing written for these phases
is approved by the owner. The full record is in `CLAUDE.md` and
`docs/completion-plan.md` §5.1, §5.3 and §5.4 (Japanese).

- **Phases.** E3.5 (the review results of 2026-12-15, completion of the formal
  guarantees, development environments and CI), E4 (checking of counterexamples), E5
  (verification results in the viewer), E6 (interface for external AI, Agent Skills,
  experience of use), E6.5 (widening the supported range of GoogleSQL and of the
  execution methods), E7 (trial introduction in a real working environment), and after
  E7 improvement from feedback and continued widening. E6.5 exists because the trial of
  E7 cannot evaluate anything while most pipelines are outside the supported SQL; its
  first step is a feasibility study of supporting GoogleSQL in full, after which the
  owner decides between full support and support in stages. That study has not been
  started. The work now in progress is E3.5 and E4 only.
- **Goals and implementation.** That the proof goal a proof is compared with is the
  goal of the formal model and specification of this run, that a checked proof is a
  proof of the proposition under verification, that no required proposition is left
  out and that the results of the checks decide the verdict correctly is to be
  guaranteed formally before E4, connected to the path the product really takes and
  without moving the property into new hypotheses. Today it rests on the verifier's
  program code. The Lean kernel, the compiler, the execution environment and the
  external analyzer stay trust boundaries.
- **Run-time errors.** An established verification will guarantee, for every input
  that satisfies the stated premises and for every permitted run, both that no
  run-time error of the formal semantics occurs (division by zero, integer overflow,
  an invalid conversion, an argument outside the domain of a function, the
  several-rows error of MERGE, and whatever else the semantics of the supported range
  defines) and that the result satisfies every formalized business requirement.
  Flowtract will generate the goals for it mechanically, report it apart from the
  business postconditions, and not let a user leave it out. A possible error is removed
  by handling it in the SQL, by a proof about the upstream processing, or by an outside
  premise stated in the Lean specification; Flowtract adds no premise implicitly, and
  "the SQL is valid in BigQuery" never includes the absence of data-dependent run-time
  errors. Today postcondition propositions alone can establish a verification.
- **What Flowtract prevents, and its trust boundary.** Flowtract presupposes a normal
  development environment; it is not a security product or a sandbox. It must prevent
  accepting an old proof, a proof for another implementation, specification or goal, a
  goal file trusted as it is, an inconsistent cache, a mix-up in its own processing,
  and an unnoticed change of what is verified in ordinary development operations.
  Trust boundaries: deliberate tampering by an outside process (also one that was
  already running), a compromised environment, Flowtract, the formal package or the
  Lean toolchain altered beforehand, malicious code in the project or its
  dependencies, a tampered operating system or compiler. Existing integrity checks are
  not removed lightly, and none of this permits an invalid proof, a forbidden axiom,
  an unstated premise or a mismatch of what is proved. A third party must be able to
  check the same claim again in a trustworthy environment from the specification, the
  implementation and its compiled artifacts, the goals, the proofs, the identification
  of environment and semantics, and the dependency information.
- **Lean packages and builds.** External Lean packages, Mathlib included, will be
  usable (the audit of the axioms a proof depends on transitively and the three
  permitted axioms stay; a package's axioms are never trusted unconditionally; a
  change of a definition that affects what is proved is reflected in the identity
  check; an unrelated package does not refuse a verification). Removing the user's
  `.lake/build` at every verification is abolished: Flowtract will build in an area of
  its own, use a cache only as far as identity and consistency are guaranteed, and
  never accept an old proof because of a stale cache. A build cache is not a reuse of
  proof results; no proof reuse, baseline management or difference mode is added.
- **Smaller decisions.** The keys of the `[verify]` table stay as they are. A project
  that cannot be built ends with 3 when the input is the cause and with 5 when
  Flowtract's own processing failed; a specification that changes during a
  verification so that no consistent verification is possible ends with 3; an
  identification the verifier cannot compute ends with 5. A generated `Goals.lean` may
  be kept in Git, for review and reference; the goals are always generated again from
  the input of the run and compared. A view in which a run-time error can occur stays
  unsupported until its semantics and guarantees exist.
- **Counterexamples (E4).** For a counterexample candidate written by an external AI or
  a person, Flowtract will check that it belongs to the implementation, specification
  and proposition of this run, that the input conforms to the declared schemas and
  satisfies the stated premises, that the presented run holds in the formal model, and
  that its result violates the requirement or the guarantee of normal execution. Only
  then is a counterexample reported; an input outside the premises or a proof that
  merely fails is none, and finding no counterexample never means that a requirement
  holds. A counterexample is one of the formal model, and the report says that it need
  not reproduce on real BigQuery. No generator of counterexamples is required.
- **Pipe syntax.** Whether GoogleSQL pipe syntax (`|>`) is already covered by the
  analyzer settings and the existing conversion is to be checked; no separate parser
  is written for it.



### Commands in the command-line contract

| Command | What it is for | State |
|---|---|---|
| `describe` | Describes the command line itself (operations, options, exit codes, default limits). | specified |
| `instruct` | Gives an external AI the work package of a task (formalize, amend, prove, repair). | implemented for the task `prove` only (the generated goals module, the work package, instructions); the other tasks end with 4 |
| `check` | Checks a requirement draft or proof evidence without deciding a verification. | implemented (`--artifact requirement`, `--artifact proof`); exit code 0 means no problem was found, never a verification |
| `verify` | Requirement verification of one final table. | implemented for the closures and the SQL fragment `translate` supports; proofs are checked, counterexamples are not; run on one Windows machine and in a few runs on GitHub runners (Linux, Windows, macOS) only |
| `read` | Reads the compiled artifacts of Dataform or dbt and reports what was read. Analyses no SQL and verifies nothing. | implemented (no memory limit on macOS) |
| `translate` | Converts the compiled SQL of one target and of its dependency closure into the formal model, using the schemas declared in the Lean project. Generates no proof goal and verifies nothing. | implemented for closures of tables and logical views (views restricted, see below) and a small fragment of GoogleSQL (no memory limit on macOS) |
| `docs` | Catalog data of one project. Starts the model generator, which loads the project's compiled Lean modules (see [Trust boundary](#trust-boundary-of-running-flowtract)). | implemented without `--results`, `--project`, `--framework` (no memory limit on macOS) |
| `docs-site` | Assembles catalog data into one self-contained page. Runs no Lean code. | implemented |

Exit codes of the contract:

| Code | Meaning |
|---|---|
| 0 | Formal verification established: at least one proposition, every proposition properly proved, input and evidence consistent. Unformalized conditions or assumptions left to confirm outside do not deny it. Decided on 2026-12-15, not implemented yet: it will also require the guarantee that no run-time error of the formal semantics occurs. |
| 1 | An unproved proposition or a counterexample exists, on usable input inside the supported range and with consistent evidence. A specification with no proposition at all and no evidence also ends here: it is never 0. Stated assumptions shown to be contradictory end here too, with two exceptions that are 5: a confirmed counterexample together with a proof of the same proposition that passed the proof check and the audit using only stated assumptions; and a valid satisfiability witness of a set of assumptions together with a valid proof of contradiction of that set or of a subset of it, each attached to such a checked proof, anywhere in the evidence. Otherwise it is 1: in particular, evidence that depends on an assumption the specification does not state is not counted and never blocks or spoils a correct proof, so a contradiction attached to a proof that uses an unstated assumption ends here even when a valid witness exists, and next to a confirmed counterexample the proposition is refuted (1). A contradiction of a set next to a witness of a strict subset of it is no anomaly and ends here as well. Evidence in which its author reports a tool failure, a timeout or an unsupported construct of their own search leaves the proposition not proved. |
| 2 | Wrong use of the command line. Nothing was run. |
| 3 | Input invalid or unusable: artifacts missing, unreadable or inconsistent; evidence made for another specification or tool version; evidence that corresponds to no proposition of the specification (this includes a specification with no proposition that comes with evidence); an inconsistent or incomplete declaration of an incremental node; a statement that does not fit the target; a stated assumption that declares a table which is not a legitimate input of the verification target (a source read in its dependency closure, or the previous state of an incremental node of the closure). |
| 4 | An unsupported feature is involved (execution environment, dependency closure, node kind, function, update method of an incremental node, a declared feature without a formal meaning, an implementation identity whose semantics digest is not that of the running tool). A proof and a counterexample given under unsupported settings stay here. |
| 5 | Processing error of Flowtract itself, interruption, a resource limit exceeded, or conflicting evidence: a proof that passed the proof check and the audit using only stated assumptions, and a confirmed counterexample, for the same model, proposition and assumptions. Whether a witness for the satisfiability of the assumptions exists does not change this. The same holds when a satisfiability witness of an assumption set and a proof of contradiction of that set or of a subset of it are both judged valid among the evidence of the request: with evidence of the same proposition or of different propositions, about the stated set or about the set a proof used; a subset means that every assumption identity of the contradicted set is in the witnessed set, whatever the order and repetition. Only witnesses and contradiction proofs attached to a proof that passed the checks for the goal generated in this run (the same implementation, semantics digest and statement) and uses only stated assumptions are counted, so only assumption sets within the stated assumptions take part; what is attached to a proof that uses an assumption the specification does not state is not counted and stays in the diagnostics. A run that ends with 5 is a technical failure as a whole: no row of its report, "proved" included, is a result to rely on. Neither is preferred; the propositions, the assumption set and the conflicting evidence are given as diagnostics. A required toolchain that is not installed is a problem of the execution environment and also ends here. |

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

## Reading compiled Dataform and dbt artifacts

`flowtract read` is the first step of the verification engine: it takes what the
official command lines of Dataform and dbt wrote and reports what a later analysis
needs. Compiling is your job (or that of an external AI you use); Flowtract runs
neither Dataform nor dbt.

```sh
# Dataform: the unmodified output of `dataform compile --json`, saved to a file
flowtract read --framework dataform --dialect googlesql --engine bigquery \
  --compiled testdata/shop/artifacts/real/dataform/compile.json \
  --target flowtract-fixture.mart.valid_orders

# dbt: the target directory of `dbt compile` (manifest.json, run_results.json, compiled/).
# One compile result holds one rendering of an incremental model, so three are given:
# one compiled without a full-refresh flag while the tables did not exist (creation),
# one compiled without it while they existed (incremental),
# one compiled with `dbt compile --full-refresh` (explicit full refresh).
flowtract read --framework dbt --dialect googlesql --engine bigquery \
  --compiled testdata/shop/artifacts/real/dbt/creation \
  --compiled-incremental testdata/shop/artifacts/real/dbt/incremental \
  --compiled-full-refresh testdata/shop/artifacts/real/dbt/full-refresh \
  --target flowtract-fixture.mart.orders_current --format json
```

What it reports: the framework and tool version found in the artifact, the files read
with their SHA-256, the sources, and for every node its full name
(`database.schema.name`), kind, declared dependencies, compiled SQL with its hash and a
digest of its definition; for an incremental node also the incremental query, the
full-refresh query where there is a separate one (dbt), the strategy and key as written,
the update method they map to (append, update-and-insert by key columns, or "other" with
the reason) and whether the project allows a full refresh; a dependency order; and, with
`--target`, the dependency closure of that node over the declared dependencies with
everything in it that is outside the supported range. Every answer also carries
`verification: none`, a list of warnings (kind, subject, what to confirm) and the list of
premises that must be confirmed outside Flowtract; the warnings are about the whole
artifact, not only about the closure of the target. `--target` takes the full node name.
`--format` is `human` (default) or `json` (format name `flowtract-read-output/2`).

What it does not do: it analyses no SQL (so it cannot say whether the SQL is inside the
supported fragment, nor which tables the SQL really reads), generates no proof goal and
verifies nothing. **A reading report is never a verification result**, and exit code 0
of `read` means only that the artifacts were read and accepted, never that a formal
verification was established; the message of a delivered answer begins by saying so.

Exit codes of `read`: 0 the artifacts were read and accepted (without `--target`, nodes
outside the supported range are listed and do not change the code); 2 wrong use (for
example `--compiled-incremental` or `--compiled-full-refresh` with Dataform, whose one
artifact holds both queries); 3 unusable input (a file missing or not JSON, a compile
result that reports errors, an artifact that names no tool version, a dbt manifest or
run results of another format version than v12 / v6, dbt compile results of different
dbt versions, another warehouse than BigQuery, an unknown target, a missing node or
query, a dependency without a node or source, a cycle, dbt compile results that do not
belong together or whose nodes or declared columns are in a different order, the same
compile result given twice, a compile result in the wrong role (a full-refresh flag
recorded in the creation or incremental result, or none recorded in the full-refresh
result), a dbt compile made with `--empty`, by another command or with an argument that
can change the compiled SQL (the keys `defer`, `favor_state`, `introspect`, `sample`,
`select`, `exclude`, `selector` of `args` in `run_results.json`), dbt compile results
whose `args` differ in `vars`, `target` or `profile`, a dbt manifest that lacks one of
the built-in macros the update mapping relies on or has a macro entry whose key is not
`macro.<package_name>.<name>`, a compiled path of a hook that matches no compiled file,
a file with a repeated object key or a number whose exponent is written with five or
more digits (a limit of the reader, not of JSON), a target whose dependency closure
contains an incremental dbt model for which a required compile result was not given);
4 something outside the supported range in the artifact as a
whole or in the closure of the target (an unknown key, a node kind other than table,
view or incremental, a Dataform table compiled at run time (JiT), a declared feature
without a formal meaning such as hooks or partition settings, an update method other
than append or merge by key columns, a dbt model whose compiled code depends on the full-refresh flag
in a way the model cannot express); 5 a failure of the processing itself (the reader
cannot be started or its answer cannot be read).

The order of the judgement is the specification's and is the implementer's choice, not
yet confirmed by the owner: wrong use first, then unusable artifacts, then what is
outside the supported range in the artifact as a whole, then the target. An artifact
with an unknown top-level key therefore ends with 4 even when the target name is also
wrong. A usage error is printed in the human format even with `--format json`.

Limits, all refused or reported, never guessed around:

- **Versions.** Confirmed with real artifacts are exactly Dataform CLI and Core 3.2.1 and
  dbt-core 1.12.8 with dbt-bigquery 1.12.5 (manifest schema v12, run-results v6). An
  artifact of another version is not refused for its version number alone: it is read
  when its structure is the known one and every key can be classified, and the answer
  then carries the warning `version_not_confirmed` ("compatibility assumed, not
  confirmed") and keeps the version as provenance. This is not an unconditional
  acceptance of unknown versions: a dbt manifest that is not v12 or run results that are
  not v6, an artifact that names no tool version, and unknown keys are refused as
  described above. Only the local command lines were checked, not managed Dataform or
  dbt Cloud.
- **Update methods.** Append and merge by a list of key columns only. Partition
  replacement, `microbatch`, `delete+insert`, merge with predicates or restricted
  columns, schema-change handling, pre/post operations and hooks are outside the
  supported range. In dbt a `unique_key` written as a string is outside it as well
  (write it as a list): how NULL keys match then depends on a flag no artifact records.
- **Unknown keys fail closed.** A key the reading rules do not know, or a feature key
  with a value other than "not used", puts the node (or the artifact) outside the
  supported range. The rules are strict on purpose, so ordinary projects will meet this.
- **dbt needs three compile results for an incremental model that may be fully
  refreshed**, and two (creation, incremental) for one declared `full_refresh: false`.
  A missing required compile result is unusable input (owner decision): a target whose
  dependency closure contains an incremental model that lacks one ends with exit code 3.
  "Required" is read per target (the implementer's judgement): without `--target` the
  artifact is still read with exit code 0 and each such model is listed with what it
  lacks, and such a model outside the closure of the target changes nothing; ordinary
  tables and views are unaffected. `full_refresh: true` is outside the
  supported range. Compiling needs a BigQuery client object even though no query is run;
  `testdata/shop/README.md` shows how to compile without credentials against a local
  stand-in. `--empty` and unit-test SQL are not ways to obtain a rendering. Three compile
  results never cover every branch a Jinja template can take: only the given artifacts
  are what a later proof would be about.
- **SQL that depends on the full-refresh flag.** dbt passes the flag to the body of every
  model, not only of incremental ones. When the full-refresh result is given, a table or
  view whose code changes with the flag, and a never-rebuilt model whose code under the
  flag equals neither of its two other renderings, are nodes outside the supported
  range; a never-rebuilt model whose code under the flag equals one of them is read with
  the warning `flag_dependence_one_rendering`. When no full-refresh result is given,
  nothing can be compared and tables, views and never-rebuilt models carry the warning
  `flag_dependence_not_checked`. These rules are the implementer's judgement.
- **dbt macros that may replace built-in ones.** The statements that update a table come
  from dbt's macros, not from the compiled SQL. A macro outside the packages `dbt` and
  `dbt_bigquery` whose name (without a leading `default__` / `bigquery__`) equals that of
  a built-in macro, or whose name starts with `materialization_`, no longer refuses the
  artifact: it is reported as the warning `macro_may_replace_builtin` with the macro's
  identity, and that the update statements are the standard ones becomes a premise to
  confirm outside (`generate_schema_name`, `generate_alias_name` and
  `generate_database_name` are excepted). Macro bodies are not read: a warning does not
  show that a statement was changed, and its absence does not show that none was. The
  project's `dispatch` configuration is not in the manifest.
- **Identical branches.** When an incremental dbt model in the closure of the target has
  the same compiled code in the creation and the incremental compile result, the report
  says so in its message and in `target.sameBranches`; this is allowed and the exit code
  stays 0.

Trust boundary of reading. The reading rules, the mapping of the update method and the
whole judgement are definitions of the formal specification
(`formal/Flowtract/Adapter.lean`, `formal/Flowtract/Adapter/`) and are run as they are
by the reader; the Rust command line only reads files, parses JSON strictly, hashes and
transports. Not established by any proof, and stated in the report as notes where they
apply:

- that the files are the unmodified output of the official command line and say what
  the framework actually runs (the INSERT / MERGE statements are in no compile artifact);
- the transport of the file content into the value the rules read;
- the tables of keys (which key has no effect), written from the artifacts of the
  confirmed versions;
- for dbt: which compile result is of the creation state and which of the incremental
  state is your statement; a swapped pair cannot be detected (the full-refresh result is
  told apart by the recorded flag). The state of the warehouse at each compile is not
  recorded. That `dbt compile --full-refresh` renders the SQL a run with that flag uses
  was observed on a real warehouse a finite number of times
  (`research/execution-sql/dbt/evidence/full-refresh-real/`), not proved. The version and behaviour
  flags of dbt-bigquery, the profile, environment variables and the results of macros
  that query the warehouse are not in the artifacts;
- declared dependencies are what the artifact lists; dbt computes them with the creation
  branch, so a source used only in the incremental branch is missing. This is reported,
  not repaired;
- actions outside the dependency closure of the target that may write its tables
  (Dataform operations, dbt hooks) are not analysed and do not refuse the target: that
  nothing outside the closure interferes is a premise to confirm outside. With `--target`
  the report lists the nodes outside the closure that are not supported nodes, in its
  message and in `target.notAnalysed`, and the code stays 0. dbt `on-run-start` /
  `on-run-end` hooks are treated as processing outside the closure (owner decision).
  Statements a model runs through `run_query` or `statement` calls, and
  `dbt run-operation`, appear in no list;
- that the statements which create and update a table are the framework's standard ones
  (macro bodies are not read), and that the existing table of an incremental node has
  the expected schema (nothing reads a real warehouse);
- the order of object members is transported as written (hand-over format
  `flowtract-read-input/2`); that transport is checked by `scripts/check_read.py`, not
  proved.

`testdata/shop` holds the fictional projects used for this (the same invented shop as a
Dataform and as a dbt project, no real data), the artifacts the official command lines
wrote for them, and a list of altered artifacts for the negative cases
(`testdata/shop/README.md`).

## Translating compiled SQL into the formal model

`flowtract translate` is the second step of the verification engine: it converts the
compiled SQL of one target table and of every table and view it depends on into the
query model of the formal specification. It verifies nothing. The practical guide (in
Japanese) is `docs/translate-guide.md`. The owner approved the basic policy of this
phase and the present command surface of `translate` (2026-12-14); the definitions,
theorems and code behind it are the implementer's work and their validity is not
approved.

```sh
flowtract translate --framework dataform --dialect googlesql --engine bigquery \
  --project testdata/shop/dataform/flowtract \
  --compiled testdata/shop/artifacts/real/dataform/compile.json \
  --target flowtract-fixture.mart.valid_orders
```

`--project` names the Lean project that declares the schemas of the external input
tables: one constant of type `List Flowtract.Schema.Table`, named by the key `schemas`
of the section `[catalog]` of its `flowtract.toml`, in a project that has been built
with `lake build`. Lean is the source of truth of these schemas; Flowtract reads no real
table. A declaration can be generated from the output of `bq show --format=json` with
`flowtract-translate --import-bq-schema <Constant>` (a deterministic conversion that
connects to nothing; you or your AI run `bq`). With dbt the three compile results are
given as for `read`. `--format` is `json` (default; format name
`flowtract-translate-output/1`) or `lean` (the model as the source of a Lean module);
`--out <dir>` writes the answer as one file instead of printing it.

What the answer contains: the dependency closure in order; per table the query of the
formal model, its output columns and the tables it reads; per external input table the
declared columns, which of them are part of the value model and which were left out and
why; the premises to confirm outside, with the concrete schema each input table is
expected to have; a fixed list of what the conversion rests on and does not establish;
and the identification of everything that took part (hashes of the artifacts, of the
analyzer module, of the declared schemas, of every request to the analyzer and its
answer). It begins with "TRANSLATION SUCCEEDED; NO VERIFICATION WAS PERFORMED OR
ESTABLISHED" and carries `verification: "none"`.

What is inside the supported fragment today: a statement that selects columns and
expressions from one table with an optional `WHERE`; columns and expressions of type
BOOL and INT64; `+`, `=`, `<`, `IS NULL`, `NOT`, `AND` and `OR` with two operands,
`ABS`, and the `SAFE.` form where the specification defines one. A table may have
columns of other types (TIMESTAMP, STRING, JSON, …) as long as the statement neither
reads nor outputs them; the answer lists them as left out, and that their content cannot
change the result is a theorem of the specification. Everything else is refused with a
reason, never approximated: joins, `GROUP BY` and aggregates, `DISTINCT`, `ORDER BY` /
`LIMIT`, subqueries, `SELECT *` over a table with such a column, three-way `AND`, `-`,
`>`, a cast that remains in the analyzer's answer, unnamed or duplicate output
columns, and any target whose closure contains an incremental table. Tables and logical
views are different things in the formal model: a table keeps the result of its query
from the moment its node ran, a view keeps only the query, which is evaluated when
something reads the view. A target is a table, or a view whose whole closure consists of
views; a view over a table as the target is refused, and so is every view whose query
can fail at run time (one that computes with `+` or `ABS`, for example) — real BigQuery
was observed to let a reader of such a view succeed although the view's own query
fails, so no meaning is claimed for it. This is narrower than the first version of
`translate`, which converted such views. A query that reads a view may fail where one
of its own expressions fails on a row the view's filter drops: the engine may evaluate
the expressions of the combined statement in any order, and the model permits that
failure (it did not at first; an independent review found it). Materialized views are refused by the reading
of the artifacts; support is planned for later. What is judged is
the tree the analyzer answers, not the keyword: a cast the analyzer removes leaves
nothing to refuse, and `SELECT * REPLACE` is accepted or refused by the general rules
applied to its expanded form.

Exit codes of `translate`: 0 the conversion was delivered (never a verification
result); 2 wrong use; 3 unusable input (whatever `read` refuses as such; an input table
without a declared schema; a table the SQL mentions that is not a declared dependency,
or a declared dependency the SQL does not read; a table name in another letter case; an
output directory that is the project directory or lies inside something the run reads;
a memory limit below the 1,024 MB the analyzer needs); 4 outside the supported range (whatever `read`
refuses as such; an incremental table in the closure; a statement, type or function
outside the fragment; a statement the analyzer rejects); 5 a failure of the tool (the
analyzer module is not the pinned one or this build has none, an answer of the analyzer
cannot be decoded or is inconsistent, a limit of the analyzer or of the run was
exceeded). Which case
belongs to which class is the implementer's judgement, with one exception the owner
decided (2026-12-14): **a statement the analyzer rejects ends with 4 for the time being,
not 3** — invalid SQL
cannot be told apart from valid SQL that this build of the analyzer, or the declared
schema, does not accept, and the message says both. That the compiled SQL is valid in
the BigQuery environment it is meant for is a premise to confirm outside Flowtract.

Trust boundary of the conversion. The judgement is a definition of the formal
specification (`formal/Flowtract/Translate.lean`) run as it is; the Rust command line
transports bytes and runs the analyzer module. Proved in the specification (theorems
about its definitions; written by AI, not approved; an independent AI review read the
newer ones, which is not a mathematical guarantee): the
conversion of one resolved statement keeps its meaning; the left-out columns cannot
influence the result; under stated premises a whole closure of tables and logical views
means the same as the pipeline model of the converted queries; a translation that the
judgement itself delivers satisfies those premises (at the end of E2 no theorem said
so); two answers of the analyzer that decode to the same message are equivalent as
wire data, and two answers that are read as the same statement differ only in eight
listed kinds of information. Not proved, and stated in every answer:

- that the analyzer resolves SQL as BigQuery does. It is Flowtract's own WebAssembly
  build of the official GoogleSQL source, compared with a native build and with real
  BigQuery on a finite number of statements; some differences were found and are
  recorded (`research/googlesql-analyzer/bigquery-e2/README.md`). That the analyzer
  accepts a statement never means that Flowtract can verify it, nor that BigQuery
  accepts it;
- that the meaning the specification gives to the analyzer's resolved tree is the
  meaning BigQuery gives it, including that the eight kinds of information the reading
  ignores do not change that meaning, and that a pair of function name and signature
  number of the analyzer means the registered function;
- that an answer of the analyzer belongs to its request (matched by identifier only),
  that the descriptor set used for decoding is the one of the module, and the hand-over
  between the Rust command line and the Lean executables;
- that the real input tables have the declared schemas, that the framework creates each
  table by replacing it with the result of its query and each view without evaluating
  anything, that a created table has exactly the derived columns, and that BigQuery
  evaluates a query over a view whose query cannot fail like the reading query applied
  to the result of the view's query.

## Verifying a final table

The practical guide (in Japanese) is `docs/verify-guide.md`. Everything in this section
is the implementer's work of phase E3; the owner approved its basic design and
direction and the keys of the `[verify]` table on 2026-12-15, not the validity of what
was written. The section describes the product of commit `2216d8f`; what the owner
decided to change is listed under
[Decided on 2026-12-15, not implemented yet](#decided-on-2026-12-15-not-implemented-yet).

What you write, in a Lean project of your own that depends on Flowtract's formal
package: the requirement statements (propositions about the input database and the
content of the final table), one requirement system per final table (requirements,
conditions in words, and for each condition zero or more formal propositions), and
later the list of evidence (which theorem proves which proposition). The project's
`flowtract.toml` names them in a table `[verify]`.

```sh
# 1. check the structure of the requirement draft (reads no pipeline; not a verification)
flowtract check --artifact requirement --project flowtract

# 2. generate the proof goals and the work package for whoever writes the proofs
flowtract instruct --task prove --framework dataform --dialect googlesql --engine bigquery \
  --project flowtract --compiled compiled.json \
  --target my-project.mart.valid_orders --out flowtract/Shop

# 3. (an external AI or a person writes the proofs in Lean)

# 4. verify
flowtract verify --framework dataform --dialect googlesql --engine bigquery \
  --project flowtract --compiled compiled.json \
  --target my-project.mart.valid_orders
```

`verify` reads and translates the compiled artifacts again in every run, builds the goal
of every proposition from that translation, and asks the Lean kernel whether the type
of the theorem you named is that goal, whether the theorem and everything it depends on
check, and which axioms it uses (only `propext`, `Classical.choice` and `Quot.sound`
are allowed). The generated goals file is a convenience for writing proofs and is never
an input of the judgement: a proof written for an older or edited file has another type
and is reported as not proved. Nothing is carried over from an earlier run.

**Exit code 0 ("VERIFICATION ESTABLISHED") means**: for the formal model of the given
compiled artifacts, every formal proposition of the requirement system was proved by a
Lean proof, under the assumptions and outside premises the report lists. **It does not
mean**: that the requirements are the right ones or that their Lean statements say what
was meant; that an assumption or a declared schema holds in a real environment; that
anything was confirmed on real data; that the formal semantics is what BigQuery does;
that the artifacts are what production runs; or that a release may go ahead. A proved
postcondition is a statement about runs that succeed; it does not say that a run
succeeds. (Decided on 2026-12-15, not implemented yet: postconditions alone will no
longer establish a verification; the absence of run-time errors becomes part of it.)

Other ends: 1 a proposition is not proved, or there is nothing to verify; 2 wrong use;
3 unusable input (no `[verify]` table, a project that does not build, a requirement
system that cannot be read as written, a project layout that is refused — below —, a
compiled file of the specification that changed during the run, and whatever
`translate` refuses as input);
4 outside the supported range (the SQL, an incremental table, a task other than
`prove`, a project built against another formal semantics than the tool's); 5 a failure
of the tool, a resource limit, a missing or different Lean toolchain. A failure is
never a statement about the SQL or the proofs.

What the verification rests on and does not prove (also stated in every report):

- the Lean kernel and toolchain, the loading of compiled modules, and **the verifier's
  own program code** that reads the requirement system, builds the goal from the
  translation of the run, calls the kernel and collects the axioms. That the goal a
  proof is compared with corresponds to the SQL of the run is therefore established by
  that code and by tests, not by a theorem. The theorems of the specification say what
  exit code 0 means *if* those facts are true (decided on 2026-12-15, not implemented
  yet: this correspondence is to be guaranteed formally before phase E4);
- `lake` and the Lean compiler; the Lean distribution (its version and revision are
  compared, its content is not); and the compiled modules of Flowtract's formal
  package, which are taken as found: what the semantics digest covers is compared with
  the tool, what a proof refers to is checked again by the kernel, and a change, during
  the run, of the declarations the specification and the goals refer to ends the run,
  but **a module of the formal package that was altered before
  the run is not detected unless a declaration covered by the digest differs — and
  such a module can change what the project's own sources mean when they are
  compiled**. Keep the directory of the formal package in a trusted state;
- **building a Lean project runs its code with your rights, also the code of a proof
  file, and there is no sandbox.** The build in two phases and the identification the
  verifier computes bind the judgement to what the first phase gave: after the first
  phase, before any proof file of the run is compiled, the verifier identifies the
  declarations of the specification it loaded (SHA-256); the verifier that judges
  loads the modules into memory of its own, not shared with the files, and ends the
  run with exit code 3 unless it computes the same identification. This does not show
  that the first phase gave the compilation of the sources. Not excluded, and each
  able to make a run report a verification the sources do not support: a program that
  is already running when the run begins (left by an earlier run — also by a proof
  file of an earlier run —, by an earlier build or by anything else) and changes
  compiled files while the first phase is built or identified; code of the lakefile
  or of the specification modules, which runs in the first phase; code that changes
  Flowtract's executables (the verifier is started again after the proofs are built),
  the Lean toolchain with its compiled modules, `lake`, or the memory of a running
  program. The identification, the loading into own memory and the comparison are
  program code, not a theorem; they were run on one Windows machine and in a few runs on GitHub
  runners for Linux, Windows and macOS only, and on
  Linux and macOS a program started by the build may outlive it (on Windows the
  programs the run started end with it). Verify proofs you do not trust in an
  isolated environment (a CI runner or a container), and start each run from a state
  in which no program of an earlier run is left;
- everything `translate` rests on (the analyzer, the formal semantics, the framework's
  standard statements; see above).

Project layouts that are refused today (exit code 3; a narrowed range, the
implementer's judgement; the owner decided on 2026-12-15 that external Lean packages,
Mathlib included, are to be usable and that the user's build directory is no longer
removed — not implemented yet): a lakefile that puts the build
directory elsewhere; a `.lake` or `.lake/build` that is a link or junction; **any Lean
package other than Flowtract's formal package and the Lean distribution — so proofs
cannot use Mathlib or Batteries, and shared definitions cannot live in a separate Lake
package for now** (separate modules of one package work); a requirement system,
statement or assumption defined outside the modules named as specification; a
specification that imports the proofs or the generated goals module. Every run compiles
the project from the beginning.

## Building and generating the catalog

Requirements: [elan](https://github.com/leanprover/elan) (the Lean toolchain is pinned
in `formal/lean-toolchain`), Rust via rustup (pinned in `rust-toolchain.toml`),
Python 3 for the check scripts. Linux, macOS, or Windows with Git Bash. These are the
requirements of building from source; no distribution exists yet.

```sh
# 1. the specification (Lean checks every proof), the catalog model generator,
#    the artifact reader, the translator and the verifier
cd formal
lake build
lake build flowtract-model
lake build flowtract-read
lake build flowtract-translate
lake build flowtract-verify
cd ..

# 2. the command line
#    With FLOWTRACT_ANALYZER_BUNDLE naming a directory that holds flowtract_analyzer.wasm
#    and flowtract_analyzer.desc, the analyzer module is embedded in the executable.
#    Without it the build succeeds and `flowtract translate` ends with exit code 5
#    ("this build contains no analyzer bundle"), and so do the verification commands
#    that translate; the other commands are unaffected.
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

# 6. check the reading of compiled artifacts on the fictional projects
#    (a check of what no proof covers; not a proof)
python scripts/check_read.py target/release/flowtract-dev \
  formal/.lake/build/bin/flowtract-read testdata/shop

# 7. check the conversion of compiled SQL on the fictional projects
#    (needs a command line built with the analyzer bundle, the Lean toolchain on PATH
#    and the two fixture projects built; a check of what no proof covers, not a proof)
(cd testdata/shop/dataform/flowtract && lake build)
(cd testdata/shop/dbt/flowtract && lake build)
python scripts/check_translate.py target/release/flowtract-dev \
  formal/.lake/build/bin/flowtract-translate formal/.lake/build/bin/flowtract-model \
  <analyzer bundle dir> testdata/shop

# 8. check verify, check and instruct on the fictional projects, after step 7
#    (the commands run `lake build` in copies of the fixture projects and in the fixture
#    projects themselves, whose build directories they remove; the script builds the two
#    fixture projects again at its end; a check of what no proof covers, not a proof)
python scripts/check_verify.py target/release/flowtract-dev \
  formal/.lake/build/bin/flowtract-verify formal/.lake/build/bin/flowtract-model \
  <analyzer bundle dir> testdata/shop
```

The analyzer bundle (the WebAssembly module `flowtract_analyzer.wasm` and its descriptor
set `flowtract_analyzer.desc`) is not committed. It is built from the recipe in
`analyzer/` (`analyzer/README.md`): the official GoogleSQL source at a pinned tag,
compiled with Emscripten, on Linux x86_64 only, taking tens of minutes; the workflow
`.github/workflows/analyzer.yml` builds it on a GitHub runner and keeps it as a workflow
artifact. `analyzer/bundle.sha256` states the SHA-256 the two files must have, and
`flowtract translate` refuses any other module (exit code 5). This is a matter of
building Flowtract from source: a user of a distributed Flowtract would build nothing
(no distribution exists yet).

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
`--generator` and the labels. In the same way `flowtract read` expects the reader
`flowtract-read` beside the `flowtract` executable, and `flowtract-dev read --reader
<flowtract-read> ...` names it explicitly; `flowtract translate` expects
`flowtract-translate` and `flowtract-model` beside the executable, and `flowtract-dev
translate --translator <flowtract-translate> --generator <flowtract-model>
[--analyzer-bundle <dir>] ...` names them (and may name a bundle on disk instead of the
embedded one); `flowtract verify`, `check` and `instruct` expect `flowtract-verify` and
`flowtract-model` beside the executable and the Lean toolchain (`lake`, `lean`) on
`PATH`, and `flowtract-dev verify --verifier <flowtract-verify> --generator
<flowtract-model> [--analyzer-bundle <dir>] ...` names them. The Lean executables need the shared library of the Lean toolchain on the
library path of the caller (see above). `docs` and `translate` start the generator on
the project's compiled Lean modules without a sandbox (see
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
enforces. `flowtract translate` and the verification commands read `flowtract.toml`, the
schema declarations and the requirement systems of the directory named with
`--project`. Keeping the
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
  are normally not committed. (The generated goals module has to lie among the sources
  of the Lean project so that the proofs can import it; whether you commit it is your
  choice. `verify` never reads it as an input of its judgement.)
- Delivering the catalog is left to the CI and hosting you already have.
- The aim is that Flowtract can be adopted without changing existing Dataform or dbt
  settings. Adding the `flowtract/` directory was compared before and after with the
  local command lines of the confirmed versions: the Dataform output is byte-identical
  and the dbt manifests differ only in times and identifiers. Managed Dataform and dbt
  Cloud were not checked.

## Layout of this repository

| Path | Content |
|---|---|
| `formal/Flowtract` | The formal specification (Lean). The single source of truth. |
| `formal/Generator` | Builds the catalog's display model by running the specification's own definitions. |
| `formal/Reader` | The artifact reader `flowtract-read`: runs the reading rules of the specification on the document the command line hands over. |
| `formal/Translator` | The translator `flowtract-translate`: runs the judgement of `translate` (`Flowtract.Translate.step`) on the document the command line hands over; also the importer of table metadata into a Lean schema declaration. |
| `formal/Verifier` | The verifier `flowtract-verify`: runs the judgement of `verify`, `check` and `instruct` of the specification, loads the compiled modules of the user's Lean project, asks the Lean kernel about every theorem, computes the semantics digest, and writes the work package. Program code, not part of the proved specification. |
| `analyzer/` | Build recipe of the GoogleSQL analyzer module: Flowtract's own WebAssembly build of the official GoogleSQL source, with pins, patches, embedded time zone data, self-test and expected hashes. The binaries are not committed. |
| `crates/` | Rust: command line, I/O, catalog data, page assembly, viewer assets; `crates/flowtract-analyzer` runs the analyzer module in an embedded WebAssembly runtime. |
| `research/` | Investigations and their evidence (statements sent to BigQuery, GoogleSQL analyzers, comparison with BigQuery). Not product code. |
| `samples/sales` | A fictional sample project for the viewer. No real data. |
| `testdata/shop` | Fictional Dataform and dbt projects for the verification engine, with the artifacts the official command lines wrote, a list of altered artifacts, and in each project a Lean project with the requirement system, the generated goals and the proofs of `mart.valid_orders`. No real data. |
| `scripts/check_catalog.py` | Checks a generated page against its data. |
| `scripts/check_read.py` | Checks `flowtract read` on `testdata/shop` (what no proof covers). |
| `scripts/check_translate.py` | Checks `flowtract translate` on `testdata/shop` (what no proof covers). |
| `scripts/check_verify.py` | Checks `flowtract verify`, `check` and `instruct` on `testdata/shop`, with the cases that must not be established (what no proof covers). |
| `docs/verify-guide.md`, `docs/translate-guide.md` | User guides of the verification commands and of `translate` (Japanese). |
| `docs/` | Requirements (`requirements.md`), the current plan (`completion-plan.md`), design notes, the feedback guide (`feedback-guide.md`) and approval records, mostly in Japanese. Earlier records are in the Git history. |
| `.github/ISSUE_TEMPLATE/` | Issue templates: bug report, feature request, usability feedback. |
| `.github/workflows/catalog.yml` | Builds, checks and delivers the catalog page; also builds the artifact reader and runs `scripts/check_read.py`. |
| `.github/workflows/analyzer.yml` | Provides the analyzer module (restored from the cache, or built from its pins when an input of the build changed), compares its hash with the committed one, and runs its self-test on Linux x86_64, Windows x86_64 and macOS arm64. Runs by hand and on a change under `analyzer/` other than documents. Publishes nothing. |
| `.github/workflows/analyzer-module.yml` | The part both workflows call: restores or builds the analyzer module and states the SHA-256 of what it provides. |
| `.github/workflows/product.yml` | Builds the command line with the analyzer module, accepted only with the committed hash, and runs the check scripts of `read`, `translate` and `verify`: on a push that changes one of their inputs on Linux x86_64, and by hand on Linux x86_64, Windows x86_64 and macOS arm64, where the answers of the systems are compared byte by byte. Publishes nothing. |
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
the product: Flowtract is under development, the verification covers a very small
fragment of SQL and was run on one development machine only,
and the effort reduction is a hypothesis that has not been measured (see
[Current status](#current-status)). The software is provided as is, without warranties,
as the license states.

Third-party software. A `flowtract` executable built with the analyzer bundle contains
the analyzer module — a compilation of the GoogleSQL source of Google (Apache License
2.0) together with the libraries that source depends on (Abseil, Protocol Buffers, ICU,
RE2 and others) and the IANA time zone database — and the WebAssembly runtime Wasmtime
with its dependencies. The lists are `analyzer/THIRD-PARTY-NOTICES.draft.md` (a draft:
not complete enough to accompany a distribution) and
`crates/flowtract-analyzer/THIRD-PARTY.md` (generated from the Rust dependency graph);
two of the patches applied to the GoogleSQL build are copied from
redivis/googlesql-wasm (MIT, `analyzer/LICENSES/`). The notices a distribution has to
carry and the conditions of redistribution are not settled; no binary is distributed.
The module is Flowtract's own build: Google neither provides it nor guarantees its
behaviour.
