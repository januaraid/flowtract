# Reference (English)

What each command does, reads, writes and refuses, and what is trusted. The short way in is the
[README](../README.md); the options of a command are printed by `flowtract <operation> --help`, and
`flowtract describe` prints the rules for an external AI. The practical guides are in Japanese:
[assess-guide.md](assess-guide.md), [translate-guide.md](translate-guide.md),
[verify-guide.md](verify-guide.md). Where this text and the formal specification (`formal/Flowtract`)
differ, the specification is right.

- [A first run: verify the sample](#a-first-run-verify-the-sample)
- [A project of your own](#a-project-of-your-own), [recommended layout](#recommended-layout-of-a-users-repository)
- [How it is meant to work](#how-it-is-meant-to-work), [who is responsible for what](#who-is-responsible-for-what)
- [Commands and exit codes](#commands-and-exit-codes)
- [Reading compiled artifacts](#reading-compiled-dataform-and-dbt-artifacts), [translating](#translating-compiled-sql-into-the-formal-model), [verifying](#verifying-a-final-table)
- [The requirement catalog](#the-requirement-catalog)
- [Trust boundary of running Flowtract](#trust-boundary-of-running-flowtract)

## A first run: verify the sample

The archive contains `examples/shop`: the fictional shop of this repository — a Lean
project with the requirements and proofs of the table `mart.valid_orders` for Dataform
and one for dbt, and the compiled artifacts of both.

Windows (PowerShell):

```powershell
# Windows only, for this session: lets Git use long paths; see "Things to know" for why
$env:GIT_CONFIG_COUNT = "1"; $env:GIT_CONFIG_KEY_0 = "core.longpaths"; $env:GIT_CONFIG_VALUE_0 = "true"
cd "<unpacked release>\examples\shop"
flowtract upgrade --project dataform\flowtract --apply yes   # places the compiled modules of the package
cd dataform\flowtract
lake update      # fetches the Flowtract Lean package of the release; writes lake-manifest.json
cd ..\..
flowtract verify --framework dataform --dialect googlesql --engine bigquery `
  --project dataform\flowtract --compiled artifacts\dataform\compile.json `
  --target flowtract-fixture.mart.valid_orders
$LASTEXITCODE
```

Linux and macOS:

```sh
cd "<unpacked release>/examples/shop"
flowtract upgrade --project dataform/flowtract --apply yes   # places the compiled modules of the package
(cd dataform/flowtract && lake update)
flowtract verify --framework dataform --dialect googlesql --engine bigquery \
  --project dataform/flowtract --compiled artifacts/dataform/compile.json \
  --target flowtract-fixture.mart.valid_orders
echo $?
```

Expected: exit code 0 and a report that begins `VERIFICATION ESTABLISHED: every formal
proposition of the requirement system of flowtract-fixture.mart.valid_orders (3) is
proved, and so is the normal execution of the pipeline under the stated assumptions.`
What exit code 0 means, and what it does not, is under
[Verifying a final table](#verifying-a-final-table). One `verify` takes some tens of
seconds. Without the first command it works too: the first run then compiles the package from its source, which takes some minutes, once.

The same table from the three dbt compile results, and the translation alone (which is
not a verification):

```sh
flowtract upgrade --project dbt/flowtract --apply yes
(cd dbt/flowtract && lake update)
flowtract verify --framework dbt --dialect googlesql --engine bigquery \
  --project dbt/flowtract --compiled artifacts/dbt/creation \
  --compiled-incremental artifacts/dbt/incremental --compiled-full-refresh artifacts/dbt/full-refresh \
  --target flowtract-fixture.mart.valid_orders
flowtract translate --framework dataform --dialect googlesql --engine bigquery \
  --project dataform/flowtract --compiled artifacts/dataform/compile.json \
  --target flowtract-fixture.mart.valid_orders
```

(On PowerShell the line continuation is a backtick.)

Things to know:

- **Windows: Git must be allowed long paths, or the sample must lie close to the root
  of a drive.** `lake update` makes Git clone this repository into
  `.lake\packages\flowtract-formal` of the Lean project, and Git checks out the default
  branch, whose longest file path has 142 characters, before it switches to the tag of
  the package. With the default setting of Git for Windows a
  path of 260 characters or more fails with `Filename too long`, `lake update` ends
  with an error and `flowtract verify` then ends with exit code 3 because there is no
  `lake-manifest.json`. Remove `.lake\packages` before you try again. For the sample this happens as soon as the directory the
  archive was unpacked in has a path of more than about 15 characters, so in practice
  almost always. The line with `$env:GIT_CONFIG_COUNT` above allows long paths for the
  current PowerShell session and changes nothing permanently; `git config --global
  core.longpaths true` changes the setting of Git for your account instead.
- **Windows: keep the Lean project in a directory with a short path.** Flowtract builds a copy of
  the project in `.flowtract` inside it, so the paths there are longer than your own. In a
  project whose paths there reached about 253 characters, Lean ended with `failed to create file` for an
  `.olean` file, and `instruct` and `check` ended with exit code 3; in a directory
  11 characters shorter everything passed. The likely cause is the limit of Windows for the length of a path
  (260 characters); this is inferred from the lengths, not shown. If you see this message, move
  the project closer to the root of the drive. The setting of Git above does not change it.
- Before `flowtract setup`, without the Lean toolchain, these work: `flowtract --help`, `flowtract <operation>
  --help`, `flowtract --version`, `flowtract setup`, `docs-site` and `build-record`. Every other operation starts a Lean program:
  it ends with exit code 5, names `flowtract setup` and fetches nothing.
- `verify` builds the Lean project into a directory `.flowtract` inside it (keep it out
  of Git) and leaves the project's own `.lake/build` alone. `translate` builds the
  modules that declare the schemas in the same way, in the same directory; neither
  reads the project's ordinary build output.
- `lake update` writes `lake-manifest.json`, which pins the exact commit of every
  package: commit that file with a project of your own.

## A project of your own

In the repository of your Dataform or dbt project:

```sh
flowtract init --out flowtract --name Shop   # a new Lean project; writes nothing if one of its files exists
cd flowtract
lake update flowtract-formal                 # fetches the Flowtract Lean package, writes lake-manifest.json
lake build
cd ..
flowtract describe                           # the operations, their options, the exit codes and the work, in order
```

(On Windows the note on long paths above applies here too.) `init` prints the next steps:
declare the schemas of the external input tables (`flowtract import-bq-schema`), compile the
pipeline yourself, write the requirements (`flowtract instruct --task formalize` gives a work
package with a skeleton), prove them (`--task prove`), verify. The commands are in
[Verifying a final table](#verifying-a-final-table).

**PowerShell: files that Flowtract reads have to be UTF-8.** Windows PowerShell 5.1 writes
UTF-16 with `>`, has no `<`, and in a pipe replaces characters outside ASCII (a column name can
become `????` without any error). Run commands that read or write such files through `cmd`,
which keeps the bytes:

```powershell
cmd /c "dataform compile --json > compiled.json"
cmd /c "bq show --format=json my-project:raw.orders > metadata.json"
cmd /c "flowtract import-bq-schema Pipeline.inputs < metadata.json > new-inputs.lean"
```

With `<Module>.inputs` as the constant (`Pipeline` unless you gave `--name`), the output can replace
`<Module>/Inputs.lean` as it is. The metadata is the whole output of `bq show --format=json`, or the
rows of `INFORMATION_SCHEMA.COLUMNS` you got for `flowtract assess --metadata`; the
column list of `bq show --schema` is refused, because it says neither which table it is nor of
which kind.

A compiled file in UTF-16 is refused (exit code 3), and the message says so.

**With an external AI.** Writing requirements and proofs is meant to be done with an AI agent
of your choice; Flowtract itself calls none and checks what the agent writes. The archive has an
Agent Skill, a plain Markdown file with the steps per situation: copy `skills/flowtract` to
where your agent reads skills (or have it read `skills/flowtract/SKILL.md`). The rules the
agent has to follow come from `flowtract describe` and from the work packages of
`flowtract instruct`. Whether a requirement is the right one is decided by people.

A Lean project that Flowtract verifies selects the Lean toolchain of the release in its `lean-toolchain` file
(the line is in `VERSION` and in the sample) and requires the Flowtract Lean package of
the release in its `lakefile.toml`, from the tag that holds that package only:

```toml
[[require]]
name = "flowtract-formal"
git = "https://github.com/januaraid/flowtract"
rev = "lean-v<version of your flowtract>"     # flowtract init writes it, flowtract --version prints it
```

`flowtract upgrade --project <dir>` reports what to change for the
release you run (and the steps for the specification, the contracts and the proofs, for what changed
since the development build before it; of older projects the remaining errors are corrected by hand), and changes
`lakefile.toml` and `lean-toolchain` only with `--apply yes`.

The revision must be the release your `flowtract` comes from: `verify` compares the
semantics digest of the package the project is built against with its own, and a
difference never establishes a verification (exit code 3 or 4; the report then says to make the revision
the release that `flowtract --version` names and then to have `lake` take up the change,
with a damaged or linked packages directory removed first). The version and
the tag are provenance only; what a result is bound to is identified by content.
The layout of such a project is under
[Recommended layout of a user's repository](#recommended-layout-of-a-users-repository).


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
  flowtract/                 (written by `flowtract init --out flowtract --name Shop`)
    flowtract.toml
    lakefile.toml
    lean-toolchain
    .gitignore               (.lake/ and .flowtract/)
    Shop.lean
    Shop/Inputs.lean         (declared schemas of the external input tables)
    Shop/Requirements.lean   (requirement systems)
    Shop/Proofs.lean         (proofs and evidence)
    Shop/Goals.lean          (generated later, by `flowtract instruct --task prove --out flowtract/Shop`)
    lake-manifest.json       (written by `lake update`; commit it)
    .flowtract/              (Flowtract's build area; generated, ignored by Git)
  flowtract-results/    (saved verification results, if you keep them; optional)
  .gitignore
```

- The layout is not enforced. Keeping the formal specification in a separate repository
  is allowed.
- Inputs and outputs are named on the command line.
- SQL, specification and proofs can be managed in the same commit.
- History and approvals are left to Git and the systems around it.
- Compiled results, generated Lean code, build caches and HTML are generated files and
  are normally not committed. **Put `.flowtract/` (Flowtract's build area inside the
  Lean project) into `.gitignore`**, next to `.lake/`. The generated goals module has
  to lie among the sources of the Lean project so that the proofs can import it; it
  may be committed, as material for review and reference (the owner's decision of
  2026-12-15): `verify` never reads it as an input of its judgement and always
  generates the goals again. If Git converts line endings, leave the generated files
  out of that conversion (in `.gitattributes`, for example `Goals.lean text eol=lf`): a
  converted file counts as changed. Inside the Lean project a changed file is never
  replaced, also not with `--overwrite yes`: delete it if nobody edited it, and run
  `flowtract instruct` again.
- `lake-manifest.json` of the Lean project is committed: the verification commands
  refuse a project without one.
- Saved verification results (`flowtract verify --save-result <dir>`) must lie outside
  the Lean project and outside its local-path packages; a directory such as
  `flowtract-results/` beside `flowtract/` in the same Git repository is the supported
  place (owner decision of 2026-12-18). Keeping them is your choice. They can be
  reviewed in the catalog without compiling or proving again (`flowtract docs
  --results <dir>`), and they are never evidence for a later verification. **They
  contain the compiled SQL, the declared schemas, the premises and counterexample
  data, which may be confidential: do not publish them unintentionally** (a public
  repository or a published catalog makes them public).
- Delivering the catalog is left to the CI and hosting you already have.
- The aim is that Flowtract can be adopted without changing existing Dataform or dbt
  settings. Adding the `flowtract/` directory was compared before and after with the
  local command lines of the confirmed versions: the Dataform output is byte-identical
  and the dbt manifests differ only in times and identifiers. Managed Dataform and dbt
  Cloud were not checked.

## How it is meant to work

1. **Requirements are Lean propositions.** A requirement on a final table is written in
   Lean 4. It also states the output columns of the table (name, type, order), which have
   to be those of the SQL. The Lean specification is the only source of truth of a requirement; there
   is no separate natural-language requirement document.
2. **SQL is translated deterministically** into a Lean model with a formal semantics
   (bags, NULL and three-valued logic, type bounds, errors, non-determinism).
   Unsupported constructs fail closed.
3. **Proof goals are generated**, not chosen by whoever writes the proof. Proofs and
   counterexamples are written outside Flowtract, by an external AI or by people. A
   proof is accepted only if the Lean kernel checks it against the generated goal, it
   passes an axiom audit, and its assumptions are the stated ones and are satisfiable.
   One goal is added by Flowtract itself and cannot be left out: that under the stated
   assumptions every run of the pipeline's formal model succeeds (no run-time error).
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

**External tables are described by assumptions stated in Lean; processing Flowtract cannot
look into (a model, for example) by a contract declared in Lean.** A proof covers every
behaviour the contract permits, and what the contract does not say is permitted: another result for
the same input, NULL, any number of rows, a failure. How to write one, with an example to copy:
[verify-guide.md](verify-guide.md) 3.1 (Japanese). Flowtract builds the stated assumptions
into the proof goals, rejects proofs that use an unstated assumption, and reports the
assumptions that have to be confirmed outside. Writing an assumption never makes an
unsupported SQL feature verifiable. Within one pipeline project the upstream tables are
part of the formal model; a table supplied by another project is an external input.
An input table may change during a run and between runs, and Flowtract does not assume otherwise.
Where several statements of a run read one input, each may find other rows, and every such
reading has a name, `raw.orders@mart.sales`; `flowtract translate` lists them. A requirement that
writes the plain `raw.orders` is proved only if it holds whichever reading is meant. One that depends on the
reading names it, or states a premise about how the readings are related (`everyRead`, `fixedRows`, `rowsOnlyAdded`, `unchanged`;
[verify-guide.md](verify-guide.md) 3.5). A table that the
project declares, a requirement looks up and the SQL does not read is an input of the
goals too: the requirement is judged, and the report asks whether a join is missing.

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
is possible is a declaration of the project, not a run setting. The statements the tool
sends for a declared update (append, MERGE by key, replacement of partitions) have the meaning of
statements in the formal model; an update method Flowtract does not know is refused. A reference of an incremental query to its own table is a reference to the
previous state, not a dependency; other self-references and cycles are rejected. What is
needed of the previous state is an assumption the user states, none is added implicitly,
and a proof under such an assumption is not a proof about all past runs: a property
after repeated updates needs a proof about the initial state and a proof of preservation
together. Properties such as idempotence or agreement with a full refresh are not
imposed; a user states them as requirements where needed. `translate` converts
the statements for the first creation, for the update of an existing table and, where it is
permitted, for a full refresh, and the proof goals speak about every one of these cases. Of a dbt
`microbatch` model one batch is verified, for every time span; which batches ran is confirmed
outside. Which update methods are read, per framework: [settings.md](settings.md).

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
  is given and keeps no requirement repository and no proof cache. It writes a verification
  result only into the directory you name (`--save-result`), and a saved result is never
  evidence for a later run.
- **No AI inside.** Flowtract calls no AI. The readings of propositions in the catalog are
  built by fixed rules from the proposition and the author's words; it writes no free
  translation, summary or explanation.

## Who is responsible for what

| | Responsible for |
|---|---|
| **People** | Whether a purpose, a requirement and its conditions are the *right* ones; whether something is missing; whether an assumption is acceptable; final approval. |
| **External AI** (any model; optional and replaceable) | Drafting Lean propositions from a conversation with people, amending them, writing proofs and counterexample candidates. Its output is untrusted input and it never approves anything. |
| **Flowtract** | Deterministic work only: translating SQL, generating proof goals, checking proofs and structure, reporting results, and showing the specification mechanically. It calls no AI, interprets no natural language, and manages no approvals or history. |

**What a formal proof does not establish.** A proof shows that an implementation
satisfies a formal proposition. It does not show that the proposition is the right
requirement, nor that the Lean formalization faithfully says what was meant in words.
Those need review by people (supported by an independent AI review, which is not a
mathematical guarantee either). A successful proof never means the specification
itself is valid.

## Commands and exit codes

<!-- commands: written from the definitions by formal/scripts/WriteTables.lean; do not edit -->
| Command | What it does |
|---|---|
| `describe` | print the whole description of the command line and of the work, for an external AI |
| `instruct` | write the work package of a task: requirements to write or change, or proofs |
| `check` | check a requirement draft or proofs, without deciding a verification |
| `verify` | verify a final table: the only operation that establishes a verification |
| `read` | read compiled artifacts and report the nodes; no SQL is analysed |
| `translate` | convert the SQL of one table and all it depends on into the formal model; proves nothing |
| `assess` | diagnose how far an existing Dataform or dbt project lies within the supported range; START HERE with an existing project |
| `docs` | generate the catalog data of the requirements of a Lean project |
| `docs-site` | put catalog data together into one HTML file |
| `init` | write a new Lean project for requirements and proofs; not needed for assess |
| `upgrade` | report, and with --apply yes make, the changes that bring a Lean project to this release |
| `setup` | once after the installation: have the Lean toolchain of this release fetched, if it is not there; every other operation but docs-site needs it |
| `flowtract --help` | The operations in one line each and the way from an installation to a diagnosis; flowtract <operation> --help: the options of one operation, and for assess every step and input. |
| `flowtract --version` | Where this executable comes from (release tag, commit) and how a Lean project requires the formal package of this release. Provenance, not identification. |
| `flowtract import-bq-schema <Constant>` | Converts table metadata on the standard input into the Lean declaration of a declared schema on the standard output. The metadata is the whole table resource, the JSON of `bq show --format=json <project>:<dataset>.<table>` (or an array of several), or the rows of INFORMATION_SCHEMA.COLUMNS as a JSON array, the forms flowtract assess --metadata reads (a table whose rows leave the collation of a STRING open is refused; rows without table_type do not say whether it is a table, a view or an external table: confirm it, the output says for which); the column list of `bq show --schema` is refused, because it names neither the table nor its kind. The table is named as the resource names it; column descriptions are not carried over. The output is a whole Lean module that declares `<Constant>`: with `<Module>.inputs` it can replace the file `<Module>/Inputs.lean` that `flowtract init` wrote. Connects to nothing; obtaining the metadata is done outside Flowtract, with the permission of the people who own the environment. |
| `flowtract build-record` | What this executable was built from and for (the analyzer module, the machine code compiled from it, the target). |
<!-- commands end -->

`flowtract <operation> --help` lists the options of an operation. What else there is to know:

- `setup`: `--plan yes` changes nothing; `--archive <file>` uses an archive fetched before. It
  changes no project, no default toolchain and no start-up file, and repeating it changes nothing.
  What works before it stands under "Things to know" [above](#a-first-run-verify-the-sample).
- `instruct`: for `prove` it writes the generated goals module, the work package and instructions,
  with the goal of normal execution and the form of a counterexample. `formalize`, `amend` and
  `repair --artifact requirement` take no pipeline: with one named they end with 2.
  `repair --artifact proof` is not built (4): `check --artifact proof`, `verify` and `prove` serve
  for repairing a proof.
- `init` writes `flowtract.toml`, `lakefile.toml`, which requires the Lean package of the release,
  `lean-toolchain` and empty modules, and places the compiled modules of the package that the release
  carries. It overwrites nothing.
- `upgrade` also reports the steps for what changed since the development build before it. With `--apply yes` it changes the
  requirement of the Lean package and `lean-toolchain`, and places the compiled modules of the package;
  what was compiled for the earlier release is moved aside, never deleted; nothing else is changed.
- `check`: exit code 0 means that no problem was found, never a verification. A confirmed
  counterexample is listed apart from defects of the evidence.
- `verify` takes the closures and the SQL that `translate` supports. The Lean kernel checks proofs
  and counterexample candidates.
- `translate` uses the schemas declared in the Lean project and generates no proof goal. Its range:
  [translate-guide.md](translate-guide.md), chapter 5.
- `docs` starts the model generator, which loads the project's compiled Lean modules (see
  [Trust boundary](#trust-boundary-of-running-flowtract)). `--project` and `--target` are not built;
  `--framework`, `--dialect`, `--engine` and `--compiled…` are taken together with `--results`.
- `docs-site` runs no Lean code.

Exit codes:

<!-- exits: written from the definitions by formal/scripts/WriteTables.lean; do not edit -->
| Code | Name | Meaning |
|---|---|---|
| 0 | `success` | Delivered. For verify: the verification is established (at least one formal proposition, all proved, normal execution included). For check: no problem was found. For the other operations: the answer was delivered; it is not a verification. |
| 1 | `notEstablished` | verify: a proposition is not proved or has a confirmed counterexample, or there is nothing to verify; check: a product has a problem. |
| 2 | `usage` | Wrong use of the command line; nothing was run. |
| 3 | `unusableInput` | An input cannot be used (missing, inconsistent, not of this run). This is not a statement that a requirement fails. |
| 4 | `unsupported` | Something is outside the supported range (a feature, an SQL construct, a version or a combination). This is neither a failed proof nor a counterexample. |
| 5 | `failure` | A failure of Flowtract's own processing, a resource limit or an interruption, or a technical anomaly of the check results. Nothing is established. |
<!-- exits end -->

In detail, for a verification:

- **0.** Formal verification established: at least one proposition, every proposition properly proved, **and the proposition of normal execution that Flowtract generates itself proved too** (under the stated assumptions every run of the formal model succeeds; an author cannot leave it out), input and evidence consistent. Unformalized conditions or assumptions left to confirm outside do not deny it.
- **1.** An unproved proposition or a confirmed counterexample exists, on usable input inside the supported range and with consistent evidence; this includes the case that every business proposition is proved and normal execution is not (reason code `normalExecutionNotProved`), and output columns whose names differ from the specification. A counterexample candidate that was not confirmed is never a counterexample: its proposition stays not proved. A specification with no proposition at all and no evidence also ends here: it is never 0. Stated assumptions shown to be contradictory end here too, with two exceptions that are 5: a confirmed counterexample together with a proof of the same proposition that passed the proof check and the audit using only stated assumptions; and a valid satisfiability witness of a set of assumptions together with a valid proof of contradiction of that set or of a subset of it, each attached to such a checked proof, anywhere in the evidence. Otherwise it is 1: in particular, evidence that depends on an assumption the specification does not state is not counted and never blocks or spoils a correct proof, so a contradiction attached to a proof that uses an unstated assumption ends here even when a valid witness exists, and next to a confirmed counterexample the proposition is refuted (1). A contradiction of a set next to a witness of a strict subset of it is no anomaly and ends here as well. Evidence in which its author reports a tool failure, a timeout or an unsupported construct of their own search leaves the proposition not proved.
- **2.** Wrong use of the command line. Nothing was run.
- **3.** Input invalid or unusable: artifacts missing, unreadable or inconsistent; evidence made for another specification or tool version; evidence that corresponds to no proposition of the specification (this includes a specification with no proposition that comes with evidence); an inconsistent or incomplete declaration of an incremental node; a statement that does not fit the target; a stated assumption that declares a table which is not a legitimate input of the verification target (a source read in its dependency closure, or the previous state of an incremental node of the closure), or names an input that several statements read without saying which reading is meant; a statement that looks up a table under a name that is neither an input, nor declared, nor there before the run; for the verification commands also a Lean project that does not build, has no `lake-manifest.json` or whose `.flowtract` is not its own, a compiled specification that changed during the run, and a requirement system that uses the identifier reserved for normal execution.
- **4.** An unsupported feature is involved (execution environment, dependency closure, node kind, function, update method of an incremental node, a declared feature without a formal meaning, an implementation identity whose semantics digest is not that of the running tool; a Lean project configured with `lakefile.lean`). A proof and a counterexample given under unsupported settings stay here.
- **5.** Processing error of Flowtract itself, interruption, a resource limit exceeded, or conflicting evidence: a proof that passed the proof check and the audit using only stated assumptions, and a confirmed counterexample, for the same model, proposition and assumptions. Whether a witness for the satisfiability of the assumptions exists does not change this. The same holds when a satisfiability witness of an assumption set and a proof of contradiction of that set or of a subset of it are both judged valid among the evidence of the request: with evidence of the same proposition or of different propositions, about the stated set or about the set a proof used; a subset means that every assumption identity of the contradicted set is in the witnessed set, whatever the order and repetition. Only witnesses and contradiction proofs attached to a proof that passed the checks for the goal generated in this run (the same implementation, semantics digest and statement) and uses only stated assumptions are counted, so only assumption sets within the stated assumptions take part; what is attached to a proof that uses an assumption the specification does not state is not counted and stays in the diagnostics. A run that ends with 5 is a technical failure as a whole: no row of its report, "proved" included, is a result to rely on. Neither is preferred; the propositions, the assumption set and the conflicting evidence are given as diagnostics. A required toolchain that is not installed is a problem of the execution environment and also ends here, and so does a run in which the Lean kernel did not confirm the certificate of the model or of what was read of the requirement system and the evidence.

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
prevent an established verification when a valid proof exists.

Codes 2 to 5 never mean that a requirement fails or that a counterexample exists. The
detailed reason is part of the verification report.

### Default limits and the versions that were studied

<!-- values: written from the definitions by formal/scripts/WriteTables.lean; do not edit -->
|  | Value |
|---|---|
| Default of `--time-limit` | 3600 seconds |
| Default of `--memory-limit` | 8192 MB |
| Version studied: Dataform core | 3.2.1 |
| Version studied: dbt-core | 1.12.8 |
| Version studied: dbt-adapters | 1.25.0 |
| Version studied: dbt-bigquery | 1.12.5 |
| Version studied: GoogleSQL | 2026.12.2 |
| Version studied: Lean (Lake and leantar included) | 4.36.0 |
<!-- values end -->

The limits are provisional and are adjusted after measurements on real pipelines; the options of the
same names change them. What they cover and where they are enforced: [Resource
limits](#what-the-implemented-commands-do-today). The behaviour of the products was read in the source
of these versions. Confirmed with real artifacts are, of these, Dataform (command line and core),
dbt-core and dbt-bigquery.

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
the update method they map to (or "other" with the reason) and whether the project allows a full refresh; the SQL the tool runs around
the query, in the order it is sent (`runs`: one list of jobs each for a creation, a full
refresh and an incremental run, with the piece `main` where the table is written); the
settings the node uses, each with its class and reason (`settings`; every official setting
of Dataform and dbt: [settings.md](settings.md)); a dependency order; and, with
`--target`, the dependency closure of that node over the declared dependencies with
everything in it that is outside the supported range. Every answer also carries
`verification: none`, a list of warnings (kind, subject, what to confirm) and the list of
premises that must be confirmed outside Flowtract; the warnings are about the whole
artifact, not only about the closure of the target. `--target` takes the full node name.
`--format` is `human` (default) or `json` (format name `flowtract-read-output/3`).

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
belong together or whose declared columns are in a different order, the same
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
whole or in the closure of the target (an unknown key, a node kind Flowtract does not know, a declared feature
without a formal meaning, an update method it does not know, a dbt model whose compiled code depends on the full-refresh flag
in a way the model cannot express; what becomes of each setting is in [settings.md](settings.md)); 5 a failure of the processing itself (the reader
cannot be started or its answer cannot be read).

The order of the judgement is the specification's and is the implementer's choice, not
yet confirmed by the owner: wrong use first, then unusable artifacts, then what is
outside the supported range in the artifact as a whole, then the target. An artifact
with an unknown top-level key therefore ends with 4 even when the target name is also
wrong. A usage error is printed in the human format even with `--format json`.

Limits, all refused or reported, never guessed around:

- **Versions.** Confirmed with real artifacts are exactly one version of Dataform and one of
  dbt-core with dbt-bigquery ([which](#default-limits-and-the-versions-that-were-studied); manifest schema v12, run-results v6). An
  artifact of another version is not refused for its version number alone: it is read
  when its structure is the known one and every key can be classified, and the answer
  then carries the warning `version_not_confirmed` ("compatibility assumed, not
  confirmed") and keeps the version as provenance. This is not an unconditional
  acceptance of unknown versions: a dbt manifest that is not v12 or run results that are
  not v6, an artifact that names no tool version, and unknown keys are refused as
  described above. The exception: with dbt 1.x a key that no rule knows, in the `config` or a
  column of a model, is taken for one of the project and reported with what to confirm; the
  warning also says when dbt 2 defines a setting of that name. With another major version it is
  refused, unless it is such a name without a value. An ephemeral model sends no statement of its
  own, so that such a key is accepted for it with every version, with a warning; this was examined for
  dbt 1, and for dbt 2 it is an argument, also for its hooks, its `sql_header` and the known settings
  (`docs/settings.md`). Only the local command lines were checked, not managed Dataform or
  dbt Cloud.
- **Update methods.** Append, merge by key and replacement of partitions, with conditions on the
  update; dbt `microbatch` and snapshots. `copy_partitions` is read as one statement that replaces the
  partitions together, on the premise that every copy job succeeds; a run that starts from a table in which only
  some partitions were replaced is covered, what readers outside the pipeline see meanwhile is not. Other methods (`delete+insert`) are outside
  the supported range. A dbt `unique_key` written as a string is read; whether two NULL keys match is
  recorded in no artifact, so both are treated as possible. Hooks and operations before and
  after a query are read here and translated by `translate`, which refuses a statement it does not know.
- **Unknown keys fail closed.** One exception: in the `config` and the column entries of a
  dbt model, an artifact of the examined dbt version may have keys the project invented;
  each is accepted with the warning `setting_premise`, which names the model and the key.
  Otherwise a key the reading rules do not know, or a feature key
  with a value other than "not used", puts the node (or the artifact) outside the
  supported range. The rules are strict on purpose, so ordinary projects will meet this.
- **dbt needs three compile results for an incremental model that may be fully
  refreshed**, and two (creation, incremental) for one declared `full_refresh: false`.
  A missing required compile result is unusable input (owner decision): a target whose
  dependency closure contains an incremental model that lacks one ends with exit code 3.
  "Required" is read per target (the implementer's judgement): without `--target` the
  artifact is still read with exit code 0 and each such model is listed with what it
  lacks, and such a model outside the closure of the target changes nothing; ordinary
  tables and views are unaffected. A model with `full_refresh: true` is read as a table if its
  strategy is none, `merge` or `insert_overwrite`, and is outside the supported range with another one. Compiling needs a BigQuery client object even though no query is run;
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
  a built-in macro, or whose name starts with `materialization_`, does not refuse the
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

- that the files are the unmodified output of the official command line and say what the framework actually runs (the statements that write a table are in no compile artifact);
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
  are not analysed and do not refuse the target: that
  nothing outside the closure interferes is a premise to confirm outside. With `--target`
  the report lists the nodes outside the closure that are not supported nodes, and the SQL that
  the others run beside a query, operations included, in its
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
compiled SQL of one target and of every table and view it depends on, with the SQL that runs before
and after a query, into the query model of the formal specification. It verifies nothing. The practical guide, in
Japanese, is [translate-guide.md](translate-guide.md).

```sh
flowtract translate --framework dataform --dialect googlesql --engine bigquery \
  --project testdata/shop/dataform/flowtract \
  --compiled testdata/shop/artifacts/real/dataform/compile.json \
  --target flowtract-fixture.mart.valid_orders
```

`--project` names the Lean project that declares the schemas of the external input
tables: one constant of type `List Flowtract.Schema.Table`, named by the key `schemas`
of the section `[catalog]` of its `flowtract.toml`, in a project whose packages have been
fetched (it has a `lake-manifest.json`); `translate` builds the modules it needs itself. Lean is the source of truth of these schemas; Flowtract reads no real
table. A declaration can be generated from the output of `bq show --format=json` (or the rows of `INFORMATION_SCHEMA.COLUMNS`) with
`flowtract import-bq-schema <Constant> < metadata.json` (a deterministic conversion that
connects to nothing; you or your AI run `bq`; in PowerShell run it through `cmd`, see
[A project of your own](#a-project-of-your-own)). With dbt the three compile results are
given as for `read`. `--format` is `json` (default; format name
`flowtract-translate-output/3`) or `lean` (the model as the source of a Lean module);
`--out <dir>` writes the answer as one file instead of printing it.

What the answer contains: the dependency closure in order; per node the queries of the
formal model, for each case of a run, the output columns and the tables they read; per external input table the
declared columns, which of them are part of the value model and which were left out and
why; the premises to confirm outside, with the concrete schema each input table is
expected to have; a fixed list of what the conversion rests on and does not establish;
and the identification of everything that took part (hashes of the artifacts, of the
analyzer module, of the declared schemas, of every request to the analyzer and its
answer). It begins with "TRANSLATION SUCCEEDED; NO VERIFICATION WAS PERFORMED OR
ESTABLISHED" and carries `verification: "none"`.

The supported range is listed in chapter 5 of [translate-guide.md](translate-guide.md) and printed by
`flowtract describe`. Everything else is refused with a
reason, never approximated. What is judged is the tree the analyzer answers, not the
keyword: pipe syntax (`|>`) is converted where the analyzer resolves it to the same
kinds of nodes as the standard notation. A table may have columns of types without a
meaning in the formal model as long as the statement neither
reads nor outputs them (chapter 5 of the guide lists the types that have one); the answer lists them as left out, and that their content cannot
change the result is a theorem of the specification. A call of a model or of an external
function needs a contract declared in the Lean project (`contracts` in `[catalog]`);
that the real processing satisfies the contract is a premise to confirm outside.

A table keeps the result of its query from the moment its node ran; a view keeps only
the query, which is evaluated when something reads the view, so a failure of the view's
query is a failure of its reader. A target is a table, a view, or an
operation that declares its output. A view over tables of
the project is taken as read after one run built them; that is a premise to confirm
outside, stated in the answer. A materialized view shows the rows of its query on the present
tables, as a view does, and creating and refreshing it is part of the run, so a failure of its query is a failure even if
nothing reads it. As the target it is read after one run. If its declaration permits older rows (`max_staleness`,
`allow_non_incremental_definition`), the answer states what has to be confirmed about the contents an answer rests on, which can be of different moments per
base table and partition; it is refused where tables of the pipeline could be mixed so that no single run leaves the combination. Between other nodes a materialized view
is refused when it uses the current time, a function of which only facts are known or an external function,
or when its declaration permits older rows. In a column that is a FLOAT64 value or an array, each value may be read as stored
(an empty array for NULL, 0.0 for -0.0) or as computed; with such values inside a STRUCT or an array the view is refused, as a target too. An expression may fail on a row a filter drops: the
engine may evaluate the expressions of a statement in another order, and the model
permits that failure.

Exit codes of `translate`: 0 the conversion was delivered (never a verification
result); 2 wrong use; 3 unusable input (whatever `read` refuses as such; an input table
without a declared schema; a table the SQL mentions that is not a declared dependency;
a table name in another letter case; an
output directory that is the project directory or lies inside something the run reads;
a memory limit below the 1,024 MB the analyzer needs); 4 outside the supported range (whatever `read`
refuses as such; a statement, type or function
outside the fragment; a statement the analyzer rejects); 5 a failure of the tool (the
analyzer module is not the pinned one or this build has none, the compiled formal
package is not found beside `flowtract-model`, an answer of the analyzer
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
about its definitions; written by AI, not approved): what holds of every run of the
delivered model holds of every run the resolved trees of this SQL permit, failures
included; the trees have a permitted run, so that this is not empty; the queries a script is
rewritten into give the rows the script can leave, and can fail exactly when it can; the left-out
columns cannot influence the result; an accepted answer of the analyzer is read without
losing a field that does not hold its default. Not proved, and stated in every answer:

- that the analyzer resolves SQL as BigQuery does. It is Flowtract's own WebAssembly
  build of the official GoogleSQL source, compared with a native build and with real
  BigQuery on a finite number of statements; some differences were found and are
  recorded (`research/googlesql-analyzer/bigquery-e2/README.md`). That the analyzer
  accepts a statement never means that Flowtract can verify it, nor that BigQuery
  accepts it;
- that the meaning the specification gives to the analyzer's resolved tree is the
  meaning BigQuery gives it, including that what the reading
  ignores does not change that meaning, and that a pair of function name and signature
  number of the analyzer means the registered function;
- that an answer of the analyzer belongs to its request (matched by identifier only),
  that the descriptor set used for decoding is the one of the module, and the hand-over
  between the Rust command line and the Lean executables;
- that the real input tables have the declared schemas, that the framework sends the
  statements Flowtract writes from the artifact, in their order, and that a created table has
  exactly the derived columns;
- where a script is cut into statements, and those ways of rewriting a script that no theorem covers yet,
  such as writing out a `CALL`; for a counterexample also what a computed `EXECUTE IMMEDIATE` text is.

## Verifying a final table

The practical guide, in Japanese, is [verify-guide.md](verify-guide.md).

What you write, in a Lean project of your own that depends on Flowtract's formal
package: the requirement statements (the output columns of the final table, and
propositions about the input database and the content of that table), one requirement
system per final table (requirements,
conditions in words, and for each condition zero or more formal propositions), and
later the list of evidence (which theorem proves which proposition). The project's
`flowtract.toml` names them in a table `[verify]`. The project is configured with a
`lakefile.toml` and has a `lake-manifest.json` (run `lake update` once; remove a packages
directory that is already there first); it may require other Lean packages.

```sh
# 1. check the structure of the requirement draft (reads no pipeline; not a verification)
flowtract check --artifact requirement --project flowtract

# 2. generate the proof goals and the work package for whoever writes the proofs
flowtract instruct --task prove --framework dataform --dialect googlesql --engine bigquery \
  --project flowtract --compiled compiled.json \
  --target my-project.mart.valid_orders --out flowtract/Shop

# 3. (an external AI or a person writes the proofs — or counterexamples — in Lean)

# 4. verify
flowtract verify --framework dataform --dialect googlesql --engine bigquery \
  --project flowtract --compiled compiled.json \
  --target my-project.mart.valid_orders
```

(The same commands on the fixture of this repository, with real paths, are under
[A first run](#a-first-run-verify-the-sample).)

`verify` reads and translates the compiled artifacts again in every run, builds the goal
of every proposition from that translation, and asks the Lean kernel whether the theorem
you named proves that goal, whether the theorem and everything it depends on check, and
which axioms it uses (only `propext`, `Classical.choice` and `Quot.sound` are allowed,
also through an external package). The generated goals file is a convenience for
writing proofs and is never an input of the judgement: a proof written for an older or
edited file is reported as not proved. You may keep the generated file in Git for
review. Nothing is carried over from an earlier run.

**REQUIRED columns.** A column of a declared input table whose mode is REQUIRED, and
that the value model keeps, holds no NULL in every input a goal speaks about: Flowtract
adds this premise to every goal, and the data of a counterexample must satisfy it too.
That the real table has that mode is listed in the report as a premise to confirm
outside. (The report of `verify` is `flowtract-verify-output/5`, the work package `flowtract-work-package/4`, the answer of `check` `flowtract-check-output/3`.)

**Saving the result.** With `--save-result <dir>`, `verify` also writes a deterministic
document of the result (`flowtract-saved-result/6`) for review in Git, outside the Lean
project and outside its local-path packages — for example in a directory
`flowtract-results/` beside `flowtract/` (see
[Recommended layout](#recommended-layout-of-a-users-repository)); `flowtract docs
--results <dir>` compares it with the present object. It never changes the verdict or
the exit code and is never a ground for a later `verify` ([verify-guide.md](verify-guide.md)
§6.1). **A saved result contains the compiled SQL of the dependency closure, the
declared schemas, the premises and any counterexample data, which may be
confidential: check it before you commit or publish it.**

**Normal execution.** To every requirement system that has at least one proposition
Flowtract adds one of its own, with the reserved identifier
`flowtract:normal-execution`: on every input that conforms to the declared schemas and
satisfies all stated assumptions of the system, every run of the formal model succeeds
— there is a result, and no run ends with a run-time error. Its goal is
`Flowtract.Verify.runGoal model [all stated assumptions]`; you write its proof and name
it in the evidence like any other, but you cannot leave it out: without it the run ends
with 1 (reason code `normalExecutionNotProved`) even when every business proposition is
proved. The report shows it in a section of its own (`normalExecution` in JSON). Where
an error is possible, handle it in the SQL, prove from the upstream SQL that it cannot
arise, or state the property of the input that excludes it as an assumption in Lean
(it is then reported as needing confirmation outside). Flowtract itself adds only premises about
the execution environment (that a count fits INT64, that the run lies between 2000 and 2099), where
the SQL needs them, and shows them; never that an error in your data does not occur.
Two limits to know:

- **A `WHERE` guard does not discharge normal execution.** The formal semantics
  assumes no evaluation order and permits a failure of an expression of the select list
  also on a row the filter drops. `SELECT x + 1 FROM t WHERE x < 100` can therefore
  fail in the model on a row with the largest INT64, although the filter drops that
  row. The ways out are a stated assumption about the input, the `SAFE.` form of the function, or
  an `IF` or `CASE` around the expression itself. A counterexample confirmed for such a case most
  likely does not reproduce on real BigQuery, and the report says so.
- Normal execution is stated under **all** stated assumptions of the system together,
  so a system whose propositions carry assumptions that exclude each other is never
  established.

**Counterexamples.** That a proof cannot be written and that the SQL violates the
requirement are different things. To show the second, an external AI or a person
writes a counterexample candidate in Lean: the data (a constant of type
`Flowtract.Verify.Counterexample`: rows of the declared input tables, and of tables that keep
their content between runs, and what the run shows, a result table or a failure) and a theorem that these data refute the goal for
the model of this run (`Flowtract.Verify.postRefutes` for a business proposition,
`runRefutes` for normal execution). The evidence names both. `verify` reports
`counterexample` (exit code 1) only when the Lean kernel accepted that theorem for the
model rebuilt from the compiled artifacts of this run, the statement, every assumption
stated for the proposition and the data as read: the input conforms to the declared
schemas and satisfies the assumptions, the model permits the presented run, and the
run violates the statement or is not a success. The report then gives the requirement,
condition and proposition violated, the input rows, the outcome, the assumptions that
hold, and keeps what the kernel confirmed apart from the author's note. A candidate
that is not confirmed — data outside the schemas or the assumptions, a theorem about
the SQL before a change, `sorry` — is listed as not confirmed and is never called a
counterexample. Flowtract does not search for counterexamples, and finding none never
means that a requirement holds. **A counterexample is one in the formal model**:
nothing was run on BigQuery, and since the model permits results widely, a run the
model permits need not occur there. A valid proof and a confirmed counterexample for
the same proposition would be an anomaly of the checking and end with 5.

**Exit code 0 ("VERIFICATION ESTABLISHED") means**: for the formal model of the given
compiled artifacts, every formal proposition of the requirement system and the
proposition of normal execution were proved by Lean proofs, under the assumptions and
outside premises the report lists. **It does not mean**: that the requirements are the
right ones or that their Lean statements say what was meant; that an assumption or a
declared schema holds in a real environment; that anything was confirmed on real data;
that the formal semantics is what BigQuery does; that the artifacts are what production
runs; or that a release may go ahead. "No run-time error" is a statement about the
formal semantics of the SQL: quotas, permissions, resource limits and failures of the
framework or of a job are outside it, and that the compiled SQL is valid in BigQuery
stays a premise to confirm outside (which does not include the absence of
data-dependent run-time errors — that is what normal execution proves).

Other ends: 1 a proposition or normal execution is not proved, a counterexample was
confirmed, or there is nothing to verify; 2 wrong use; 3 unusable input (no `[verify]`
table, a project that does not build, a package that is missing, damaged or at another
revision — Flowtract fetches none, and the message says what to do —, no
`lake-manifest.json`, a `.flowtract` that is not the project's own, a requirement
system that cannot be read as written or uses the reserved identifier, a module or
constant in a place the rules below refuse, a compiled file of the specification that
changed during the run, and whatever `translate` refuses as input); 4 outside the
supported range (the SQL, `instruct --task repair --artifact proof`, a project
configured with `lakefile.lean`, a project built against another formal semantics than
the tool's); 5 a failure of the tool, a resource limit, a missing or different Lean
toolchain, a certificate the kernel did not confirm. A failure is never a statement
about the SQL or the proofs. Which case belongs to which class is the implementer's
judgement within the owner's rule (a project that cannot be built ends with 3 when the
input is the cause and with 5 when Flowtract's own processing failed; a specification
changed during the run ends with 3).

**The build area.** `verify`, `check`, `instruct` and `translate` build in
`<project>/.flowtract`, not in your own build output: `.lake/build` is neither read,
changed nor removed, and no `lake build` is needed afterwards for `docs` or an editor.
**Add `.flowtract/` to the `.gitignore` of your project.** Every run first takes a lock
(a second run on the same project waits) and removes `.flowtract/build`. Then it reads
the sources and the compiled Dataform or dbt artifacts together: it copies the sources
of the project and of every package `lake-manifest.json` names by a local path
(transitively, wherever the package lies; directories named `.lake`, `.flowtract` and
`.git` are left out) into a new directory of that run, reading every file twice — it
must be the same file with the same bytes, size and times at both readings —, and
`lake` compiles the copy from scratch, with an empty artifact cache. What is verified
is the content of that copy, also when you edit a source while the run is going on;
sources or artifacts that keep changing while they are read end the run with 3
(`sourcesChanging`; `read` alone can end so too). No earlier build is used again: `lake` does not
notice a compiled file that was put in place, nor a change of a file that a source
reads while it is compiled. The price is that an unchanged project
is not verified faster; for the small fixture a run takes about 40 to 60 seconds either way,
and a project with many modules of its own pays their compilation in every run.

**Packages.** What happens to a package depends on how `lake-manifest.json` names it
(the implementer's design, not approved):

- *A package at a fixed revision of a repository* (Mathlib, for example) is used as
  `lake` resolves it, and its compiled modules are used as found: a stated trust
  boundary. The axioms a proof depends on are still audited through it. Flowtract lets `lake` fetch and check out no package: before
  `lake` is started, each must be there, be a Git repository of its own and be at that revision; otherwise the run ends with 3, names every
  package that is not and says how to repair it. **Before you run `lake` yourself in a project whose packages are damaged or whose
  `lake-manifest.json` is missing, remove the whole packages directory** (usually `.lake/packages`; of a link only the link): in a damaged
  package `lake` and `git` work on a repository above it, which can be yours. The cases are in [verify-guide.md](verify-guide.md), chapter 7.
- *A package named by a local path* is copied with the project and compiled again in
  every run, so that a changed file of it — also one a source reads while it is
  elaborated — is what the next run judges. One configured by a `lakefile.lean`, or
  for which the manifest names another configuration file than `lakefile.toml`, ends
  the run with 4 (`lakefileNotToml`).
- *Flowtract's formal package* is not compiled again; every compiled module of it that
  the project loads must be the one the tool was built with (compared by size and a
  64-bit hash, which is not a cryptographic hash), otherwise the run ends with 3
  (`formalPackageNotOfThisTool`).

**Links.** Links at or above the paths you name (`--project`, every `--compiled…`
option) and above the directory of a path package are followed: after the run has the
lock these paths are resolved in one step and the entries on the way are recorded and
compared again after everything was read twice (3, `sourcesChanging`, when they
differ; 3, `namedPathNotFollowed`, when the way leads through a link the program
cannot follow itself). Links *inside* the project and inside a path package are not
followed: a symbolic link or junction there that leads to a file or a directory ends
the run with 3 (`sourcesNotCopied`).

Stated limits of reading "one moment": not noticed are a write through a memory
mapping that is undone between the two readings, file times that are set back, a link
on the way that is pointed elsewhere and back in quick succession, and a directory on
the way that is no link and is exchanged by renames and exchanged back — each needs a
program that keeps rewriting files during the verification; this part is program code
and is not proved.

**External Lean packages**, Mathlib included, can be used by requirements and proofs.
The modules `[verify]` names, and the constants of the requirement systems,
statements, assumptions and evidence themselves, must be modules and constants of the
project. The axiom audit goes through the packages (a proof that depends on an axiom a
package declares is not accepted), and the identification of the specification
includes the content of the package definitions a requirement refers to. Fetching and
building packages is outside Flowtract. The example `testdata/shop/mathlib-example`
(a requirement written with a Mathlib definition, a proof that uses a Mathlib theorem)
is established on the product path; `scripts/check_verify_mathlib.py` checks it and
that the mere presence of Mathlib changes nothing for the fixture. The verifier loads
every module the project imports into its own memory: a proof file that imports
Mathlib as a whole (`import Mathlib`) is stopped by the default memory limit (5) and needed about `--memory-limit 28000` in one measurement on the
development machine at an earlier state; import the modules you need instead.

What a verification rests on and does not prove. A report has these titles, and the full texts under the
same numbers in `trustBoundary` of `--format json`:

<!-- trust: written from the definitions by formal/scripts/WriteTables.lean; do not edit -->
1. That Flowtract's own WebAssembly build of the GoogleSQL analyzer resolves a statement as BigQuery does, and that its answers arrive unchanged
2. That the answer of the analyzer is written in the documented encoding, states the right places in the text, and gives constants the values BigQuery gives them
3. That the meaning the specification gives to a resolved statement is the one it has in GoogleSQL and BigQuery
4. That BigQuery can meet no other errors outside the result than the ones the specification lists
5. That BigQuery does not evaluate expressions on certain rows of joins, aggregates and empty inputs
6. That the real external functions, models and services satisfy their contracts
7. That a program that makes a table (Python, own materialization, compiled at run time) satisfies the contract of that table
8. That BigQuery stores no NULL array, no array with a NULL element and no -0.0 in a table (a view can show them), and that no requirement needs 0.0 and -0.0 told apart
9. That nine rules on which the documentation says nothing are what BigQuery does: rounding of AVG, rows without a partner used as values, the value shown for a group, arguments of SQL functions, their time zone, the rounding of elements of an array, what the subqueries of a statement that changes rows read, how often the array of UNNEST and the arguments of a function for each row are computed
10. That BigQuery treats INTERVAL values finer than a microsecond as it was observed to: which calculations cut them, and which fail
11. That the framework sends the statements that were translated, which no compiled artifact holds
12. That dbt adds the filter of a microbatch as Flowtract writes it; which batches ran is not known
13. That BigQuery runs a reader of a logical view as one statement with the query of the view in its place
14. That BigQuery answers a query on a materialized view with the rows of its query, as it documents
15. That the framework and BigQuery create each table with the columns derived from its SQL
16. That the shell hands the same answers to every step of a run, and that the statements of the closure run in the order of the dependencies
17. That the parser of the analyzer states the right places at which a script is cut
18. That the declared keys hold where a statement reads the tables is proved as far as is stated here; that BigQuery gives no other result where it relies on a key after rows have expired is open
19. That the functions of BigQuery have the values and the properties the specification states of them
20. That the machine code of the analyzer in this program is the correct compilation of its module
21. That lake and the Lean compiler compile the declared schemas and contracts correctly, and that packages at a fixed revision are as they are found
22. That GoogleSQL has no way to read INFORMATION_SCHEMA or __TABLES__ that Flowtract does not see, and that one statement sees one state of them
23. The Lean kernel, and the three axioms a proof may use
24. That the reading and copying of the Lean project yields its sources as they were at one moment
25. That the program which judges reads the specification that was built before the proofs
26. The code of the project and of its packages, which runs without a sandbox, and the programs of this machine
27. The build tool lake, the Lean compiler, and the program code that copies and compares the sources
28. The compiled modules of packages at a fixed revision, which are used as found
29. The Lean distribution, whose content is compared with nothing
30. What a proved goal says of the SQL of this run, and which failures it does not speak about (quotas, permissions and the like)
31. What a contract leaves open is assumed nowhere, and the real processing is confirmed outside
32. The premises of a proof that its author did not write: they come from the schemas, the SQL, the contracts, the environment and the moment of the run
33. That Dataform runs no node that depends on a failed assertion; that an assertion holds is assumed nowhere
34. That the assumptions can hold together also for input tables with rows, where the report does not say so
35. That a confirmed counterexample also happens on BigQuery: it is a run of the formal model
36. That the requirements are the right ones, and that their Lean statements say what was intended: people judge it
37. That the real input tables and existing tables are as declared or derived, views among the inputs included
38. That the compiled artifacts are what production runs, and the other facts about production that are not established
39. That the digest which identifies the formal semantics is computed correctly
40. That the identifications of specification, statements, assumptions and proofs are computed correctly
41. That a generated file whose first line fits its content was not changed by you
<!-- trust end -->

Some of them in more detail:

- the Lean kernel and toolchain and the loading of compiled modules. **That the goal a
  proof is compared with is the goal of the SQL of this run** is checked by the kernel: the
  verifier writes the model of the run a second time
  as a plain tree of numbers and strings (`Verify.Program.toTree`; equal trees mean
  equal models, `Program.toTree_injective`) and has the kernel check that the model term
  has that tree and that the theorem proves the goal for every model with that tree
  (`certPost_iff` and its siblings say that this is the goal itself); what was read of
  the requirement system and of the evidence is certified in the same way, and a
  certificate the kernel does not confirm ends the run with 5. Still trusted, not
  proved: the few lines of code that write a tree as a term, the compiled code of the
  definitions that compute the tree, the naming of statements, assumptions and theorems
  by constant, and the code that puts the questions to the kernel and records its
  answers. The theorems of the specification say what exit code 0 means *if* the
  recorded facts are true;
- `lake` and the Lean compiler; the Lean distribution (its version and revision are
  compared, its content is not); and **the compiled modules of the packages pinned to a
  revision of a repository, which are used as found**: what a proof refers to is
  checked again by the kernel, and a change, during the run, of the declarations the
  specification and the goals refer to ends the run, but a compiled module of such a
  package that was altered before the run is not detected unless a declaration covered
  by the identifications differs — and such a module can change what the project's own
  sources mean when they are compiled. Keep the package directories in a trusted
  state. (Packages named by a local path are compiled again in every run; the modules
  of the formal package are compared with the tool's, by size and a 64-bit hash);
- that the copy is the content of one moment: the two readings, the recorded entries
  of the named paths and the lock are program code, proved nowhere, with the limits
  stated above;
- **building a Lean project runs its code with your rights, also the code of a proof
  file, and there is no sandbox.** Flowtract presupposes a normal development
  environment (the owner's decision): deliberate tampering by another program, a
  compromised environment, altered tools, packages or toolchain, and malicious code of
  the project or of its packages are trust boundaries. The build in two phases and the
  identification the verifier computes bind the judgement to what the first phase gave:
  after the first phase, before any proof file of the run is compiled, the verifier
  identifies the declarations of the specification it loaded (SHA-256); the verifier
  that judges loads the modules into memory of its own, not shared with the files, and
  ends the run with exit code 3 unless it computes the same identification. This does
  not show that the first phase gave the compilation of the sources. Not excluded, and
  each able to make a run report a verification the sources do not support: a program
  that is already running when the run begins and changes compiled files while the
  first phase is built or identified (the lock holds off other runs of Flowtract, not
  other programs); code of the lakefile or of the specification modules, which runs in
  the first phase; code that changes Flowtract's executables, the Lean toolchain with
  its compiled modules, `lake`, or the memory of a running program. The
  identification, the loading into own memory and the comparison are program code, not
  a theorem. Verify proofs you do not trust in an isolated environment (a CI runner or
  a container), and start each run from a state in which no program of an earlier run
  is left;
- for a counterexample: the same certificate route as for a proof; the detail of where
  a failing run fails is computed by an evaluator for the reader and is not part of
  what the kernel confirmed.

Project layouts that are refused (the implementer's judgement): a project configured
with `lakefile.lean`, or naming by a local path a package with a `lakefile.lean` or
another configuration file than `lakefile.toml` (4); a project without
`lake-manifest.json` (3); a `.flowtract`, `.flowtract/build` or `.flowtract/lock` that
is a link, a junction or otherwise not the project's own (3; nothing is removed); a
link inside the project or inside a path package that leads to a file or a directory
(3); a named path that leads through a link the program cannot follow (3); a formal
package whose loaded modules are not the tool's (3); a module named in
`[verify]`, or a requirement system, statement, assumption or evidence constant, that
lies in another package (3); a requirement system, statement or assumption defined
outside the modules named as specification (3); a specification that imports the
proofs or the generated goals module (3); a lakefile that makes the first build phase
compile more than the specification (3). The output directories a lakefile names
(`buildDir` and the like) play no part: the commands build into the area.

## The requirement catalog

Because the validity of requirements is a human judgement, people need to be able to
read them without being fluent in Lean. The catalog viewer generates one self-contained
HTML page from a Lean project:

- purposes → goals → means → requirements → conditions → formal propositions;
- each proposition as a reading in words, in mathematical notation with the symbols it uses
  explained, and as Lean source, with its variables and the definitions it refers to opened in place;
  whatever a requirement, a premise or a target leads to is shown with its content, the other declarations by name and place
  (with explanation and source if a person wrote them);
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

Requirements and verification results are read in the same viewer, keeping apart:
proved, proved with conditions not formalized, not proved, counterexample, not
formalized, assumptions that need confirmation outside (a proof accepted in that run
depends on them), assumptions not used by the proofs of that run (which does not mean
they were shown to hold), technical failure, and "verification result not provided".
The page has five screens:
the project overview with the purpose tree (the main entrance of a review), the
requirement list, the requirement page (conditions, the human title and the reading of
each proposition, then on demand the structure table, the formula and the Lean source,
with results, premises and counterexamples in place), the difference and the reference
of terms and notation. Results come only from saved verification results given to
`flowtract docs --results <dir>` (see [verify-guide.md](verify-guide.md) §6.1): each is shown with
the comparison made when the catalog was generated — it corresponds to the present
object, it does not (re-verification needed), or the correspondence cannot be
confirmed. Only a corresponding result gives present states; any other is shown as a
record of the object it was made for, never as the present state. The comparison is not
a new verification. Without saved results the page is the plain requirement catalog.
What is shown, how states are aggregated and how a difference is judged are decided in
Lean; the page itself runs Lean definitions compiled to WebAssembly, and a short script
only passes events and changes between them and the browser. The design and the screens:
`viewer-spa-design.md`, `ui-design.md`.

**A saved verification result, and a catalog page generated from it, contain the
compiled SQL of the dependency closure, the declared schemas, the premises and any
counterexample data, which may be confidential.** Check them before you commit, share
or publish them.

## Trust boundary of running Flowtract

This section keeps two things apart: the rules the specification states, and what the
commands that exist today actually do.

### Rules the specification states

These are rules of the formal specification (`formal/Flowtract/Effects.lean`,
`formal/Flowtract/Cli.lean`). They describe what Flowtract itself is permitted to do;
that a product implementation follows them is checked on the implementation, not proved
here.

- Flowtract does not modify its input files, writes only into the output directory that
  is named, and does not replace an existing file unless told to — with one exception:
  a file that Flowtract generated and nobody has changed since. The three files
  `instruct --out` writes (the goals module, the work package, the instruction text)
  carry on their first line a marker with the SHA-256 of the rest of the file; a file
  is replaced without `--overwrite yes` only while that line is the marker for its
  present content. A file among the sources of the Lean project, or of a package it
  requires by a local path, is replaced only under this condition, whatever the options.
  If one of them was changed, or another file is in the way, nothing is written (exit
  code 3). A marker comment alone is never relied on (only someone who
  writes the hash of the changed text into the first line themselves defeats this).
- **The build area.** `verify`, `check`, `instruct` and `translate` have `lake` build a
  copy of the sources of the Lean project they are given — and of every package the
  project names by a local path —, in a directory of Flowtract's own inside that
  project, `<project>/.flowtract`. The specification's model of effects names this
  area: writing is confined to it, and the only removal is that of `.flowtract/build`,
  at the start of every run. The user's build output (`.lake/build`) is neither read, changed nor
  removed. That the shell and `lake` keep to this is program code and is checked by
  runs, not proved.
- No operation but `setup` has anything fetched from outside by Flowtract (elan, if it is the `lake` on `PATH`, may fetch a
  toolchain the project names), and none connects to BigQuery or runs SQL.
- Flowtract starts only the programs fixed for each operation.
- Every operation that runs a program works under a time limit and a memory limit
  ([defaults](#default-limits-and-the-versions-that-were-studied)). Exceeding a limit or being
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
- `flowtract assess` reads the artifact files as `read` does and the file `--metadata` names,
  runs the analyzer module that is built into the executable, starts the translator
  (`flowtract-translate`), which decides everything, and prints the diagnosis. It writes no
  file and connects to nothing. Only with `--project` does it have `lake` build the modules
  that declare the schemas, exactly as `translate` does (next item). See
  [assess-guide.md](assess-guide.md).
- `flowtract translate` reads the artifact files as `read` does, **has `lake` build the
  modules that declare the schemas in Flowtract's build area `<project>/.flowtract`** — which
  executes the project's lakefile and Lean code with your rights, without a sandbox, as
  for `verify` below —, starts the model generator (`flowtract-model`), which loads those
  compiled modules and reads one constant as a literal, runs the analyzer module that is
  built into the executable (WebAssembly without any import: it reaches no file, clock,
  environment or network) and starts the translator (`flowtract-translate`), which
  decides everything. It executes no SQL anywhere and connects to nothing itself (if the `lake` on `PATH` belongs to elan, elan may
  fetch a toolchain the project names that is not the one of this release). Outside the build area it writes at most one file, into the directory `--out` names (never the project directory itself
  nor a place the invocation reads — the artifact paths, `flowtract.toml`, the library
  directory of the project and its `.lake` directory —, an existing file only with
  `--overwrite yes` or if nobody has changed it since Flowtract generated it, and never a
  source of the project that is not such an unchanged generated file). See
  [Translating compiled SQL](#translating-compiled-sql-into-the-formal-model).
- `flowtract verify`, `flowtract check` and `flowtract instruct` read the artifact files
  and the project's `flowtract.toml`, **have `lake` build the Lean project into
  Flowtract's build area `<project>/.flowtract`** — which executes the project's
  lakefile and Lean code, also the code of a proof file, with your rights, without a
  sandbox —, run the analyzer module as `translate` does, and start the verifier (`flowtract-verify`),
  which decides everything. `verify` and `instruct` write files only with `--out`, and `verify` with `--save-result`,
  under the rules of `translate`, with the exception for unchanged generated files
  stated above. The build, the packages and the layouts that are refused: [Verifying](#verifying-a-final-table).
- `flowtract setup`, `init`, `upgrade` and `describe`: see [the table](#commands-and-exit-codes). `init` and `upgrade` write only files of the
  project, `setup` only the toolchain.
- The catalog commands write only into the named output directory, refuse an output directory
  that is inside or contains a place they read, replace an earlier catalog only with
  `--overwrite yes`, change no file that is not in the record of that catalog, and open
  no network connection; they fetch nothing.
- **Resource limits.** `read`, `assess`, `translate`, `docs`, `verify`, `check`, `instruct`, `describe`, `init`, `upgrade` and `setup` accept `--time-limit <seconds>`
  (one deadline for the whole run, at which a started program is killed
  and the work of `flowtract` itself is abandoned) and `--memory-limit <megabytes>`
  (for each program the command starts; [defaults](#default-limits-and-the-versions-that-were-studied)). `docs-site` has no limit. The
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
  process itself (about
  0.2 GiB at the peak in one measurement of `verify` on the fixture). Not
  covered by the time limit: the printing of the end. The first judgement of the command
  line, which states the limits of the run, has a fixed limit of 60 seconds and 8,192
  megabytes that no option changes; stopped by it the run ends with exit code 5. If `flowtract` itself is killed, a program it started
  ends with it on Windows; on Linux and macOS it may be left running. A run stopped by
  a limit ends with exit code 5, delivers no answer and writes no partial file (an
  output file is written whole or not at all). That a limit really stops a run is the
  work of this code and of the operating system; it is not proved. For `verify`, `check`
  and `instruct`: on Linux the compilers that `lake` starts are sampled several times a
  second, each on its own. When the memory limit is identified as the cause of a failed
  build, the run ends with 5, otherwise with 3 ("the project does not build"): Windows
  records it, Linux knows it when a compiler was stopped while being sampled, macOS has no
  memory limit. The programs `lake`
  starts end with it: on Windows through a job object; on Linux and macOS `lake` is
  started in a process group of its own, which is killed at a limit, when `lake` has
  ended and on a signal from the terminal (SIGINT, SIGTERM, SIGHUP, SIGQUIT). This Unix
  code was compiled and run on Linux x86_64 under WSL2 and on macOS arm64 by the check
  scripts only (finite runs); no case exercised the signal paths.
  If `flowtract` itself is killed outright, compilers may stay behind there; what they
  write goes into the directory of their own run, which no later run reads.
- Exit codes of the catalog commands: 0 the catalog was written; 2 wrong use; 3 the
  input is not usable (manifest, compiled modules, output directory, an option this
  version does not have, a project the generator refuses); 5 a failure of the processing
  itself: the generator could not be started, reported a failure of its own processing
  (its exit code 5: the Lean toolchain is not installed or the distribution cannot be
  loaded, the model cannot be written, an internal error after the project was read),
  ended without an exit code or with a code it does not define, the model it wrote
  cannot be read or is malformed
  (the model is the generator's own output; malformed catalog data given to `docs-site`
  is input, 3), a worker thread
  failed, or writing into the prepared output directory failed. 5 is used only where the
  cause is not the input. Not every failure can be told apart: while the generator loads
  the project's compiled modules, an unreadable module of the Lean distribution looks
  like an unreadable module of the project and is reported as unusable input (3); an
  error raised while the project's declarations and sources are extracted is reported as
  3 even if its cause is a defect of the generator; a generator that is missing
  where it is expected is reported as unusable input (3). A required toolchain that is
  not installed is a problem of the execution environment and ends with 5: no operation but
  `setup` has it fetched, and the message names `flowtract setup`. 1 is used by `verify` and `check` only (for example a proposition is not proved, a
  counterexample is confirmed, or an output column has another name than the
  specification states), 4 by `read`, `translate` and the verification commands (see below).
- No command connects to a database or runs SQL; there is no code for it.
