# Flowtract

Formal verification for data pipelines built with Dataform or dbt on BigQuery, using
Lean 4 for requirements and proofs and Rust for the command line.

> **Status: early development.** What exists today: the formal specification of the
> product, written and machine-checked in Lean; a requirement catalog viewer; a command
> that reads the compiled artifacts of Dataform and dbt (`flowtract read`); a command
> that converts the compiled SQL of a table and of its dependencies into the formal model
> for a small fragment of GoogleSQL (`flowtract translate`); and the verification
> itself: `flowtract instruct` generates the proof goals and a work package,
> `flowtract check` checks drafts, and `flowtract verify` checks Lean proofs — and
> counterexample candidates — with the Lean kernel. One table of the fictional test
> project (`mart.valid_orders`) was verified end to end from real Dataform and dbt
> artifacts, including the proof that no run of its formal model fails. The supported SQL is very
> small (one table, a filter, two value types), incremental tables are refused, and
> the distribution is being prepared: development builds (pre-releases, not stable
> versions) are to be published on GitHub Releases, and until the first one is on the
> release page Flowtract is built from source (see
> [Installation and a first run](#installation-and-a-first-run)). On 2026-12-15 the
> owner approved the basic design and the direction of the implementation of phase E3 —
> not the validity of the individual propositions, of the formalization or of the
> implementation — and ordered the phases E3.5 (completion of the formal guarantees,
> build area, external Lean packages) and E4 (checking of counterexamples). The
> implementer's work on both is described in this file; **nothing of it is approved by
> the owner**, and its final state was run on one Windows development machine only
> (what ran on which system is listed under [Current status](#current-status)).
> What a successful verification means and does not mean is stated under
> [Verifying](#verifying-a-final-table).
> Since then the owner approved the basic design and the work of E3.5, E4, E4.5, E5-A
> and E5-B (not the validity of what was written) and ordered phase E5-C1: readings of
> formal propositions in Japanese as a product function, structured descriptions for
> people, REQUIRED columns as premises of the proof goals, and saved verification
> results. The implementer's work on E5-C1 is described under
> [Current status](#current-status); **nothing of it is approved**.
> On 2026-12-18 the owner reviewed E5-C1 and approved its basic design and work (not the
> validity of any proposition, reading or piece of code) and ordered phase E5-C2: human
> vocabulary and a human title for every formal proposition, a quality check of the
> readings, and the product viewer with the purpose tree, verification results,
> counterexamples, premises and saved results. The implementer's work on it ended at
> `0a9373e` and is summarised under [Current status](#current-status). On 2026-12-19 the
> owner, after reviewing the screens, decided on the open items and ordered phase E5-C3
> (under way; its state is under [Current status](#current-status)): a re-evaluation of
> every condition against its propositions, normal
> execution as a requirement Flowtract adds to every specification, a simpler overview
> page, and the remaining questions of the distribution. These are decisions on policy;
> **nothing that was written in E5-C2 or E5-C3 is approved as to its validity**.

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

## Installation and a first run

Flowtract is distributed as **development builds**: pre-releases on the
[Releases page](https://github.com/januaraid/flowtract/releases) of this repository,
with tags of the form `v0.1.0-dev.N`. They are not stable versions, they are not
code-signed, and a later build may change commands, formats and the formal
specification. There is no installer and no package of a package manager yet (planned;
see [Current status](#current-status)). The officially supported systems are Windows
x86_64, Linux x86_64 and macOS arm64.

> **The development builds are withdrawn at present.** On 2026-12-17 the owner had the two
> published pre-releases, `v0.1.0-dev.1` and `v0.1.0-dev.2`, turned back into drafts:
> notices of third-party components were missing from the archives (mimalloc, the
> mingw-w64 runtime; see [docs/licence-study.md](docs/licence-study.md)). Until a new build
> is published the download steps below cannot be followed; Flowtract can be built from
> source ([Building from source](#building-from-source)). The tags are unchanged.

State of this procedure, exactly: the archives are built, checked and tried by the
workflow `.github/workflows/release.yml` (it unpacks each archive in a clean directory
and runs the steps below up to the established verification of the sample, on the three
systems). A trial run of that workflow, which publishes nothing, succeeded on the three
systems on an earlier commit (`5817a09`), after a first trial had failed in the release
tooling, which was changed since; a finite run, not a proof, and in a trial run the
sample is pointed at the commit of the run, so that the lakefile a user gets is not
what was tried; a further trial succeeded on the three systems on `33c192c`. The first
development build, `v0.1.0-dev.1` (a pre-release, built from `33c192c`), was published
by that workflow on 2026-12-16, after its archives had been built, checked and tried on
the three systems in the same run. What was then tried by hand with the published
archives, following this section (finite runs, not proofs): on one Apple Silicon Mac
(macOS arm64) the archive was downloaded, its checksum compared, and the steps below
reached VERIFICATION ESTABLISHED with exit code 0 for the Dataform and for the dbt
sample — elan was not installed anew for that trial but taken from a directory of an
earlier trial on the same machine, and other checks were running on the machine at the
time. On one Windows machine the first run failed at `lake update` with Git's
"Filename too long" and then succeeded, with exit code 0, once Git was allowed long
paths (see "Things to know" below); the `README.txt` inside the archives of
`v0.1.0-dev.1` does not say this; the second development build, `v0.1.0-dev.2`
(published the same day from `680db0f`; the same code, changed documents), has the
note in its `README.txt`, and nothing else of it was tried by hand. Not tried by hand: the published Linux archive. What
a release was actually tried on is on its release page.

### What you need

- **The archive of your system** from the release page:
  `flowtract-<version>-windows-x86_64.zip`, `flowtract-<version>-linux-x86_64.tar.gz` or
  `flowtract-<version>-macos-arm64.tar.gz`. The archives of `v0.1.0-dev.1` are 140 MB
  (Windows; 476 MB unpacked), 256 MB (Linux; 987 MB unpacked: there all four Lean
  programs contain the Lean library) and 225 MB (macOS; 828 MB unpacked). The release
  page states the sizes.
- **Git**.
- **Lean**, through its toolchain manager [elan](https://github.com/leanprover/elan)
  (about 3 GB on disk). Flowtract uses the toolchain for checking proofs and takes its
  shared libraries from it, so every operation needs it, `read` too. It is installed once, in the
  steps below; after that Flowtract finds it by itself and nothing has to be set.
- Dataform or dbt only to compile a pipeline of your own; the sample comes with compiled
  artifacts.

Not needed: Rust, a C or C++ compiler, Bazel, a WebAssembly toolchain, Docker, WSL,
Python, administrator rights. Flowtract itself connects to nothing. The Lean packages
your project requires — among them the Flowtract Lean package, from this repository —
are fetched by you, once, with `lake`, the build tool of Lean (the steps below);
Flowtract does not fetch them.

### Install

**1. Lean**, if you do not have it yet. Install elan as its
[README](https://github.com/leanprover/elan#installation) says — Windows (PowerShell):

```powershell
curl.exe -O --location https://elan.lean-lang.org/elan-init.ps1
powershell -ExecutionPolicy Bypass -f elan-init.ps1
```

Linux and macOS:

```sh
curl https://elan.lean-lang.org/elan-init.sh -sSf | sh
```

Then, in a new terminal, install the toolchain of the release (the file `VERSION` of the
archive names it):

```sh
elan toolchain install leanprover/lean4:v4.36.0
```

**2. Flowtract.** Nothing is installed outside the directory you unpack; removing it removes
Flowtract. Replace `v0.1.0-dev.N` and `0.1.0-dev.N` by the release you chose.

Windows (PowerShell):

```powershell
$tag = "v0.1.0-dev.N"; $name = "flowtract-$($tag.Substring(1))-windows-x86_64"
curl.exe -sSfLO "https://github.com/januaraid/flowtract/releases/download/$tag/$name.zip"
curl.exe -sSfLO "https://github.com/januaraid/flowtract/releases/download/$tag/$name.zip.sha256"
(Get-FileHash "$name.zip" -Algorithm SHA256).Hash.ToLower(); Get-Content "$name.zip.sha256"   # the same value twice
Expand-Archive "$name.zip" -DestinationPath .
$env:Path = "$PWD\$name\bin;$env:Path"
flowtract --version
```

Linux (bash) and macOS (zsh, bash):

```sh
tag=v0.1.0-dev.N; name=flowtract-${tag#v}-linux-x86_64      # on a Mac: ...-macos-arm64
curl -sSfLO "https://github.com/januaraid/flowtract/releases/download/$tag/$name.tar.gz"
curl -sSfLO "https://github.com/januaraid/flowtract/releases/download/$tag/$name.tar.gz.sha256"
sha256sum -c "$name.tar.gz.sha256"                           # on a Mac: shasum -a 256 -c ...
tar -xzf "$name.tar.gz"
export PATH="$PWD/$name/bin:$PATH"
flowtract --version
```

`flowtract --version` prints the release tag, the commit, that it is a development
build, and the `[[require]]` entry a Lean project uses for the Lean package of that
release. The setting of the search path above holds for the current terminal session;
to keep it, add the `bin` directory to the search path of your account. Keep the
unpacked directory together: `flowtract` starts four other programs from its own
directory. The file `README.txt` in the archive repeats these steps; `VERSION` has the
identification of the build; `THIRD-PARTY-NOTICES.md` and `licenses/` have the notices
of the third-party software in the executables.

**The executables are not code-signed** (signing is an open item). A checksum shows
that the download is the published file, not who built it. On macOS a file downloaded
with a web browser is marked as quarantined and an unsigned program from it is not
started; a download with `curl`, as above, is not marked. If you used a browser, the
mark can be taken off the one unpacked directory with
`xattr -dr com.apple.quarantine <directory>` after comparing the checksum; do not
switch Gatekeeper off for the whole system. On Windows, SmartScreen may warn when a
downloaded program is started from Explorer.

### A first run: verify the sample

The archive contains `examples/shop`: the fictional shop of this repository — a Lean
project with the requirements and proofs of the table `mart.valid_orders` for Dataform
and one for dbt, and the compiled artifacts of both.

Windows (PowerShell):

```powershell
git config --global core.longpaths true   # Windows only, once; see "Things to know" for why and for a way without it
cd "$name\examples\shop\dataform\flowtract"
lake update      # fetches the Flowtract Lean package of the release; writes lake-manifest.json
lake build       # compiles what the sample uses of it
cd ..\..
flowtract verify --framework dataform --dialect googlesql --engine bigquery `
  --project dataform\flowtract --compiled artifacts\dataform\compile.json `
  --target flowtract-fixture.mart.valid_orders
$LASTEXITCODE
```

Linux and macOS:

```sh
cd "$name/examples/shop"
(cd dataform/flowtract && lake update && lake build)
flowtract verify --framework dataform --dialect googlesql --engine bigquery \
  --project dataform/flowtract --compiled artifacts/dataform/compile.json \
  --target flowtract-fixture.mart.valid_orders
echo $?
```

Expected: exit code 0 and a report that begins `VERIFICATION ESTABLISHED: every formal
proposition of the requirement system of flowtract-fixture.mart.valid_orders (3) is
proved, and so is the normal execution of the pipeline under the stated assumptions.`
What exit code 0 means, and what it does not, is under
[Verifying a final table](#verifying-a-final-table). On the one Windows machine this
was tried on, `lake update` took about 5 seconds, `lake build` 11 to 13 seconds (it
compiles the about twenty modules of the Flowtract package the sample imports, not the
whole package) and one `verify` 10 to 33 seconds; the first use of a toolchain adds its
download.

The same table from the three dbt compile results, and the translation alone (which is
not a verification):

```sh
(cd dbt/flowtract && lake update && lake build)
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
  almost always. `git config --global core.longpaths true` changes the setting of Git
  for your account; to change nothing permanently, set it for the current PowerShell
  session instead: `$env:GIT_CONFIG_COUNT = "1"; $env:GIT_CONFIG_KEY_0 =
  "core.longpaths"; $env:GIT_CONFIG_VALUE_0 = "true"`. This was found when the
  published archive of `v0.1.0-dev.1` was first tried on a Windows machine; the
  `README.txt` inside that archive and the README at that tag do not say it. With the
  setting, the steps above ended with exit code 0 on that machine (one run).
- `read` connects to nothing and fetches nothing: without the Lean toolchain it ends with
  exit code 5 and prints the one command that installs it.
- `verify` builds the Lean project into a directory `.flowtract` inside it (keep it out
  of Git) and leaves the project's own `.lake/build` alone. `translate` builds the
  modules that declare the schemas in the same way, in the same directory; neither
  reads the project's ordinary build output.
- `lake update` writes `lake-manifest.json`, which pins the exact commit of every
  package: commit that file with a project of your own.

### A project of your own

`flowtract init --out <dir> [--name <Module>]` writes a new one (it overwrites nothing,
writes nothing if one of its files exists, and connects to nothing). A Lean project that
Flowtract verifies selects the Lean toolchain of the release in its `lean-toolchain` file
(the line is in `VERSION` and in the sample) and requires the Flowtract Lean package of
the release in its `lakefile.toml`, from the tag that holds that package only:

```toml
[[require]]
name = "flowtract-formal"
git = "https://github.com/januaraid/flowtract"
rev = "lean-v0.1.0-dev.N"
```

Development builds up to `v0.1.0-dev.2` used `rev = "v0.1.0-dev.N"` with
`subDir = "formal"`. `flowtract upgrade --project <dir>` reports what to change for the
release you run (and the changes of how specifications are written since), and changes
those lines and `lean-toolchain` only with `--apply yes`.

The revision must be the release your `flowtract` comes from: `verify` compares the
semantics digest of the package the project is built against with its own, and a
difference never establishes a verification (the report then says to make the revision
the release that `flowtract --version` names and then to have `lake` take up the change,
with a damaged or linked packages directory removed first). The version and
the tag are provenance only; what a result is bound to is identified by content.
The layout of such a project is under
[Recommended layout of a user's repository](#recommended-layout-of-a-users-repository).

The practical guides, `docs/verify-guide.md` and `docs/translate-guide.md`, are written
**in Japanese only** (a gap for readers of English); this file is the English account.

### Building from source

Needed only to work on Flowtract itself. The checks of this repository and the catalog
are under [Building and generating the catalog](#building-and-generating-the-catalog).

What you need:

- **Lean**, through [elan](https://github.com/leanprover/elan); the toolchain is pinned
  in `formal/lean-toolchain` and fetched by elan at the first build. `lean` and `lake`
  must be on `PATH` when the verification commands run; the shared libraries of the
  toolchain are found by Flowtract itself.
- **Rust**, through rustup (pinned in `rust-toolchain.toml`).
- **Python 3.10 or later**, only for the check scripts of this repository (the scripts
  that need it stop with a message on an older Python; the Python that came with the
  Mac of the trial below was older).
- **The analyzer bundle** (`flowtract_analyzer.wasm`, `flowtract_analyzer.desc`): the
  GoogleSQL analyzer as a WebAssembly module, embedded into the command line when it is
  built. It is not committed. For a build from source it can be obtained in two ways: build it from
  the recipe in `analyzer/` (Linux x86_64, tens of minutes), or download the artifact
  `analyzer-module` of a run of the workflow "Analyzer module" — which GitHub gives to
  logged-in users only and keeps for a limited time. (A release archive needs neither: the module is inside its `flowtract`.) `analyzer/bundle.sha256` states the
  SHA-256 the two files must have. Without the bundle the build succeeds, and
  `translate`, `instruct`, `check --artifact proof` and `verify` end with exit code 5;
  `read` and the catalog commands work.
- Dataform or dbt are needed only to compile a project of your own; the fixture of this
  repository comes with compiled artifacts.

Rough sizes, from **one** first-installation trial on an Apple Silicon Mac with 16 GB
of memory, made at the state of phase E3 (an earlier state than the one this file
describes; not measured again): about 7.3 GB of disk for the whole trial directory
including optional tools (Dataform, dbt, Node, a Python), about 5.3 GB for Flowtract
alone, of which the Lean toolchain is 3.0 GB; the product peaked at about 1.5 GB of
memory. That trial reached an established verification of the fixture, but not from
public information alone: the gaps it found (the bundle, how the executables are put
together, the Python version, no installation section, no command block) are what the
release archives and this section answer. The present state (commit `a933fc5`) was later built and run on
the same Mac, in the same trial directory, by the developers and not as a second
first-installation trial; with Mathlib fetched for the Mathlib example that directory
is about 15 GB.

```sh
# 1. the specification and the four Lean executables
cd formal
lake build
lake build flowtract-model flowtract-read flowtract-translate flowtract-verify
cd ..

# 2. the command line, with the analyzer bundle embedded
export FLOWTRACT_ANALYZER_BUNDLE=/absolute/path/to/the/bundle/directory
cargo build --release
```

This leaves `flowtract` and `flowtract-dev` in `target/release/` and the Lean
executables in `formal/.lake/build/bin/`. There are two ways to run them:

- **Development form (nothing to assemble).** `flowtract-dev <operation>` takes the
  places of the Lean executables as its first options: `--verifier <flowtract-verify>
  --generator <flowtract-model>` for `verify`, `check` and `instruct`, `--translator
  <flowtract-translate> --generator <flowtract-model>` for `translate`, `--reader
  <flowtract-read>` for `read`, and optionally `--analyzer-bundle <dir>` instead of the
  embedded bundle. All other options are those of the product.
- **Product form.** `flowtract` expects the four Lean executables **in its own
  directory**: copy the five executables (`flowtract`, `flowtract-model`,
  `flowtract-read`, `flowtract-translate`, `flowtract-verify`) into one directory, say
  `<somewhere>/bin`. For `translate`, `flowtract-model` also needs the compiled formal
  package beside it, at `<somewhere>/lib/lean` (a copy of, or a link to,
  `formal/.lake/build/lib/lean`); without it `translate` ends with exit code 5 and says
  that the compiled formal package was not found. `scripts/release_package.py` does this
  assembly for a release archive.

A first run, on the fictional shop of this repository (from the repository root; the
same table from the Dataform artifact and from the three dbt compile results):

```sh
A=testdata/shop/artifacts/real
T=flowtract-fixture.mart.valid_orders

# product form
flowtract verify --framework dataform --dialect googlesql --engine bigquery \
  --project testdata/shop/dataform/flowtract --compiled $A/dataform/compile.json \
  --target $T
flowtract verify --framework dbt --dialect googlesql --engine bigquery \
  --project testdata/shop/dbt/flowtract --compiled $A/dbt/creation \
  --compiled-incremental $A/dbt/incremental --compiled-full-refresh $A/dbt/full-refresh \
  --target $T

# development form (the same runs, straight from the source tree)
B=formal/.lake/build/bin
target/release/flowtract-dev verify --verifier $B/flowtract-verify --generator $B/flowtract-model \
  --framework dataform --dialect googlesql --engine bigquery \
  --project testdata/shop/dataform/flowtract --compiled $A/dataform/compile.json \
  --target $T
target/release/flowtract-dev verify --verifier $B/flowtract-verify --generator $B/flowtract-model \
  --framework dbt --dialect googlesql --engine bigquery \
  --project testdata/shop/dbt/flowtract --compiled $A/dbt/creation \
  --compiled-incremental $A/dbt/incremental --compiled-full-refresh $A/dbt/full-refresh \
  --target $T
```

Expected: a report that begins with `VERIFICATION ESTABLISHED` for
`flowtract-fixture.mart.valid_orders`, exit code 0, the three business propositions reported as proved and, in its own
section, normal execution reported as proved. A run took about 10 seconds on the
Windows development machine (Dataform 9.9 to 10.1 s, dbt 10.2 to 10.3 s; three runs
each). The run builds the Lean project of the fixture into a directory `.flowtract`
inside that project, which is ignored by Git; the fixture projects need no `lake build`
of their own for `verify` or for `translate`, which both build a copy of the sources
there. What exit code 0 means, and what it does not, is under
[Verifying a final table](#verifying-a-final-table).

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
| **External AI** (any model; optional and replaceable) | Drafting Lean propositions from a conversation with people, amending them, writing proofs and counterexample candidates. Its output is untrusted input and it never approves anything. |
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

Requirements and verification results are read in the same viewer, keeping apart:
proved, proved with conditions not formalized, not proved, counterexample, not
formalized, assumptions that need confirmation outside (a proof accepted in that run
depends on them), assumptions not used by the proofs of that run (which does not mean
they were shown to hold), technical failure, and "verification result not provided".
Since phase E5-C2 (the implementer's work; not approved) the page has five screens:
the project overview with the purpose tree (the main entrance of a review), the
requirement list, the requirement page (conditions, the human title and the reading of
each proposition, then on demand the structure table, the formula and the Lean source,
with results, premises and counterexamples in place), the difference and the reference
of terms and notation. Results come only from saved verification results given to
`flowtract docs --results <dir>` (see `docs/verify-guide.md` §6.1): each is shown with
the comparison made when the catalog was generated — it corresponds to the present
object, it does not (re-verification needed), or the correspondence cannot be
confirmed. Only a corresponding result gives present states; any other is shown as a
record of the object it was made for, never as the present state. The comparison is not
a new verification. Without saved results the page is the plain requirement catalog.
What is shown, how states are aggregated and how a difference is judged are decided in
Lean; the browser only draws. The design and the screens: `docs/viewer-spa-design.md`.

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
`flowtract-dev translate-input`), the verification commands (`flowtract instruct`,
`flowtract check`, `flowtract verify`, with development forms of the same names in
`flowtract-dev`), the description for external AI (`flowtract describe`), and the
commands that write and update a user's Lean project (`flowtract init`,
`flowtract upgrade`, with development forms of the same names).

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
  directory of the project and its `.lake` directory —, an existing file only with
  `--overwrite yes` or if nobody has changed it since Flowtract generated it, and never a
  source of the project that is not such an unchanged generated file). See
  [Translating compiled SQL](#translating-compiled-sql-into-the-formal-model).
- `flowtract verify`, `flowtract check` and `flowtract instruct` read the artifact files
  and the project's `flowtract.toml`, **have `lake` build the Lean project into
  Flowtract's build area `<project>/.flowtract`** — which executes the project's
  lakefile and Lean code, also the code of a proof file, with your rights, without a
  sandbox, and may make elan fetch a toolchain the project names —, run
  the analyzer module as `translate` does, and start the verifier (`flowtract-verify`),
  which decides everything: it translates the SQL again, reads the requirement systems
  and the evidence from the compiled modules as literals (no code of the project is
  evaluated by it), asks the Lean kernel about every theorem, and builds the report.
  The build area: every run takes a lock, removes `.flowtract/build` and compiles the
  project's own modules again from their sources, in a new directory of that run and
  with an empty artifact cache; **nothing an earlier run compiled of the project is
  used again, so an unchanged project is not verified faster.** The user's build
  output (`.lake/build`), the sources, `flowtract.toml` and `lake-manifest.json` are
  not written; `translate`, `docs` and an editor keep using `.lake/build`, and no
  `lake build` is needed after a verification. The build has two phases, the
  specification first and the proofs second. After the first phase the verifier
  computes an identification (SHA-256) of the declarations it loaded as the
  specification; the verifier that judges loads the compiled modules into memory of
  its own, computes the identification again and ends the run with exit code 3 unless
  the two are equal, so that a compiled specification changed after the first phase —
  left changed or put back — is not what is judged (what this does not close is under
  [Verifying](#verifying-a-final-table)). **External Lean packages, Mathlib included,
  can be used.** A package pinned to a revision of a repository is used as `lake`
  resolves it, its compiled modules as found (a stated trust boundary). A package
  named by a local path is copied with the project and compiled again in every run.
  The compiled modules of Flowtract's formal package are used as found only when they
  are those the tool was built with (3 otherwise); the Lean distribution is compared
  by version and revision. Flowtract itself fetches nothing and lets `lake` fetch and
  check out no package, nor download the compiled release of one. Before `lake` is
  started, every package pinned to a revision must be there, be a Git repository of its
  own and be at that revision; otherwise the run ends with 3, names every package that is
  not and says how to repair it. **Before you run `lake` yourself in a project whose
  packages are damaged or whose `lake-manifest.json` is missing, remove the whole
  packages directory** (usually `.lake/packages`; of a link only the link): in a damaged
  package `lake` and `git` work on a repository above it, which can be yours. The cases
  are in `docs/verify-guide.md`, chapter 7. Refused: a project
  configured with `lakefile.lean`, or naming by a local path a package with a
  `lakefile.lean` or another configuration file (4), a project without
  `lake-manifest.json` (3; remove the packages directory if there is one, then run
  `lake update` once), a `.flowtract` that is a link or
  otherwise not the project's own (3; nothing is removed), a link inside the project
  or inside a path package that leads to a file or a directory (3). The details are
  under [Verifying](#verifying-a-final-table). `verify` and `instruct` write files only with `--out`,
  under the rules of `translate`, with the exception for unchanged generated files
  stated above. See [Verifying](#verifying-a-final-table) and `docs/verify-guide.md`.
- The catalog commands write only into the named output directory, refuse an output directory
  that is inside or contains a place they read, replace an earlier catalog only with
  `--overwrite yes`, change no file that is not in the record of that catalog, and open
  no network connection; they fetch nothing.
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
  process itself (it no longer compiles the analyzer module when it starts; about
  0.2 GiB at the peak in one measurement of `verify` on the fixture). Not
  covered by the time limit: the printing of the end, and the first judgement of the
  command line by `translate`. If `flowtract` itself is killed, a program it started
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
  write goes into the directory of their own run, which no later run reads. An earlier
  form of the stop was tested with stand-in programs on one Windows development machine
  and, as part of `cargo test`, on GitHub runners for Linux x86_64, Windows x86_64,
  macOS arm64 and macOS x86_64 in phase E3, where the tests passed (on macOS they test
  the time limit; there is no memory limit there).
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
  not installed is a problem of the execution environment and ends with 5. `verify`,
  `check`, `instruct` and `translate` first have elan fetch it, within the time limit;
  `read`, `docs` and `import-bq-schema` fetch nothing and name the command that installs
  it. 1 is used by `verify` and `check` only (for example a proposition is not proved, a
  counterexample is confirmed, or an output column has another name than the
  specification states), 4 by `read`, `translate` and the verification commands (see below).
- No command connects to a database or runs SQL; there is no code for it.

## Current status

Available now:

- The **formal specification of Flowtract itself** in Lean 4 (`formal/Flowtract`): the
  model of requirement verification, verdicts, the
  identification of evidence, reports and exit codes, the command-line contract, the
  permitted effects, the work interface for external AI, the catalog, a first
  fragment of SQL semantics, and a model of incremental updates (see [Layout of this repository](#layout-of-this-repository)).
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
  comparisons. Since phase E4.5 (implementer's work, not approved) the module is no
  longer compiled at every start: the build of the executable compiles it to machine
  code for the base instruction set of the target and embeds that code; the product
  contains no WebAssembly compiler, keeps no cache and reads compiled code from no
  file. Trusted, and stated in every answer of `translate`: the output of the compiler
  at build time and that it corresponds to the module, which rests on the build and
  not on a check at run time. The executable grew from about 39 MB to about 84 MB on
  one Windows machine. The licence notices are `distribution/THIRD-PARTY-NOTICES.md`
  and `analyzer/THIRD-PARTY-NOTICES.md`; open points of redistribution are listed in
  docs/completion-plan.md (chapter 6, E45-8). The first development build, `v0.1.0-dev.1`,
  was a pre-release; both published development builds were turned back into drafts on
  2026-12-17, and no new binaries are distributed until the licence questions are
  settled (owner decision 2026-12-17).
- A **formal semantics of the statements that write a table** (`CREATE OR REPLACE TABLE
  … AS`, `INSERT … SELECT`, `MERGE` by key) and theorems that they agree with the update
  model, under stated premises (`formal/Flowtract/GoogleSql/Dml.lean`, `GoogleSql/DmlEquiv.lean`).
  No product command uses them. That a framework actually sends these statements is not
  proved by them and stays a trust boundary.
- **The verification** (phase E3: `flowtract instruct --task prove`, `flowtract check`
  and `flowtract verify`; the owner approved its basic design and direction on
  2026-12-15, not the validity of what was written; see
  [Verifying](#verifying-a-final-table)). For the fictional test project, `verify` ends
  with exit code 0 for `mart.valid_orders` from the real Dataform artifact and from the
  real dbt compile results, with three business propositions (every amount is positive;
  no row that does not come from a qualifying order; every qualifying order is output)
  and normal execution. The Lean proofs of the three propositions were written by a
  separate AI session from the generated work package alone (251 lines; a second such
  session wrote them again in 140 lines and one build), and so was the proof of normal
  execution (26 lines, one build). The sessions were started by the implementing AI on
  the same machine: this is not an independent user study. Cases that must not be
  established (no proof, a wrong proof, `sorry`, an extra axiom, the filter removed
  from the SQL with the old proof left, unsupported SQL, no proposition, an unstated
  assumption, an edited generated file, no proof of normal execution, a statement
  defined in a proof module, compiled files of an earlier or weaker requirement left
  in place, a requirement that reads a file while it is compiled, a proof file that
  replaces compiled files while it is built or starts a program that keeps swapping
  one) end with a code other than 0 in `scripts/check_verify.py`.
- **Phase E5-C2** (ordered by the owner on 2026-12-18, after the owner reviewed the
  completion report and the prototype of E5-C1; the implementer's work ended at
  `0a9373e`; on 2026-12-19 the owner decided on its open items, which approves none of
  what was written). Its focus: the owner found the readings of E5-C1 understandable where
  human vocabulary existed and hard to follow where Lean names remained, so E5-C2 gives
  every formal proposition a human title and human vocabulary, adds a mechanical
  quality check of the readings (independent of `verify`: missing vocabulary never
  changes a verdict), proves first that the check of a displayed reading is sound, and
  builds the product viewer — project overview and purpose tree, requirement list,
  requirement pages, difference, reference — with verification results,
  counterexamples, premises and conditions without a proposition, also from saved
  results. E6 and later phases are not started; no new binary is published (the
  plan: docs/completion-plan.md §5.7).
  What was built, as recorded at `cf9c14d` (the implementer's record; nothing is
  approved; the account is docs/completion-plan.md §3.22 to §3.25, the reviews
  docs/formal-review.md R35 to R53, the owner items C2-1 to C2-18 with their decisions in
  chapter 6 of the plan): a soundness theorem for the check of a displayed reading (`check_sound`,
  `readback_sound`: when the check succeeds, the structure read back from the displayed
  text corresponds to the original proposition; docs/readback-design.md chapter 14; the
  generator itself is not proved, and that the Japanese means the right thing is not
  guaranteed); a human title (`題名:` paragraph) for every proposition listed with a
  requirement of Flowtract's own specification, and human vocabulary for most of the
  definitions those propositions use; a quality check of the readings, written by
  `flowtract docs` next to the catalog data (`quality.json`, `quality.txt`; it never
  affects `verify`); titles, purposes and condition texts taken out of what the
  verifier interprets; the descriptions of all 33 requirements migrated to their
  structured roles; the states of proof aggregated in Lean; and the product viewer
  (below, [The requirement catalog](#the-requirement-catalog)). Nineteen independent
  reviews were made; no review is called passed. The final checks on the three
  supported systems and in a browser are recorded in §3.25 of the plan.
- **Phase E5-C3** (ordered by the owner on 2026-12-19; nothing of it is
  approved). State `3b3264f5`; the implementer's work is finished and waits for
  the owner's review; the checks are recorded in §3.29 of the plan:
  every condition was evaluated again against its propositions (34 requirements, 323
  conditions, 288 with propositions, 35 without; docs/condition-evaluation.md), and each
  has a scene of use; the specification states the output columns of the final table
  (name, type, order), and a difference from the SQL prevents an established
  verification; normal execution is a
  requirement Flowtract adds to every requirement system; packages are looked at before
  `lake` is started and never fetched by Flowtract; a change of titles, purposes
  or descriptions no longer asks for a new verification; the overview page is simpler;
  the Lean executables use the shared libraries of the installed Lean toolchain; the
  principles by which Flowtract is developed are a project of their own in the catalog.
  What changed, what is not
  guaranteed and what was checked: docs/completion-plan.md §3.26 to §3.29; the open
  items: its chapter 6, C3-2 to C3-8. No new binary is published in this phase.
- **Phase E5-C1** (ordered by the owner on 2026-12-17; implemented by AI; on 2026-12-18
  the owner approved its basic design and work — **not the validity of what was
  written**; the final state of the implementer's work is `bddecfe`, and the
  prototype is published at https://januaraid.github.io/flowtract/prototype-e5c1/).
  What follows is the record at `c1ea670`, written before the owner's review. The state described is commit `c1ea670`; the account
  is docs/completion-plan.md §3.19 to §3.21, the reviews docs/formal-review.md (R24 to
  R34; a review is neither a mathematical guarantee nor an approval), the open owner
  items its chapter 6 (C1-1 to C1-9). At that commit E5-C2 was not started.
  - *REQUIRED columns.* That a column of a declared input table with the mode REQUIRED
    holds no NULL is now a premise of every proof goal, added by Flowtract (the author
    writes nothing twice), and the data of a counterexample must satisfy the same
    definition. The report lists those columns as premises to confirm outside.
    Constraints BigQuery does not enforce (PRIMARY KEY, FOREIGN KEY) are never premises.
    The formats of `verify`, of the work package and of `check` are now `/3`
    (`flowtract-verify-output/3`, `flowtract-work-package/3`,
    `flowtract-check-output/3`; `flowtract-translate-output` stays `/2`): a `/2` report
    said "proved" also about inputs with NULL in such a column.
  - *Readings of formal propositions in words.* The catalog shows a Japanese reading of a
    proposition only when the displayed text reads back, from the text and the grammar
    alone, to exactly one logical structure (theorems of the specification) and the term
    rebuilt from that structure equals the proposition (checked on every run by program
    code); otherwise the original Lean is shown. That the Japanese wording is right and
    that a reader understands it are not guaranteed (docs/readback-design.md). New
    requirement REQ-49 (33 requirements then; its wording is the implementer's).
    Whether a reading can be made never changes a verification result.
  - *Structured descriptions.* The texts shown to people (overview, purposes, requirement
    and condition texts, scenes of use per condition) have typed roles in Lean. The
    verifier does not read them, and they never change a verdict or an exit code.
    `flowtract docs` now reads requirement systems written as `Spec.System`.
  - *Saved verification results.* `flowtract verify --save-result <dir>` writes one
    deterministic document per target (`flowtract-saved-result/2`): the results, what
    to confirm outside, the conditions without a proposition, counterexamples, the
    compiled SQL of the dependency closure and its dependencies, the copied source
    files and nine identifications — no time, no path of the machine. It may contain
    confidential SQL; whether to commit or publish it is the user's choice.
    `flowtract docs --results <dir>` takes such documents into the catalog data without
    compiling or proving, and marks each as corresponding to the present object, as
    needing re-verification, or as not confirmable. A saved result is never a ground for
    a new `verify`, and correspondence does not show that it is correct or that
    Flowtract wrote it. The page does not show saved results yet. See
    `docs/verify-guide.md` §6.1.
  - *Smaller changes.* Refusals of the build area say which path, why and what to do;
    the build embeds only the pinned analyzer module; Windows release builds link
    reproducibly; `flowtract docs` now finds the compiled modules of required packages
    without `lake env` (a defect that was also in the published development builds).
  - *Distribution and licences.* A study of how to distribute the Lean package
    (docs/distribution-study.md; a proposal, not done) and of the licences of the
    published archives (docs/licence-study.md; not legal advice). Missing notices were
    found and added for future archives; the two published development builds were
    turned back into drafts; no new binary is published.
  - *Run where (finite runs, not proofs).* At `c1ea670` on one Windows x86_64 machine:
    the build, the commit and the phase checks of the specification (33 requirements,
    274 conditions, 236 with formal propositions), `cargo test`, `check_read.py`,
    `check_translate.py`, five sections of `check_verify.py` and
    `check_saved_results.py` passed; at `acad4de` the whole of `check_verify.py` and
    `check_counterexample.py` passed on the same machine; on `52874bf` "Product checks"
    and the catalog workflow succeeded on GitHub Actions. Not run at `c1ea670`: Linux,
    macOS, a three-system run on GitHub.
  - *Prototype page.* A new prototype of the screens (`prototype/viewer-e5c1`), to be
    published under a separate path beside the catalog and the earlier prototype, is
    not part of `c1ea670`; it is not the production catalog.
- **Phases E4.5, E5-A and E5-B** (ordered by the owner on 2026-12-15, after the owner
  approved the basic design and the work of E3.5 and E4 — not the validity of what was
  written; implemented by AI; **the validity of what was written is not approved by the
  owner, and whether a review passed is the owner's judgement**). The state described is
  commit `996a993`; the account is docs/completion-plan.md §3.16 to §3.18, the record
  of the independent reviews docs/formal-review.md (R10 to R23; a review is neither a
  mathematical guarantee nor an approval), the items they raised
  and the owner's decisions on them docs/completion-plan.md chapter 6 (E45-1 to E45-13). On
  2026-12-17 the owner approved the basic design and the work of these phases — not the
  validity of what was written, nor the unresolved review findings — and ordered phase
  E5-C1 (readings of formal propositions in words as a product function, and a new
  prototype of the screens); that work has begun and nothing of it is approved. The
  bullets below describe the state before that decision.
  - *E4.5.* Local-path packages are copied and compiled again in every run, sources
    and compiled artifacts are read together under the lock, `translate` builds like
    `verify` ([Verifying](#verifying-a-final-table)). The analyzer module is compiled
    when the executable is built (above). A confirmed counterexample of a failing run
    can state its cause (node, part of the query, row, kind of error, function call),
    which is then part of what the kernel confirms; a complete input database of the
    formal model is proved to exist for a confirmed candidate; data with NULL in a kept
    column declared REQUIRED is not confirmed; INT64 values are written as decimal
    strings with their types. Reports show common and individual assumptions apart.
    Four output formats are now `/2` (`flowtract-verify-output`,
    `flowtract-work-package`, `flowtract-translate-output`, `flowtract-check-output`; since E5-C1 three of them are `/3`, above).
    The semantics of rows a WHERE filter drops is unchanged: no guarantee was found in
    the official documents that would allow narrowing it. Release tooling and the
    workflow `release.yml` exist; nothing is published yet.
  - *E5-A, two feasibility studies, not product functions.* The deterministic reading
    of formal propositions in words (`research/readback`, docs/readback-study.md): a
    reading exists for all 787 propositions of Flowtract's own specification; five
    independent reviews; the findings of the fifth (one major, three minor) are **not
    answered**; nothing claims that a reading preserves the meaning of its proposition.
    The machine judgement of concrete examples (`research/example-judgement`,
    docs/example-judgement-study.md): 203 verdicts in six classes; the state after the
    fixes of its review was not re-reviewed.
  - *E5-B.* An information design (docs/viewer-e5-design.md) and an operable prototype
    (`prototype/viewer-e5`), published under the separate path
    <https://januaraid.github.io/flowtract/prototype-e5/>. It is a prototype, **not the
    production catalog and not an output of `flowtract docs`**; its last three passes
    of work were not independently reviewed, and the owner's review of the screens is
    pending.
  - *Run where (finite runs, not proofs).* One Windows x86_64 machine, at `dff530f`
    (the code of `996a993`): `lake build` (374 jobs), `verify.sh commit`, `cargo test`
    (20 tests), `check_read.py` (695 checks, 70 listed cases), `check_translate.py`
    (282 checks, 105 listed cases, 147 runs), `check_verify.py` in two parts (417 and
    284 checks), `check_counterexample.py` (401 checks; 13 runs with a confirmed
    counterexample, 15 candidates not confirmed, 68 runs) and `check_no_compiler.py`
    on `flowtract.exe` and `flowtract-dev` all passed. Not recorded for this
    state: the phase check, `check_translate_corpus.py`, `check_verify_mathlib.py`,
    and any run on Linux or macOS other than one run of the signal cases of
    `check_verify.py` under WSL2 (39 checks). GitHub Actions: On the final code state dff530f one run of "Product checks", started by hand on Windows x86_64, Linux x86_64 and macOS arm64, ended with every job successful (finite runs, not proofs; 48 minutes from start to end): cargo test and check_read.py (695 checks) on the three systems; check_translate.py 282 checks, 105 listed cases, 147 runs on each; check_verify.py in its two parts 417 and 285 checks on Windows, 444 and 285 on Linux, 444 and 284 on macOS (the section `signals` ran on the Linux and the macOS runner, which is not the real Mac); check_counterexample.py 401 checks, 13 runs with a confirmed counterexample, 15 candidates not confirmed, 68 runs on each; check_verify_mathlib.py on Linux x86_64 only, 16 checks, 7 runs; the job `agreement` found the answers of `translate` and the JSON reports of `verify` for `mart.valid_orders` (Dataform, dbt) of the three systems byte-identical. The commits after dff530f change the data of the prototype page, documents and the README text of the release archive, and no three-system run of "Product checks" was made on them; the release workflow built, checked and tried the archives on the three systems on 33c192c.
  The bullets that follow describe the state the owner reviewed before (`a933fc5`).
- **Phases E3.5 and E4** (ordered by the owner on 2026-12-15; implemented by AI;
  **nothing of it is approved by the owner**; two independent AI reviews, R7 and R8,
  found no critical and four major problems, which were answered, one of them by text
  only, and a confirmation review, R9, found no critical and no major problem and three
  minor ones — below; a review is neither a mathematical guarantee nor an approval, and
  none is called passed).
  - *Normal execution.* An established verification now also requires the proof of a
    proposition Flowtract generates itself and no author can leave out: on every input
    that satisfies the declared schemas and all stated assumptions, every run of the
    formal model succeeds. It is reported in its own section. A limit of the model
    makes it stricter than BigQuery probably is: see
    [Verifying](#verifying-a-final-table).
  - *Goal and model.* That a theorem proves the goal of the model of this run is now
    asked of the Lean kernel over a certificate of that model, with theorems of the
    specification behind it; a small part stays trusted program code. The trust
    boundary reported in phase E3 is narrowed, not closed by a theorem alone.
  - *Counterexamples (E4).* A counterexample candidate written in Lean by an external
    AI or a person is checked by the Lean kernel against the model of this run; only a
    confirmed one is reported as a counterexample (exit code 1). It is a
    counterexample in the formal model, not a reproduction on BigQuery, and Flowtract
    searches for none. `scripts/check_counterexample.py` runs the scenes: the filter
    removed (an order with amount 0 and a cancelled order reach the output), a valid
    order missing, a run-time error at the bounds of INT64, candidates that do not
    satisfy the declared premises (refused), a counterexample for the SQL before a
    change (not accepted after it).
  - *Build area and Lean packages.* The verification commands build into
    `<project>/.flowtract` and leave the user's build output alone; external Lean
    packages, Mathlib included, can be used (example: `testdata/shop/mathlib-example`,
    checked by `scripts/check_verify_mathlib.py`).
  - *Generated files* are replaced only while unchanged (a content hash in the first
    line).
  - *Pipe syntax.* `FROM t |> WHERE c |> SELECT cols` and `FROM t |> SELECT cols` are
    translated into the same model as the standard notation; every other pipe shape is
    refused (see [Translating](#translating-compiled-sql-into-the-formal-model)).
- **What was run where** (finite runs; an operating system is not called confirmed
  when it was not). The state described in this file (commit `a933fc5`; the pushed
  head is `de7ecbd`, and after `a933fc5` only texts, the time limit of the job of
  `product.yml` and state texts in `formal/` and `crates/` were changed). **One Windows x86_64 development machine**: `check_read.py`
  695 checks over 70 listed cases; `check_translate.py` 280 checks, 105 listed cases,
  147 runs; `check_verify.py` 546 checks, 16 cases that must not be established, 191
  runs; `check_counterexample.py` 256 checks, 11 confirmed counterexamples, 8 refused
  candidates, 51 runs; `check_verify_mathlib.py` 16 checks, 7 runs; the commit and
  phase checks of the specification (independent kernel replays included); the catalog
  generated, checked and looked at in a browser. **Linux x86_64**: under WSL2 on the
  development machine, the builds, `cargo test`, `check_read.py` (695),
  `check_translate.py` (280), `check_verify.py` (546), `check_counterexample.py` (256)
  and the commit check ended with 0; not run there: the phase check, the corpus check,
  the Mathlib check, the catalog. One case — a proof file that replaces compiled files
  after a delay — ends with 5 there where 3 or 1 is the end on the other systems
  (never 0), as on a GitHub runner in phase E3: the verifier is ended by signal 11,
  which the implementer reads as the verifier reading a compiled module that was
  overwritten in place while it was mapped (an interpretation, not proved). A run under
  WSL2 does not replace the check on GitHub.
  **macOS arm64**: on one Apple Silicon Mac the same checks ended with 0
  (`check_verify.py` 545 checks — one check depends on the system) and so did
  `check_verify_mathlib.py` (16 checks); not run there: the phase check, the corpus
  check, the catalog.
  **GitHub Actions**: on the pushed head `de7ecbd` one run of "Product checks",
  started by hand on Windows x86_64, Linux x86_64 and macOS arm64, succeeded in every
  job (the whole job took about 98, 117 and 131 minutes): `cargo test` (16 tests),
  `check_read.py`, `check_translate.py` (280 checks), `check_verify.py` (546 checks on
  Windows and Linux, 545 on macOS) and `check_counterexample.py` (256 checks) passed on
  the three systems, `check_verify_mathlib.py` (16 checks) on Linux x86_64, the only
  system on which the workflow runs it, and the job that compares the systems found the
  answers of `translate` and the JSON reports of `verify` for `mart.valid_orders`
  (Dataform, dbt) byte-identical. The proof file that replaces compiled files after a
  delay ended with 5 on the Linux runner too (never 0). On the same commit the workflow
  "Analyzer module" succeeded with the self-test on the three systems, and the catalog
  workflow succeeded and delivered the published catalog. Not part of these workflows
  and so not run on GitHub: the phase check, the corpus check, the Mathlib example on
  Windows and macOS.
  The runs of phase E3 on four systems, macOS x86_64 included, are in
  docs/completion-plan.md §3.9.

Not implemented:

- Of the work interface for external AI (E6): `instruct --task formalize` and `amend` for a
  pipeline (with `--compiled`: exit code 4; `read` and `translate` give the facts of the
  present SQL), `instruct --task repair --artifact proof` (4), and `--requirements` in
  `check`, `instruct` and `verify` (4). `flowtract describe` lists the forms that are built.
  A search for counterexamples (not planned: candidates are written outside Flowtract).
- Verification, and translation, of incremental tables and of SQL outside the small
  fragment.
- Product output of the expected schema of existing tables and of the outside premises
  of a verification: `translate` and the report of `verify` list the declared schemas of
  the external input tables to confirm; for the expected schema of an existing table
  only definitions in the formal specification exist.
- BigQuery user-defined functions: a call of a function outside the registry is
  unsupported; nothing else is implemented.
- Distribution for Windows, macOS and Linux (a product requirement, REQ-48): the owner
  decided the form on 2026-12-15 (development builds on GitHub Releases; package
  managers later); the first development build, the pre-release `v0.1.0-dev.1`, was
  published on 2026-12-16 and turned back into a draft, with `v0.1.0-dev.2`, on
  2026-12-17 (missing third-party notices), and the archives are not code-signed
  ([Installation and a first run](#installation-and-a-first-run)); no operating system
  is claimed as confirmed. The officially supported systems are, by the owner's decision of
  2026-12-15, Windows x86_64, Linux x86_64 and macOS arm64. macOS x86_64 (Intel Mac) is
  no longer officially supported and has left the checks of CI: nothing forbids
  running there, and nothing specific to it is supported or guaranteed. What ran on
  which system at the present state is listed above ("What was run where"). Earlier
  states: the catalog commands ran on Windows (development) and on Linux (CI), and on
  macOS arm64 only in the first-installation trial of the E3 state; `read`,
  `translate`, `verify`, `check` and `instruct` of the E3 state ran on GitHub runners
  for Linux x86_64, Windows x86_64, macOS arm64 and macOS x86_64 (runs on `f6b97dd`
  and `1a3a692`), where the answers of `translate` and the reports of `verify` for
  `mart.valid_orders` were byte-identical on the four systems; the analyzer module ran
  by its self-test on the same four systems then and on the three supported ones in
  the run on `e822479`. The account per system is in docs/completion-plan.md §3.9
  (「E3 の状態を GitHub のランナーで動かした結果」). That one module is used everywhere
  is not taken as proof that every system gives the same result.
- Coverage of GoogleSQL beyond the small formalized fragment. The owner's plan
  (2026-12-15) has a phase of its own for it, E6.5, before the trial introduction in a
  real working environment (E7): its first step is a feasibility study of supporting
  GoogleSQL in full, after which the owner decides between full support and support in
  stages. That study has not been started. Materialized views stay for later.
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
confirmation review reproduced none of this from a proof file alone and showed the
stated residue with a program that was already running before the run. On 2026-12-15,
after reading the completion report of E3, the owner approved the basic design and the
direction of the implementation of E3 (stating again that this is not a confirmation
by a person of the individual propositions, of the fidelity of the formalization or of
the implementation), ordered E3.5 and E4, and decided: that the correspondence of
proof goal and implementation is to be guaranteed formally; that an established
verification includes the absence of run-time errors of the formal semantics; that
Flowtract presupposes a normal development environment — it must not accept an old
proof, a proof for another implementation, specification or goal, a stale cache or a
mix-up of its own processing, while deliberate tampering by another process (also one
that was already running), a compromised environment, altered tools or packages and
malicious code of the project are trust boundaries —; that external Lean packages,
Mathlib included, are usable and the user's build directory is no longer removed; the
three officially supported systems; and the phases after E4 (E5 results in the viewer,
E6 interface for external AI, E6.5 widening of GoogleSQL, E7 trial in a real working
environment). The work on E3.5 and E4 was reviewed by two AI reviewers independent of
the implementer. R7 (certificate, normal execution, counterexamples): no critical
finding, one major, three minor. The major one is not closed and is an item for the
owner: the formal semantics permits a failure of the select list on a row the WHERE
filter drops, so a WHERE guard does not discharge normal execution, and a failing run
can be confirmed as a counterexample although the evaluator computes a success; it
was answered by texts and notes in the report, the semantics is unchanged. R8 (build
area): no critical finding, three major, six minor. One major finding was a wrong exit
code 0, reproduced by the reviewer with a requirement that reads a file while it is
compiled: the first version of the build area used an earlier build again when `lake`
called it up to date. The answer dropped the reuse altogether (every run compiles the
project again); the other two concerned the same mechanism and compilers left running
on Linux and macOS. R9 (confirmation of the answers to R7 and R8, on commit
`3bcf63c`): no critical and no major finding, three minor, four notes; in about 150
product runs on one Windows machine the reviewer obtained no wrong exit code 0 for the
project's own modules, no stale proof accepted and no wrongly confirmed counterexample.
What it left for the owner: a module of a *required package* that reads a file while
it is compiled is still judged by its stale compilation (exit code 0 reproduced; a
stated limit); a requirement source saved after the proofs began to compile is not
noticed in that run, which ends for the content it compiled and identifies it; one
check case ended once with another cause word than listed (never 0), which nobody
could reproduce or explain. The small findings were answered in `a933fc5`; that
commit was not reviewed again by an independent reviewer.
The record is `docs/formal-review.md`. Whether a review is passed is
the owner's judgement, and no review is called passed. Other items the implementer
reports to the owner from E3.5 and E4, none of them decided: normal execution is
stated under the union of all stated assumptions of a requirement system; the build
area uses no cache for the project's own modules although the owner allowed one where
identity is guaranteed; a project needs a `lake-manifest.json` and a `lakefile.toml`;
the default memory limit against proofs that import all of Mathlib; the distribution
of the analyzer bundle and of the executables. Of the 254
conditions of the 32 requirements, 221 have formal propositions attached and 33 have none (not yet
formalized, left to the inspection of the product, or left to human judgement). These
are counts, not a rating: Flowtract does not judge how complete a requirement is, and
whether an attached proposition faithfully states its condition is for review by people
and AI. When each remaining condition is formalized or inspected, and the development
plan of the verification engine, are in `docs/completion-plan.md`.
Of that plan these phases have been worked on: prerequisites in
the formal specification (E0; its basic policy and work were approved by the owner on
2026-12-13, which is not an approval of the semantic validity of every proposition),
reading the compiled artifacts of Dataform and dbt (E1; its content is not approved by
the owner), SQL analysis with conversion into the formal model (E2; implemented for
a small fragment; basic policy and work approved on 2026-12-14, the validity of what
was written not), and the generation of proof goals with proof checking (E3; ordered
by the owner on 2026-12-14; its basic design and the direction of its implementation
were approved on 2026-12-15, which is not a confirmation by a person of the validity
of the individual formal propositions, of the fidelity of the formalization or of the
correctness of the implementation). The implementer's work on phase E3.5 and on E4
(checking of counterexamples) is described in this file as it stands; nothing of it is
approved, whether it is complete is the owner's judgement, and no effort or reduction
of effort was measured. The implementer's work on E4.5, E5-A and E5-B (state
`996a993`) is described under [Current status](#current-status); nothing of it is
approved as to its validity, and the work stopped there for the owner's review of the prototype
screens. Phase E5-C1 followed (owner decision 2026-12-17); on 2026-12-18 the owner
approved its basic design and work, not the validity of what was written, and ordered
E5-C2; on 2026-12-19 the owner decided on the open items of E5-C2 and ordered E5-C3,
whose work is finished and waits for review (nothing of either is approved as to its
validity); E6 and the
later phases have not been started.

### Commands in the command-line contract

| Command | What it is for | State |
|---|---|---|
| `describe` | Describes the command line itself (operations, options, exit codes, default limits, the forms this build implements) and the work of an external AI (tasks, steps, what Flowtract does not judge). Reads nothing. | implemented |
| `instruct` | Gives an external AI the work package of a task (formalize, amend, prove, repair). | implemented: `prove` (the generated goals module, the work package, instructions, with the goal of normal execution and the form of a counterexample); `formalize` and `amend` of a requirement system without a pipeline; `repair --artifact requirement`. With a pipeline `formalize` and `amend` end with 4, and so does `repair --artifact proof` |
| `init` | Writes a new Lean project for a requirement system (`flowtract.toml`, `lakefile.toml` requiring the Lean package of the release, `lean-toolchain`, empty modules). Overwrites nothing; connects to nothing. | implemented |
| `upgrade` | Reports what to change in an existing Lean project for the release in use, and the changes of how specifications are written since; with `--apply yes` changes the requirement of the Lean package and `lean-toolchain`, nothing else. Connects to nothing. | implemented |
| `check` | Checks a requirement draft or proof evidence without deciding a verification. | implemented (`--artifact requirement`, `--artifact proof`); exit code 0 means no problem was found, never a verification; a confirmed counterexample is listed apart from defects of the evidence |
| `verify` | Requirement verification of one final table. | implemented for the closures and the SQL fragment `translate` supports; proofs and counterexample candidates are checked by the Lean kernel; the present state was run on one Windows machine only (see [Current status](#current-status)) |
| `read` | Reads the compiled artifacts of Dataform or dbt and reports what was read. Analyses no SQL and verifies nothing. | implemented (no memory limit on macOS) |
| `translate` | Converts the compiled SQL of one target and of its dependency closure into the formal model, using the schemas declared in the Lean project. Generates no proof goal and verifies nothing. | implemented for closures of tables and logical views (views restricted, see below) and a small fragment of GoogleSQL (no memory limit on macOS) |
| `docs` | Catalog data of one project. Starts the model generator, which loads the project's compiled Lean modules (see [Trust boundary](#trust-boundary-of-running-flowtract)). | implemented without `--results`, `--project`, `--framework` (no memory limit on macOS) |
| `docs-site` | Assembles catalog data into one self-contained page. Runs no Lean code. | implemented |

Exit codes of the contract:

| Code | Meaning |
|---|---|
| 0 | Formal verification established: at least one proposition, every proposition properly proved, **and the proposition of normal execution that Flowtract generates itself proved too** (under the stated assumptions every run of the formal model succeeds; an author cannot leave it out), input and evidence consistent. Unformalized conditions or assumptions left to confirm outside do not deny it. |
| 1 | An unproved proposition or a confirmed counterexample exists, on usable input inside the supported range and with consistent evidence; this includes the case that every business proposition is proved and normal execution is not (reason code `normalExecutionNotProved`). A counterexample candidate that was not confirmed is never a counterexample: its proposition stays not proved. A specification with no proposition at all and no evidence also ends here: it is never 0. Stated assumptions shown to be contradictory end here too, with two exceptions that are 5: a confirmed counterexample together with a proof of the same proposition that passed the proof check and the audit using only stated assumptions; and a valid satisfiability witness of a set of assumptions together with a valid proof of contradiction of that set or of a subset of it, each attached to such a checked proof, anywhere in the evidence. Otherwise it is 1: in particular, evidence that depends on an assumption the specification does not state is not counted and never blocks or spoils a correct proof, so a contradiction attached to a proof that uses an unstated assumption ends here even when a valid witness exists, and next to a confirmed counterexample the proposition is refuted (1). A contradiction of a set next to a witness of a strict subset of it is no anomaly and ends here as well. Evidence in which its author reports a tool failure, a timeout or an unsupported construct of their own search leaves the proposition not proved. |
| 2 | Wrong use of the command line. Nothing was run. |
| 3 | Input invalid or unusable: artifacts missing, unreadable or inconsistent; evidence made for another specification or tool version; evidence that corresponds to no proposition of the specification (this includes a specification with no proposition that comes with evidence); an inconsistent or incomplete declaration of an incremental node; a statement that does not fit the target; a stated assumption that declares a table which is not a legitimate input of the verification target (a source read in its dependency closure, or the previous state of an incremental node of the closure); for the verification commands also a Lean project that does not build, has no `lake-manifest.json` or whose `.flowtract` is not its own, a compiled specification that changed during the run, and a requirement system that uses the identifier reserved for normal execution. |
| 4 | An unsupported feature is involved (execution environment, dependency closure, node kind, function, update method of an incremental node, a declared feature without a formal meaning, an implementation identity whose semantics digest is not that of the running tool; a Lean project configured with `lakefile.lean`). A proof and a counterexample given under unsupported settings stay here. |
| 5 | Processing error of Flowtract itself, interruption, a resource limit exceeded, or conflicting evidence: a proof that passed the proof check and the audit using only stated assumptions, and a confirmed counterexample, for the same model, proposition and assumptions. Whether a witness for the satisfiability of the assumptions exists does not change this. The same holds when a satisfiability witness of an assumption set and a proof of contradiction of that set or of a subset of it are both judged valid among the evidence of the request: with evidence of the same proposition or of different propositions, about the stated set or about the set a proof used; a subset means that every assumption identity of the contradicted set is in the witnessed set, whatever the order and repetition. Only witnesses and contradiction proofs attached to a proof that passed the checks for the goal generated in this run (the same implementation, semantics digest and statement) and uses only stated assumptions are counted, so only assumption sets within the stated assumptions take part; what is attached to a proof that uses an assumption the specification does not state is not counted and stays in the diagnostics. A run that ends with 5 is a technical failure as a whole: no row of its report, "proved" included, is a result to rely on. Neither is preferred; the propositions, the assumption set and the conflicting evidence are given as diagnostics. A required toolchain that is not installed is a problem of the execution environment and also ends here, and so does a run in which the Lean kernel did not confirm the certificate of the model or of what was read of the requirement system and the evidence. |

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
`flowtract import-bq-schema <Constant>` (a deterministic conversion that
connects to nothing; you or your AI run `bq`). With dbt the three compile results are
given as for `read`. `--format` is `json` (default; format name
`flowtract-translate-output/2`) or `lean` (the model as the source of a Lean module);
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
applied to its expanded form. For the same reason two shapes of GoogleSQL **pipe
syntax** are inside the fragment without any rule of their own: for
`FROM t |> WHERE c |> SELECT cols` and `FROM t |> SELECT cols` the analyzer's answer
was byte-identical to that of the standard notation, so the model is the same and the
proofs of the fixture verify unchanged. Every other pipe shape tried (two `WHERE`,
`SELECT` before `WHERE`, `EXTEND`, `AGGREGATE`, `LIMIT`, …) is refused with 4: of 59
pipe forms tried, 13 were delivered and 46 refused. Widening this belongs to phase
E6.5. Not checked: the behaviour of pipe syntax on real BigQuery, the dbt path, views.

Exit codes of `translate`: 0 the conversion was delivered (never a verification
result); 2 wrong use; 3 unusable input (whatever `read` refuses as such; an input table
without a declared schema; a table the SQL mentions that is not a declared dependency,
or a declared dependency the SQL does not read; a table name in another letter case; an
output directory that is the project directory or lies inside something the run reads;
a memory limit below the 1,024 MB the analyzer needs); 4 outside the supported range (whatever `read`
refuses as such; an incremental table in the closure; a statement, type or function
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

The practical guide (in Japanese only) is `docs/verify-guide.md`. Everything in this
section is the implementer's work of the phases E3, E3.5, E4 and E4.5. The owner approved
the basic design and direction of E3, the keys of the `[verify]` table and the basic
design and the work of E3.5 and E4 on 2026-12-15 and decided what E4.5 was to deliver
(among it: the project and local-path packages are rebuilt in every run, packages at a
fixed revision may be used as compiled); the validity of what was written is not
approved, and the formats, causes and exit classes are the implementer's design.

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
[Installation and a first run](#installation-and-a-first-run).)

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
outside. (Since phase E5-C1; the work package and `check` are `/3`. The report of `verify` is `flowtract-verify-output/4` since E5-C3, which dropped a list that was always empty.)

**Saving the result.** With `--save-result <dir>`, `verify` also writes a deterministic
document of the result (`flowtract-saved-result/4`) for review in Git, outside the Lean
project and outside its local-path packages — for example in a directory
`flowtract-results/` beside `flowtract/` (see
[Recommended layout](#recommended-layout-of-a-users-repository)); `flowtract docs
--results <dir>` compares it with the present object. It never changes the verdict or
the exit code and is never a ground for a later `verify` (`docs/verify-guide.md`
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
(it is then reported as needing confirmation outside); Flowtract adds no assumption.
Two limits to know (both follow from decisions of the owner):

- **A `WHERE` guard does not discharge normal execution.** The formal semantics
  assumes no evaluation order and permits a failure of an expression of the select list
  also on a row the filter drops. `SELECT x + 1 FROM t WHERE x < 100` can therefore
  fail in the model on a row with the largest INT64, although the filter drops that
  row. For `+` and `ABS` the ways out today are a stated assumption about the input or
  the `SAFE.` form of the function. A counterexample confirmed for such a case most
  likely does not reproduce on real BigQuery, and the report says so.
- Normal execution is stated under **all** stated assumptions of the system together,
  so a system whose propositions carry assumptions that exclude each other is never
  established.

**Counterexamples.** That a proof cannot be written and that the SQL violates the
requirement are different things. To show the second, an external AI or a person
writes a counterexample candidate in Lean: the data (a constant of type
`Flowtract.Verify.Counterexample`: rows of the declared input tables and one presented
outcome, a result table or a failure) and a theorem that these data refute the goal for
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
supported range (the SQL, an incremental table, a task other than `prove`, a project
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
reads while it is compiled, and an independent review obtained a wrong exit code 0
from the first version, which did reuse builds. The price is that an unchanged project
is not verified faster; for the small fixture a run takes about 10 seconds either way,
and a project with many modules of its own pays their compilation in every run (the
owner allowed a build cache where identity can be guaranteed; none is used for the
project's own modules; the owner then decided, on 2026-12-15, that the project is
rebuilt in every run).

**Packages.** What happens to a package depends on how `lake-manifest.json` names it
(the implementer's design, not approved):

- *A package at a fixed revision of a repository* (Mathlib, for example) is used as
  `lake` resolves it, and its compiled modules are used as found: a stated trust
  boundary. The axioms a proof depends on are still audited through it.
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
program that keeps rewriting files during the verification; in the runs of the
independent reviewers no single save or single switch of a link produced a wrong exit
code 0 (finite runs, not a proof), and the last fixes of this part were not
re-reviewed.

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
Mathlib as a whole (`import Mathlib`) is stopped by the default memory limit of
8,192 MB (5) and needed about `--memory-limit 28000` in one measurement on the
development machine at an earlier state; import the modules you need instead.

What the verification rests on and does not prove (15 statements in every report,
after those of the translation):

- the Lean kernel and toolchain and the loading of compiled modules. **That the goal a
  proof is compared with is the goal of the SQL of this run** rested on the verifier's
  program code in phase E3. Now the verifier writes the model of the run a second time
  as a plain tree of numbers and strings (`Verify.Model.toTree`; equal trees mean
  equal models, `Model.toTree_injective`) and has the kernel check that the model term
  has that tree and that the theorem proves the goal for every model with that tree
  (`certPost_iff` and its siblings say that this is the goal itself); what was read of
  the requirement system and of the evidence is certified in the same way, and a
  certificate the kernel does not confirm ends the run with 5. Still trusted, not
  proved: the few lines of code that write a tree as a term, the compiled code of the
  definitions that compute the tree, the naming of statements, assumptions and theorems
  by constant, and the code that puts the questions to the kernel and records its
  answers. The boundary is narrowed, not closed by a theorem alone (an item for the
  owner). The theorems of the specification say what exit code 0 means *if* the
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
  of the formal package are compared with the tool's, by size and a 64-bit hash;)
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
  what the kernel confirmed;
- everything `translate` rests on (the analyzer, the formal semantics, the framework's
  standard statements; see above).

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

## Building and generating the catalog

Requirements: those of [Installation and a first run](#installation-and-a-first-run)
(elan, Rust, Python 3.10 or later, the analyzer bundle for steps 7 to 10). Linux,
macOS, or Windows with Git Bash. Where a command says `python`, use the name your
system gives to Python 3 (`python3` on macOS and most Linux systems).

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

# 8. check verify, check and instruct on the fictional projects
#    (the commands build copies of the fixture projects, and the fixture projects
#    themselves, into their build areas `.flowtract`; the build directories `.lake/build`
#    of the fixture are left as they are, so the order of steps 7 to 10 does not matter;
#    about 25 minutes on the development machine; a check of what no proof covers)
python scripts/check_verify.py target/release/flowtract-dev \
  formal/.lake/build/bin/flowtract-verify formal/.lake/build/bin/flowtract-model \
  <analyzer bundle dir> testdata/shop

# 9. check the checking of counterexamples on the fictional projects (same arguments)
python scripts/check_counterexample.py target/release/flowtract-dev \
  formal/.lake/build/bin/flowtract-verify formal/.lake/build/bin/flowtract-model \
  <analyzer bundle dir> testdata/shop

# 10. optional: check verify on the example project that uses Mathlib
#     (Mathlib has to be fetched first, several GB, from the network; Flowtract fetches nothing)
(cd testdata/shop/mathlib-example/flowtract && lake exe cache get)
python scripts/check_verify_mathlib.py target/release/flowtract-dev \
  formal/.lake/build/bin/flowtract-verify formal/.lake/build/bin/flowtract-model \
  <analyzer bundle dir> testdata/shop
```

The analyzer bundle (the WebAssembly module `flowtract_analyzer.wasm` and its descriptor
set `flowtract_analyzer.desc`) is not committed. It is built from the recipe in
`analyzer/` (`analyzer/README.md`): the official GoogleSQL source at a pinned tag,
compiled with Emscripten, on Linux x86_64 only, taking tens of minutes; the workflow
"Analyzer module" (`.github/workflows/analyzer.yml`) restores it from a cache or builds
it on a GitHub runner and keeps it as the workflow artifact `analyzer-module`, which
only a logged-in GitHub user can download. `analyzer/bundle.sha256` states the SHA-256
the two files must have, and `flowtract translate` refuses any other module (exit code
5). This is a matter of building Flowtract from source: a user of a distributed
Flowtract builds nothing: a release archive carries the machine code of the module
inside its `flowtract` (see
[Installation and a first run](#installation-and-a-first-run)).

The workflows of this repository are checks of the repository, not product functions;
none connects to BigQuery or publishes a binary. "Analyzer module" (`analyzer.yml`,
with the called `analyzer-module.yml`) provides the module, compares its hash with the
committed one and runs its self-test on Linux x86_64, Windows x86_64 and macOS arm64;
it starts by hand and on a change under `analyzer/`. "Product checks" (`product.yml`)
builds the command line with the module and runs `check_read.py`,
`check_translate.py`, `check_verify.py` and `check_counterexample.py`: on a push that
changes one of their inputs on Linux x86_64 only, and by hand on the three supported
systems, where the answers of the systems are compared byte by byte and, on Linux
x86_64, `check_verify_mathlib.py` runs as well. `catalog.yml` builds and checks the
catalog page. **A push that changes only documents starts none of the three** (the lists of cases under
`testdata/shop/artifacts/`, which the check scripts read as expectations, count as
inputs). Before
this split a push started runs of two to three hours on four systems; on commit
`e822479` "Analyzer module" took about 10 minutes, the catalog about 4 and "Product
checks" on Linux x86_64 about 53 (one run each). On commit `de7ecbd` the run of
"Product checks" started by hand on the three systems took about 98 minutes for the
whole job on Windows x86_64, about 117 on Linux x86_64 and about 131 on macOS arm64,
"Analyzer module" about 7 minutes and the catalog about 6 (one run each).

Open `out/page/flowtract-catalog.html` in a browser. To compare with an earlier
revision, check that revision out into another directory, build its `formal/` the same
way, and add `--baseline <that directory>/formal --baseline-revision <its commit>` in
step 3.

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
`flowtract-model` beside the executable and an installed Lean toolchain, and
`flowtract-dev verify --verifier <flowtract-verify> --generator
<flowtract-model> [--analyzer-bundle <dir>] ...` names them. `docs` and `translate` start the generator on
the project's compiled Lean modules without a sandbox (see
[Trust boundary](#trust-boundary-of-running-flowtract)).

Checks used during development are described in `CLAUDE.md` (section Verification):
`bash formal/scripts/verify.sh commit` and `bash formal/scripts/verify.sh phase`.

### Reading the catalog online

A workflow (`.github/workflows/catalog.yml`) builds the catalog on a push to `main`
that changes something the catalog is made from, checks it and hands it to GitHub
Pages. The latest catalog is at
<https://januaraid.github.io/flowtract/>; a link to a requirement (the part of the
address after `#`) opens that requirement. The catalog shows a specification under
development: being published means neither that a requirement is approved nor that the
product is correct.

The same workflow also builds review copies of the fictional shop fixture with saved
verification results (`scripts/review_projects.py`, `testdata/shop/review/`; fictional
data, saved by the real `flowtract verify --save-result`) into the published page, and
a separate page of artificial display data, `/display-samples/`, for the displays that
the product path cannot produce (a technical failure, conflicting evidence); that page
says on its first screen and in every project that its data are artificial. The screen
prototypes of E5-B and E5-C1 stay under `/prototype-e5/` and `/prototype-e5c1/` for
comparison.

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
    lake-manifest.json
    lean-toolchain
    .flowtract/        (Flowtract's build area; generated, ignored by Git)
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

## Layout of this repository

| Path | Content |
|---|---|
| `formal/Flowtract` | The formal specification (Lean). The single source of truth. |
| `formal/Generator` | Builds the catalog's display model by running the specification's own definitions. |
| `formal/Reader` | The artifact reader `flowtract-read`: runs the reading rules of the specification on the document the command line hands over. |
| `formal/Translator` | The translator `flowtract-translate`: runs the judgement of `translate` (`Flowtract.Translate.step`) on the document the command line hands over; also the importer of table metadata into a Lean schema declaration. |
| `formal/Verifier` | The verifier `flowtract-verify`: runs the judgement of `verify`, `check` and `instruct` of the specification, loads the compiled modules of the user's Lean project, asks the Lean kernel about every theorem and every counterexample candidate, over a certificate of the model, computes the semantics digest, and writes the work package. Program code, not part of the proved specification. |
| `analyzer/` | Build recipe of the GoogleSQL analyzer module: Flowtract's own WebAssembly build of the official GoogleSQL source, with pins, patches, embedded time zone data, self-test and expected hashes. The binaries are not committed. |
| `crates/` | Rust: command line, I/O, catalog data, page assembly, viewer assets; `crates/flowtract-analyzer` runs the analyzer module in an embedded WebAssembly runtime. |
| `research/` | Investigations and their evidence (statements sent to BigQuery, GoogleSQL analyzers, comparison with BigQuery). Not product code. |
| `samples/sales` | A fictional sample project for the viewer. No real data. |
| `testdata/shop` | Fictional Dataform and dbt projects for the verification engine, with the artifacts the official command lines wrote, a list of altered artifacts, and in each project a Lean project with the requirement system, the generated goals and the proofs of `mart.valid_orders` and small test systems for the checks (one with a committed counterexample); `mathlib-example` is a Lean project that uses Mathlib. No real data. |
| `scripts/check_catalog.py` | Checks a generated page against its data. |
| `scripts/check_read.py` | Checks `flowtract read` on `testdata/shop` (what no proof covers). |
| `scripts/check_translate.py` | Checks `flowtract translate` on `testdata/shop` (what no proof covers). |
| `scripts/check_verify.py` | Checks `flowtract verify`, `check` and `instruct` on `testdata/shop`, with the cases that must not be established (what no proof covers). |
| `scripts/check_counterexample.py` | Checks the checking of counterexamples by `flowtract verify` on `testdata/shop`: confirmed counterexamples and candidates that must not be confirmed (what no proof covers). |
| `scripts/check_verify_mathlib.py` | Checks `flowtract verify` on the example project that uses Mathlib (`testdata/shop/mathlib-example`); needs Mathlib fetched beforehand. |
| `docs/verify-guide.md`, `docs/translate-guide.md` | User guides of the verification commands and of `translate` (Japanese). |
| `docs/` | Requirements (`requirements.md`), the current plan (`completion-plan.md`), design notes, how the present product does it (`implementation-notes.md`, English), the feedback guide (`feedback-guide.md`) and approval records, mostly in Japanese. Earlier records are in the Git history. |
| `.github/ISSUE_TEMPLATE/` | Issue templates: bug report, feature request, usability feedback. |
| `.github/workflows/catalog.yml` | Builds, checks and delivers the catalog page; also builds the artifact reader and runs `scripts/check_read.py`. |
| `.github/workflows/analyzer.yml` | Provides the analyzer module (restored from the cache, or built from its pins when an input of the build changed), compares its hash with the committed one, and runs its self-test on Linux x86_64, Windows x86_64 and macOS arm64. Runs by hand and on a change under `analyzer/` other than documents. Publishes nothing. |
| `.github/workflows/analyzer-module.yml` | The part both workflows call: restores or builds the analyzer module and states the SHA-256 of what it provides. |
| `.github/workflows/product.yml` | Builds the command line with the analyzer module, accepted only with the committed hash, and runs the check scripts of `read`, `translate`, `verify` and of the checking of counterexamples: on a push that changes one of their inputs on Linux x86_64, and by hand on Linux x86_64, Windows x86_64 and macOS arm64, where the answers of the systems are compared byte by byte. Publishes nothing. |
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
fragment of SQL, its present state was run on one development machine only,
and the effort reduction is a hypothesis that has not been measured (see
[Current status](#current-status)). The software is provided as is, without warranties,
as the license states.

Third-party software. A `flowtract` executable built with the analyzer bundle contains
the analyzer module — a compilation of the GoogleSQL source of Google (Apache License
2.0) together with the libraries that source depends on (Abseil, Protocol Buffers, ICU,
RE2 and others) and the IANA time zone database — and the WebAssembly runtime Wasmtime
with its dependencies. The lists are `analyzer/THIRD-PARTY-NOTICES.md` (with the licence
texts in `analyzer/LICENSES/`) and `crates/flowtract-analyzer/THIRD-PARTY.md` (generated
from the Rust dependency graph); two of the patches applied to the GoogleSQL build are
copied from redivis/googlesql-wasm (MIT). The Lean programs of a release use the shared
libraries of the installed Lean toolchain; the archive contains neither them nor GMP. A release archive carries `THIRD-PARTY-NOTICES.md`
(`distribution/THIRD-PARTY-NOTICES.md`), which says which executable contains what and
lists what is not settled, and the licence texts in `licenses/`.
The module is Flowtract's own build: Google neither provides it nor guarantees its
behaviour.
