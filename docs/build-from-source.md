# Building Flowtract from source

Needed only to work on Flowtract itself, or on a system without a release archive. To use Flowtract,
install a release: [README](../README.md). The rules of development are in [CLAUDE.md](../CLAUDE.md).

## Building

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
section, normal execution reported as proved. The run builds the Lean project of the fixture into a directory `.flowtract`
inside that project, which is ignored by Git; the fixture projects need no `lake build`
of their own for `verify` or for `translate`, which both build a copy of the sources
there. What exit code 0 means, and what it does not, is under
[Verifying a final table](reference.md#verifying-a-final-table).

## Building and generating the catalog

Requirements: those of [Building](#building)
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

#    and the diagnosis, compared with `translate` for every table of both projects
python scripts/check_assess.py target/release/flowtract-dev \
  formal/.lake/build/bin/flowtract-translate formal/.lake/build/bin/flowtract-model \
  testdata/shop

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
inside its `flowtract` (see the
[README](../README.md)).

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
inputs). 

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
[Trust boundary](reference.md#trust-boundary-of-running-flowtract)).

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
| `viewer/` | Build recipe of the program of the catalog page (WebAssembly, from `formal/Flowtract/Viewer`), its pins and the notices of what is linked. |
| `research/` | Investigations and their evidence (statements sent to BigQuery, GoogleSQL analyzers, comparison with BigQuery). Not product code. |
| `samples/sales` | A fictional sample project for the viewer. No real data. |
| `testdata/shop` | Fictional Dataform and dbt projects for the verification engine, with the artifacts the official command lines wrote, a list of altered artifacts, and in each project a Lean project with the requirement system, the generated goals and the proofs of `mart.valid_orders` and small test systems for the checks (one with a committed counterexample); `mathlib-example` is a Lean project that uses Mathlib. No real data. |
| `scripts/check_catalog.py` | Checks a generated page against its data. |
| `scripts/check_read.py` | Checks `flowtract read` on `testdata/shop` (what no proof covers). |
| `scripts/check_assess.py` | Checks `flowtract assess` on `testdata/shop` (what no proof covers). |
| `scripts/check_translate.py` | Checks `flowtract translate` on `testdata/shop` (what no proof covers). |
| `scripts/check_verify.py` | Checks `flowtract verify`, `check` and `instruct` on `testdata/shop`, with the cases that must not be established (what no proof covers). |
| `scripts/check_counterexample.py` | Checks the checking of counterexamples by `flowtract verify` on `testdata/shop`: confirmed counterexamples and candidates that must not be confirmed (what no proof covers). |
| `scripts/check_verify_mathlib.py` | Checks `flowtract verify` on the example project that uses Mathlib (`testdata/shop/mathlib-example`); needs Mathlib fetched beforehand. |
| `docs/verify-guide.md`, `docs/translate-guide.md`, `docs/assess-guide.md` | User guides of the verification commands, of `translate` and of `assess` (Japanese). |
| `docs/` | Requirements (`requirements.md`), the current plan (`completion-plan.md`), design notes, how the present product does it (`implementation-notes.md`, English), the feedback guide (`feedback-guide.md`) and approval records, mostly in Japanese. Earlier records are in the Git history. |
| `.github/ISSUE_TEMPLATE/` | Issue templates: bug report, feature request, usability feedback. |
| `.github/workflows/catalog.yml` | Builds, checks and delivers the catalog page; also builds the artifact reader and runs `scripts/check_read.py`. |
| `.github/workflows/analyzer.yml` | Provides the analyzer module (restored from the cache, or built from its pins when an input of the build changed), compares its hash with the committed one, and runs its self-test on Linux x86_64, Windows x86_64 and macOS arm64. Runs by hand and on a change under `analyzer/` other than documents. Publishes nothing. |
| `.github/workflows/analyzer-module.yml` | The part both workflows call: restores or builds the analyzer module and states the SHA-256 of what it provides. |
| `.github/workflows/product.yml` | Builds the command line with the analyzer module, accepted only with the committed hash, and runs the check scripts of `read`, `translate`, `verify` and of the checking of counterexamples: on a push that changes one of their inputs on Linux x86_64, and by hand on Linux x86_64, Windows x86_64 and macOS arm64, where the answers of the systems are compared byte by byte. Publishes nothing. |
| `skills/flowtract` | The Agent Skill of the release archives. |
| `CHANGELOG.md` | What changes per build, and the steps of migration. |
| `CLAUDE.md` | Development rules of this repository. |

Most requirement texts and documents are currently written in Japanese; code and
identifiers are in English.

## Third-party software in the executables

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
