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
3. **Proof goals are generated**, not chosen by whoever writes the proof. A proof is
   accepted only if the Lean kernel checks it against the generated goal, it passes an
   axiom audit, and its assumptions are the stated ones and are satisfiable.
4. **Assumptions are checked on data.** A proof is conditional on its assumptions;
   Flowtract generates read-only check queries for them and distinguishes a proof
   result from a data-check result.
5. **Results are bound to exact inputs** (requirement revision, implementation,
   dependencies, tool versions) so that stale or mismatched evidence does not pass.

### Omitting tests because of a proof

A passing test is never counted as a proof. The other direction is the point of the
product: when a property is established by a formal proof *and* the assumptions of that
proof have been confirmed on the data, a test that checks the same property can be
omitted. Flowtract's specification defines when that is justified (same table, a
registered meaning of the test, the release checks passed, failure behaviour covered)
and never allows it merely because a proof exists.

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
- facts only: what is written, what is stated formally, what has been checked. No
  ratings, no approval state, nothing inferred or generated by AI.

The page needs no server and no network access and can be opened as a local file. It
shows which revision it was generated from and which revision it is compared with.

The explanatory texts in the catalog are written by the authors of the specification;
their agreement with the propositions is not checked mechanically.

## Current status

Available now:

- The **formal specification of Flowtract itself** in Lean 4 (`formal/Flowtract`): the
  model of requests, gates, verdicts, evidence binding, delta and equivalence
  verification, test omission, the command-line contract, the catalog, and a first
  fragment of SQL semantics. Every theorem in it is checked by the Lean kernel, with no
  `sorry` and an axiom audit, and replayed with independent kernel checkers.
  These are theorems *about the specification's model*, not about a product
  implementation.
- The **requirement catalog viewer**: `flowtract docs-site` and the development command
  `flowtract-dev catalog`, used on Flowtract's own specification and on a small
  fictional sample (`samples/sales`).

Not implemented:

- The verification engine as a product: reading Dataform/dbt artifacts, translating
  real SQL, generating goals, checking proofs and running data checks. No pipeline can
  be verified today.
- Coverage of GoogleSQL beyond the small formalized fragment.
- The work interface for external AI (`instruct`, `check`, ...): specified, not built.
- `flowtract docs` for arbitrary Lean projects: it refuses to run, because it would
  load untrusted Lean code and the required isolation does not exist yet.

The requirements of Flowtract itself are under semantic review; the texts in the
catalog and the purpose tree are not final.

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
| `docs/` | Requirements, plans, design notes and review records, mostly in Japanese. |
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
