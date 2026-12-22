# Inventory of GoogleSQL for BigQuery against the pinned analyzer and Flowtract

Material of the feasibility study `docs/googlesql-full-support-study.md`. Research data and scripts: no part of the
product, no dependency of `formal/`, not a definition of the supported range, and approved by nobody.

## What is here

| File | Content | Made by |
|---|---|---|
| `data/groups.tsv`, `data/groups.json` | the 110 feature groups with every item of the evaluation, the documented functions, the count of reference sections, the analyzer probes and the frequency in practice | `tools/build_inventory.py` |
| `data/functions.tsv` | every documented function: page, group, known to the pinned analyzer or not, supported by Flowtract or not | same |
| `data/differences.json` | the differences of the three lists: documentation, pinned analyzer, Flowtract | same |
| `data/doc-functions.json` | functions read from `functions-all` and the function pages | `tools/docs_functions.py` |
| `data/doc-syntax.json` | sections of the other reference pages, with the kinds of resolved nodes their examples give | `tools/docs_syntax.py` |
| `data/analyzer-probe.json` | how the analyzer answers to every documented name and every name in its source | `tools/probe_functions.py` |
| `data/probes.json` | 136 small statements of our own, at least one per group where SQL can express it, under three settings; all node kinds and language features of the build | `tools/probes.py` |
| `data/projects.tsv`, `data/closures.tsv` | the 79 projects **by number only** (framework, how selected, licence stated or not, counts), and per project the distinct sets of groups of the readable closures with the number of final tables | `tools/select_*.py`, `clone.py`, `render.py`, `run_render.py`, `static_features.py`, then `number_projects.py` |
| `data/practice.json` | how often each group and function occurs, sizes of closures, kinds of models | `tools/number_projects.py` |
| `data/coverage.json` | every share of the study: per stage and project size, sensitivity, the 120 orders of D3 to D7, the order of the model study, the closures with an aggregate, a window or a subquery in an expression (and arithmetic or a cast), the single missing groups | `tools/coverage.py data data/coverage.json`, from the two tables above and `tools/stages.json` alone |
| `data/branch-trees.txt` | outline of the resolved trees of conditionals with an aggregate, a window function or a subquery in a branch (arguments of aggregate and window calls are not shown) | `tools/branch_trees.py` |
| `data/fixture-shop.json` | the same features for the dbt project of `testdata/shop` | `tools/fixtures.py` |
| `tools/float_kernel.lean` | six small theorems that show that `Float` of Lean 4.36.0 is computed by the kernel | `lean tools/float_kernel.lean` |
| `tools/assertion_dependencies.py`, `tools/make_appendix.py` | final tables of the Dataform projects whose closure depends on an assertion (needs the clones; result below); the appendix of the study | - |
| `bq/QUESTIONS.sql`, `bq/answers.json` | questions for real BigQuery with the answers expected before the run, unchanged after it, and the answers of one run each in one environment on 2026-12-22 (key `NN_k`: question, statement). Observations, no proof. **The expectation of Q8 was wrong**: 15 rows differ, not 0. Read in chapter 9.1 of the study | written by hand; run by another worker |
| `tools/evaluation.txt`, `tools/groups.py`, `tools/stages.json` | written by hand (by the implementing AI): the judgement per group, the mapping rules, the stages | - |

`build_inventory.py` ends with 1 when a documented function, a section of the reference or a group has no place.
A section that only explains is mapped to `-` by a rule and counted (618 of 1,262; headings of level 2 to 4). That a mapping is right is not checked by a tool.

## Sources and versions

- Documentation: `docs.cloud.google.com/bigquery/docs/...`, read on 2026-12-22. `functions-all` states 2026-12-10 as
  its last update. The pages themselves are not stored here. Four guide addresses answered 404 (`logical-views-intro`,
  `collation`, `generated-columns`, `system-variables`); collation and system variables were read in the reference.
- Analyzer: the module pinned by `formal/Flowtract/GoogleSql/Analyzer/Pinned.lean` (official source tag `2026.12.2`,
  commit `2222014a4f44d99f2e2029f7fc315329ba451efd`), run under Node with the settings of the product.
- Python 3.13 with protobuf 7.37.1, beautifulsoup4 4.15.0, sqlglot 30.41.0, PyYAML 6.0.5, jinja2.

## Practice: rule, method, limits

- Selection: GitHub search `topic:dbt topic:bigquery`, and `topic:dataform` together with `dataform bigquery` in name or
  description; no forks; by stars; a project file is present; at least 10 dbt or 5 Dataform model files; the first 40 of
  each. In addition 16 repositories found by code search for incremental models, marked `code-search`. Left out by rule:
  projects that are tests, templates or examples of a tool, projects named after another warehouse, fewer than 5 models.
- **Nothing of a project is executed or compiled.** dbt models are rendered in a sandboxed Jinja with stand-ins for
  `ref`, `source`, `var` and macros; Dataform files are read as text and their JavaScript is not run. Features are found
  by a third-party parser (sqlglot). As a cross-check the rendered texts were given to the table-name extraction of the
  official parser: 6,067 of 6,662 were accepted. The largest causes of the rest: a string used as a date part in one
  project (259), `QUALIFY` without `WHERE` (118; see the study), stand-ins of the rendering, empty texts and scripts.
- Read: 81 projects, 5,640 models (135 not readable), 3,598 final tables (nothing in the project refers to them; not
  ephemeral, not an operation). Two of them have no closure that can be read as a whole. The tables hold the other 79 (46
  dbt, 33 Dataform): 5,578 models, 3,593 final tables, 3,498 of them with a readable closure, the denominator of every
  share. 718 of these are lower bounds: a macro, a package or a materialization in the closure could not be read.
  `practice.json` counts models over all 81 and closures over the 79.
- One project has 1,872 of the 3,498 final tables. `balanced` therefore gives every project the same weight.
- What a static count cannot show: types of columns (a `SELECT *` over a STRING column needs STRING and does not show
  it, so **the type groups are lower bounds**), SQL produced by JavaScript
  or by packages, private projects, whether a proof could be written.

- A share says: of this sample, if every group of the stages were covered completely. It is an optimistic value and neither
  a strict upper bound nor a prediction. Names of functions the scripts did not know are counted as SQL functions (H01).
  `IS_NAN` (3 projects) was still counted in F05 when the closures were made; its functions are now assigned to F04.
- The shares do not subtract SQL that the conservative rule about dropped rows refuses above an aggregate, a window or a subquery.
  WHERE and the use of columns are not recorded, so only co-occurrence is given (`coverage.json`, `practice.json`).
- Assertions as dependencies (Dataform, 33 projects, 134 final tables): 8 final tables of 2 projects have an assertion
  named in the closure; at most 20 of 5 projects when `dependOnDependencyAssertions` is counted too.

No third-party code is stored here, and **no name, address or commit of a project**. The sample can therefore be counted
again from the numbered tables, but not selected again exactly: the search results change with time.

## Attribution

Titles of sections, names and categories of functions in `data/` are taken from the BigQuery documentation of Google
(`docs.cloud.google.com/bigquery/docs`, retrieved 2026-12-22), licensed under
[Creative Commons Attribution 4.0](https://creativecommons.org/licenses/by/4.0/); they were extracted, put into tables and
assigned to groups. No endorsement by Google is implied.

## Reproduce

Set `FLOWTRACT_ANALYZER_BUNDLE` (directory of the module), `FLOWTRACT_PINNED_LEAN` (the file above) and `INV_TMP` (a
directory for temporary files). Each script states its arguments in its first lines. `number_projects.py` needs the outputs with names, which stay outside the repository. `build_inventory.py data` rebuilds
the generated tables from the stored lists without network and without the module.

## What failed or had to be corrected

- The first probe counted `COLLATE` as known because its call without quotes is a syntax error; it is not known.
- Examples of the syntax pages mostly refuse for a missing sample table (399 of 1,231 accepted with an empty catalog),
  which says nothing about support. The statements of `probes.py` replaced them.
- Macro names that begin with an underscore cannot be exported by a Jinja module; they are renamed before rendering.
- The rule that a CTE is executed once per reference was first recorded as not documented; it is stated in the `WITH` section of `query-syntax`.
- Shares were first given for all projects together only. 33 of the 79 projects have at most 3 final tables and lift them;
  the classes by size are now shown beside (independent review R77).
- T05 first said that the kernel cannot compute `Float` of Lean. That is wrong for 4.36.0.
- The groups that need uninterpreted functions or special premises were first inside the stages; they are now P1 and P2.
- Headings of level 4 were first left out (923 sections instead of 1,262).
