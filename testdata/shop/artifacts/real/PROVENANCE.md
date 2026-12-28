# Provenance of the real artifacts

Everything in this directory is the **unmodified output of the official CLIs**, run on the
fixture projects `../../dataform` and `../../dbt`, for `contracts/` on
`../../contracts/dataform` and `../../contracts/dbt`, for `history/` on `../../history/dbt`, for `storage/` on `../../storage/dataform`,
for `views/` on `../../views/dataform`, for `copies/` on `../../copies/dbt`, for `readings/` on `../../readings/dataform` and `../../readings/dbt`, and for `keys/` on `../../keys/dataform` and `../../keys/dbt`. Nothing was edited afterwards. The
negative cases that were made by rewriting these files are generated into `../altered/`
(not committed; listed in `../ALTERED-CASES.md`), never here.

Generated on 2026-12-13 (UTC 07:25–07:30), Windows 11, Git Bash. All sets were generated
again together after the last change of the fixture sources (dbt: the `on-run-start` /
`on-run-end` hooks in `dbt_project.yml`, the models `events_since_cutoff`,
`events_protected_flag_branch` and `orders_flag_table`, which branch on
`flags.FULL_REFRESH`; Dataform: the table `jit_event_summary`, compiled at run time), with
the procedure below. The set `dbt/full-refresh/` is new.

The two Dataform artifacts were generated again on 2026-12-13 (UTC 12:30–12:35) with the
same tools and procedure, after a change of the Dataform fixture sources only: the SQL of
`definitions/unsupported/daily_revenue_mv.sqlx` was corrected (`SUM(o.amount_cents)`; the
column was ambiguous and BigQuery rejects such a query), and the original, invalid SQL was
kept as the view `definitions/invalid/daily_revenue_ambiguous.sqlx`, a negative case for
the analysis of the SQL. The dbt sets were not generated again (the dbt project did not
change). Compared with the previous `compile.json`, the new one differs in exactly these
two actions.

The artifacts were produced offline: no warehouse, no connection to Google Cloud. Separately,
during the investigation of phase E1, the compiled SQL and the update behaviour were
compared with compiles and runs on a private development project and agreed for all models
that were run; no detail and no output of that project is stored here.

## Tools

| Tool | Version | Source |
| --- | --- | --- |
| Dataform CLI (`@dataform/cli`) | 3.2.1 | npm |
| Dataform Core (`@dataform/core`) | 3.2.1 (`dataformCoreVersion` in `workflow_settings.yaml`; installed by the CLI itself at compile time) | npm |
| Node.js / npm | 24.22.0 / 11.19.1 | |
| dbt-core | 1.12.8 | PyPI |
| dbt-bigquery | 1.12.5 | PyPI |
| dbt-adapters / dbt-common | 1.25.0 / 1.39.0 | PyPI (dependencies) |
| Python | 3.13.15 | |

Format versions the artifacts state themselves: Dataform `dataformCoreVersion` = `3.2.1`
(the compile JSON has no separate format version); dbt `metadata.dbt_schema_version` =
`https://schemas.getdbt.com/dbt/manifest/v12.json` (manifest) and
`https://schemas.getdbt.com/dbt/run-results/v6.json` (run results).

## Environment of every run

    CLOUDSDK_CONFIG=<an empty directory>      # no gcloud configuration, no application default credentials
    GOOGLE_APPLICATION_CREDENTIALS            # unset
    NO_GCE_CHECK=true  METADATA_SERVER_DETECTION=none
    DBT_SEND_ANONYMOUS_USAGE_STATS=False  DO_NOT_TRACK=1
    PYTHONUTF8=1

No run used a credential or reached Google Cloud. The GCP project id `flowtract-fixture` is
fictional.

The commands were run from drive letters mapped with `subst` (`S:` = `testdata/shop`,
`T:` = a scratch directory), because some artifacts record absolute paths (see below).
Any neutral path works.

## Dataform

| File | Command (in `S:\dataform`) | Exit code |
| --- | --- | --- |
| `dataform/compile.json` | `dataform compile --json > compile.json` | 0 (stderr empty) |
| `dataform/compile-with-errors.json` | the same command in a copy of the project (`definitions/` and `workflow_settings.yaml`) to which `tools/dataform_broken/broken_ref.sqlx` was added as `definitions/mart/broken_ref.sqlx`; `TEMP` and `TMP` set to a neutral directory, CLI started from the neutral drive | 1 (the JSON is still printed; the errors are in `graphErrors` and, as text, on stderr) |

`compile.json` was byte-identical between the two runs made for each generation (the CLI
started from two different install paths). For the earlier state of the project it was
also compared between working directories and with and without the `flowtract/` directory
in the project (identical); that comparison was not repeated after the last change. `compile-with-errors.json` is a real
artifact of a project that does not compile; a reader must reject it. Its
`graphErrors.compilationErrors[].stack` holds absolute paths of the machine that compiled
(the temporary directory the CLI copies the project to, with a random name, and the
install path of the CLI) — the reason for the neutral paths.

## dbt

`dbt compile` with dbt-bigquery cannot run without a client object for BigQuery and asks
the warehouse which relations exist. It was run without any connection to Google Cloud:

* **stub**: the unmodified project, profile `dbt/profiles-offline` (placeholder token, API
  endpoint on 127.0.0.1), and `tools/bq_stub.py` answering the metadata lookups from a
  declared state (`--state none`: no table exists; `--state all`: every table exists).

(An override of the macro `is_incremental` in a copy of the project also yields the two
branches without a stub, but that is a compile result of a changed project; no such set
is stored.)

| Directory | Method | Command (in the project directory) | Exit code |
| --- | --- | --- | --- |
| `dbt/parse/` | no connection, no credentials (`profiles.yml`) | `dbt parse --profiles-dir .` | 0 |
| `dbt/creation/` | stub, `--state none` | `dbt compile --no-populate-cache --profiles-dir profiles-offline` | 0 |
| `dbt/incremental/` | stub, `--state all` | `dbt compile --no-populate-cache --profiles-dir profiles-offline` | 0 |
| `dbt/full-refresh/` | stub, `--state all` | `dbt compile --no-populate-cache --full-refresh --profiles-dir profiles-offline` | 0 |
| `dbt/incremental-empty-flag/` | stub, `--state all` | `dbt compile --no-populate-cache --empty --profiles-dir profiles-offline` | 0 |

The stub was started with
`python -I tools/bq_stub.py --port 19050 --state <none|all> --datasets raw,staging,mart --schemas tools/stub_schemas.json`
(and `--log <file>` outside the repository).

Each set holds `manifest.json`, `run_results.json` and `compiled/` exactly as dbt wrote
them to `target/` (`parse/` has the manifest only: `dbt parse` compiles nothing and writes no run results).
`full-refresh/` is the compile result of the explicit full refresh: its `run_results.json`
has `args.full_refresh: true` (the other sets do not have the key), and
`events_since_cutoff`, `events_protected_flag_branch` and `orders_flag_table` have the code
of their `flags.FULL_REFRESH` branch. Under the flag the `depends_on.macros` of the first
two do not list `macro.dbt.is_incremental` (their body does not reach that call), while
the creation and the incremental set list it: dbt records the macros a rendering called.
The environment variable `DBT_FULL_REFRESH` was unset in every run.
`incremental-empty-flag/` is a real artifact that a reader must reject: `--empty` rewrites
every `ref` and `source` into `(select * from ... where false limit 0)`.

Not stored, with the reason: `graph.gpickle` (a Python pickle; loading it runs code, and
`parent_map` / `child_map` of the manifest carry the same graph), `partial_parse.msgpack`
(dbt's parse cache), `graph_summary.json` (derived from the graph), `semantic_manifest.json`
and `osi_document.json` (empty for this project), `perf_info.json` (timings), `logs/`.

## Data about the machine in the artifacts

Checked for user names, absolute paths, machine names and anonymous ids.

* Dataform `compile.json`: none. File names are relative with `/`.
* Dataform `compile-with-errors.json`: absolute paths in the stack traces (see above),
  written by the CLI: paths on the substituted drive `T:` (`T:\…\tmp\dataform--…\node_modules\…`,
  the temporary copy of the project, and `T:\tools\dataform\…`, the install path of the CLI).
* dbt `manifest.json`: `nodes["seed.shop.country_names"].root_path` is the absolute project
  directory (`S:\dbt` here). `metadata.user_id` is `null` because anonymous usage
  statistics are off; `metadata.invocation_id` is a random id of the run.
* dbt `run_results.json`: `args.project_dir` and `args.log_path` are absolute paths
  (`S:\dbt`, `S:\dbt\logs`); `args.invocation_command` is the command line.

Harmless and different on every run: `generated_at`, `invocation_id`,
`invocation_started_at`, `run_started_at`, `created_at` of every node, and the timings in
`run_results.json`.

## Windows

The dbt artifacts were written on Windows: relative paths in the manifest use `\`
(`original_file_path`, `path`, `patch_path`, `compiled_path`), and the files under
`compiled/` have CRLF line endings although `compiled_code` in the manifest has LF (the
source files are LF). The Dataform JSON has `/` and LF. The `compiled_path` of the two
on-run hooks has a `.` segment (`target\compiled\shop\.\dbt_project.yml\hooks\...`),
while their files are under `compiled/shop/dbt_project.yml/hooks/`. What dbt writes there
on Linux or macOS was not examined.

## contracts/

Generated on 2026-12-22 from `../../contracts/`, with Dataform CLI and Core 3.2.1, dbt-core 1.12.8 and
dbt-bigquery 1.12.5, in the environment above. No dbt model of this project is incremental, so one
compile result is enough.

| Directory | Command | Exit code |
| --- | --- | --- |
| `contracts/dataform/compile.json` | `dataform compile --json > compile.json` (in the project) | 0 |
| `contracts/dbt/creation/` | the stub with `--state none`, then `dbt compile --no-populate-cache --profiles-dir profiles-offline` (in a copy of the project on a neutral drive) | 0 |

## history/

Generated on 2026-12-25 from `../../history/dbt`, with dbt-core 1.12.8 and dbt-bigquery 1.12.5, in the environment above,
in a copy of the project on a neutral drive (`S:\dbt`). The stub was started as for `dbt/`.

| Directory | Command | Exit code |
| --- | --- | --- |
| `history/dbt/creation/` | the stub with `--state none`, then `dbt compile --no-populate-cache --profiles-dir profiles-offline` | 0 |
| `history/dbt/incremental/` | the stub with `--state all`, then the same command | 0 |
| `history/dbt/full-refresh/` | the stub with `--state all`, then `dbt compile --no-populate-cache --full-refresh --profiles-dir profiles-offline` | 0 |

`dbt compile` does not split a microbatch model into batches: the compiled query of `events_microbatch` has no condition on
`occurred_at`. dbt adds that condition at `dbt run`, one batch at a time. The same query stands in all three results.

## storage/

Generated on 2026-12-25 from `../../storage/dataform`, with Dataform CLI and Core 3.2.1 and Node.js 22.24.0, on Linux, without credentials and with
an empty gcloud configuration. The project has no `flowtract/` directory of its own beside its definitions.

| Directory | Command | Exit code |
| --- | --- | --- |
| `storage/dataform/compile.json` | `dataform compile --json > compile.json` (in the project) | 0 |

## views/

Generated on 2026-12-25 from `../../views/dataform`, with Dataform CLI and Core 3.2.1, in the environment above.

| Directory | Command | Exit code |
| --- | --- | --- |
| `views/dataform/compile.json` | `dataform compile --json > compile.json` (in the project) | 0 |

## readings/

Generated on 2026-12-25 from `../../readings/`, with Dataform CLI and Core 3.2.1, dbt-core 1.12.8 and dbt-bigquery 1.12.5, in the
environment above. No model of this project is incremental, so one compile result is enough.

| Directory | Command | Exit code |
| --- | --- | --- |
| `readings/dataform/compile.json` | `dataform compile --json > compile.json` (in a copy of the project; npm offline, from its cache) | 0 |
| `readings/dbt/creation/` | the stub with `--state none`, then `dbt compile --no-populate-cache --profiles-dir profiles-offline` (in a copy of the project, `S:\dbt`) | 0 |

## keys/

Generated on 2026-12-27 from `../../keys/`, with Dataform CLI and Core 3.2.1, dbt-core 1.12.8 and dbt-bigquery 1.12.5, in the
environment above. Two models are incremental, so that there are three compile results of dbt.

| Directory | Command | Exit code |
| --- | --- | --- |
| `keys/dataform/compile.json` | `dataform compile --json > compile.json` (in a copy of the project; npm offline, from its cache) | 0 |
| `keys/dbt/creation/` | the stub with `--state none`, then `dbt compile --no-populate-cache --profiles-dir profiles-offline` (in a copy of the project, `S:\dbt`) | 0 |
| `keys/dbt/incremental/` | the stub with `--state all`, then the same command | 0 |
| `keys/dbt/full-refresh/` | the stub with `--state all`, then the same command with `--full-refresh` | 0 |

## copies/

Generated on 2026-12-28 from `../../copies/dbt`, with dbt-core 1.12.8 and dbt-bigquery 1.12.5 (dbt-adapters 1.25.0, dbt-common 1.39.0,
Python 3.13.18), on Linux, with the environment variables above, in a copy of the project at the neutral path `/mnt`. The stub was started
with `--datasets raw,mart` and without `--schemas`.

| Directory | Command | Exit code |
| --- | --- | --- |
| `copies/dbt/creation/` | the stub with `--state none`, then `dbt compile --no-populate-cache --profiles-dir profiles-offline` | 0 |
| `copies/dbt/incremental/` | the stub with `--state all`, then the same command | 0 |
| `copies/dbt/full-refresh/` | the stub with `--state all`, then the same command with `--full-refresh` | 0 |

`dbt compile` writes neither the copy jobs nor the statement that creates the intermediate table; the setting `copy_partitions` stands in the
manifest. The query of a model is the same in all three results.
