# What dbt sends: reading of the official source

Written on 2026-12-28 by the implementer (P1-8 of phase 20), before the definition `Whole/SentDbt.lean`. Not reviewed and not approved. This is a reading of source code: nothing was run, no text was compared by a program, and BigQuery was not used.

**Source.** The released packages dbt-core 1.12.8, dbt-bigquery 1.12.5, dbt-adapters 1.25.0 and dbt-common 1.39.0 from PyPI (the versions of `testdata/shop/artifacts/real/PROVENANCE.md`), not a checkout of the Git tags. That both hold the same files was not checked. Line numbers are of these packages.

| short | path |
|---|---|
| BQ | dbt-bigquery, `dbt/include/bigquery/macros/` |
| MAT | BQ`materializations/` |
| IMPL, CONN | dbt-bigquery, `dbt/adapters/bigquery/impl.py`, `connections.py` |
| GL | dbt-adapters, `dbt/include/global_project/macros/` |
| CORE | dbt-core, `dbt/` |

## 1. The questions that were to be looked up first

1. **A view under a table's name, and the reverse.**
   - Model `table`: whatever is there and is no table is dropped by an API call, then the table is created (MAT`table.sql`:6, 19-21, 33-35). No flag is needed.
   - Model `incremental`: a view is dropped by an API call and the table is created, **with or without full refresh**, also with `full_refresh: false` (MAT`incremental.sql`:109-114). `is_incremental()` is false then (GL`materializations/models/incremental/is_incremental.sql`:7-11), so this is the text of the creation. Something that is neither table nor view (materialized view, external table) goes the way of a table: update without full refresh, replacement with it (116-161).
   - Model `view`: over anything that is no view, dbt drops it only under full refresh; otherwise it **stops with an error after the pre-hooks and sends nothing more** (BQ`relations/view/replace.sql`:23, 28-30; MAT`view.sql`:2-8).
   - Seed over a view: dbt stops after the pre-hooks (GL`materializations/seeds/seed.sql`:24-25). Snapshot over anything that is no table: dbt stops before the hooks (GL`materializations/snapshots/snapshot.sql`:16-18).
2. **`is_replaceable` without a relation**: true (IMPL:759-760). Also true if the relation is gone when it asks (766-767), which is the case after a view was dropped. Otherwise partitioning and clustering must both match (769-774; 689-740). It asks the warehouse at that moment, not the cache.
3. **Looking up and pre-hooks.** What stands under the name comes from a cache filled **once, before on-run-start** (CORE`task/run.py`:1308-1319: schemas, cache, on-run-start). The materialization reads the cache before the pre-hooks (MAT`table.sql`:5, 12; `incremental.sql`:79, 96; `replace.sql`:15, 23). dbt's own creations and drops update the cache; statements in hooks do not. So a relation that a hook makes or drops is not noticed. The columns of an existing table are asked after the pre-hooks (`incremental.sql`:144-149).
4. **One job or several.** Every `statement` block and every `run_query` is one job, whatever number of statements it holds (GL`etc/statement.sql`:4-27, 46-52; CONN:247-314, 338-343). `begin` and `commit` of the adapter do nothing (CONN:86-87, 161-165). See chapter 2 for each case.
5. **`dbt retry`** is a new invocation with the flags of the earlier one, the full-refresh flag included (CORE`task/retry.py`:85-118). It selects the nodes with the status error, fail, skipped, runtime error or partial success (131-140) and calls `run()` of the original task (173-199). So the project is parsed again (121), the cache is filled again, on-run-start and on-run-end are sent again, and a selected node is sent from its beginning; nodes that succeeded are not sent. Of a microbatch model with some successful batches only the failed batches are sent, as updates (142-158; `run.py`:884-901). Apart from this, a single job can be sent again within a run (`job_retries`, 1 unless set: CONN:301-314).

## 2. Cases

"API" is a call that is no SQL job. "Grants" and "docs" are explained below the table. Jobs are in the order they are sent.

| case | state of the warehouse | sent, in this order | source |
|---|---|---|---|
| ephemeral | any | nothing; its query is compiled into the readers | CORE`task/base.py`:326-335 |
| table | absent, or a table with matching partitioning and clustering | pre-hooks; `create or replace table … as ( q );`; post-hooks; grants; docs | MAT`table.sql`:12, 27-42 |
| table | a table with other partitioning or clustering | the same, with an API drop before the creation | `table.sql`:27-30 |
| table | no table (view, materialized view, external, function) | the same, with an API drop before the creation | `table.sql`:19-21 |
| view | absent, or a view | pre-hooks; `create or replace view … as q;`; **grants; post-hooks**; docs; authorized-view grants (API) | `replace.sql`:23-40, `view.sql`:15-25 |
| view | no view, full refresh | the same, with an API drop before the creation | `replace.sql`:28-30 |
| view | no view, no full refresh | pre-hooks, then dbt stops | `view.sql`:6 |
| incremental | absent | pre-hooks; creation; post-hooks; grants; docs | MAT`incremental.sql`:96, 104-107, 165-172 |
| incremental | a view | the same, with an API drop before the creation, whatever the flag | `incremental.sql`:109-114 |
| incremental | other, full refresh | the same, with an API drop if not replaceable | `incremental.sql`:116-124 |
| incremental | other, no full refresh | pre-hooks; **update** (next table); post-hooks; grants; docs; API drop of the intermediate table if one was made for the comparison | `incremental.sql`:126-176 |
| seed with rows | absent or a table | hooks (both kinds); API drop if there; load job; `alter table … set OPTIONS(…)`; grants; docs; hooks (both kinds) | GL`seed.sql`:17-59, MAT`seed.sql`:17-40 |
| seed without rows | absent or a table | as before, with a `create table` job instead of the load | MAT`seed.sql`:2-24 |
| on-run-start, on-run-end | — | each hook one job, in order; after a failure the rest are not sent | CORE`run.py`:1157-1256, 122-141 |

The full-refresh question is `config.full_refresh` if set, else the flag (GL`materializations/configs.sql`:6-12). If on-run-start fails, the nodes are skipped unless the project switches `skip_nodes_if_on_run_start_fails` off (default true: CORE`contracts/project.py`:374; `task/runnable.py`:701-705).

**Update of an incremental model.** With `on_schema_change` other than `ignore`, a job that creates the intermediate table comes first (`incremental.sql`:136-142), then the comparison of the columns; then the statements read the intermediate table.

| strategy | jobs after that | source (MAT`incremental_strategy/`) |
|---|---|---|
| merge with keys (also the default) | one: header; `merge … on (p) and (…) when matched then update … when not matched then insert …` | `merge.sql`:22-55, GL`…/incremental/merge.sql`:15-60 |
| append (merge without `unique_key`) | one: the same with `FALSE` as the last condition and no `when matched` | GL`merge.sql`:37-39, 47 |
| insert_overwrite, `partitions` given | one: header if there is no intermediate table; `merge … on FALSE when not matched by source and <partition> in (…) then delete when not matched then insert …`; `drop table if exists` if there is one | `insert_overwrite.sql`:128-162 |
| insert_overwrite, dynamic | one: `declare dbt_partitions_for_replacement …`; the intermediate table unless it is there; `set (…) = (…)`; the merge; `drop table if exists` | `insert_overwrite.sql`:202-248 |
| copy_partitions, dynamic | intermediate table unless it is there; `select distinct <partition>`; **one copy job per partition** (API, `WRITE_TRUNCATE`); `drop table if exists` | `insert_overwrite.sql`:181-200, 19-38 |
| copy_partitions, `partitions` given | the same with a `select` of the listed values | `insert_overwrite.sql`:97-125 |
| copy_partitions with merge | dbt stops after the pre-hooks | `incremental.sql`:98-102 |
| microbatch | per batch the statements of insert_overwrite; pre-hooks only with the first batch, post-hooks only with the last | `microbatch.sql`:20-28, CORE`run.py`:904-993, 1063-1138 |

- **Conditions of the merge**, in order: `predicates`, or if that is empty `incremental_predicates`; the condition on the partitioning column if `require_partition_filter`; the keys (`incremental.sql`:91, `merge.sql`:45-51, GL`merge.sql`:23-39). A list of keys gives `S.k = D.k` for each. A key written as a text gives `(S.k = D.k)`, or the form that matches NULL if the flag `enable_truthy_nulls_equals_macro` is on (`merge.sql`:13-19).
- **Updated columns**: `merge_update_columns` as written, else the columns without `merge_exclude_columns`, else all; both together stop dbt (GL`…/incremental/column_helpers.sql`:61-83).
- **Comparison of the columns** (MAT`models/incremental/on_schema_change.sql`:3-80). `fail` with a difference: dbt stops. `append_new_columns`, `sync_all_columns`: added columns by API, dropped columns by one `alter table` job, changed types by a `create or replace table` job each. The columns of the merge are then those of the **intermediate** table, in its order (line 76).
- **Creation text** (BQ`adapters.sql`:1-41): `declare _dbt_max_partition …` if an incremental model's query contains that name (`common.sql`:1-13, `incremental.sql`:30-43); header; `create or replace table`; columns and constraints of an enforced contract; `partition by`; `cluster by`; `OPTIONS(…)`, written also when empty; `as ( q );`. Under a contract the query is wrapped, and two more jobs ask for the columns first (GL`relations/column/columns_spec_ddl.sql`:35-74).
- **View text** (`adapters.sql`:69-82): header; `create or replace view`; `OPTIONS(…)`; `as q;`.
- **Options**: IMPL:1275-1348. The intermediate table has the description, labels, tags, key and an expiration of 12 hours; not the partition filter, partition expiration or change history.
- **Hooks**: one job each, trimmed; an empty one is not sent (GL`materializations/hooks.sql`:1-15). Models of the kinds table, view and incremental send only hooks **without** `transaction: false`; those with it are never sent. Seeds, snapshots and materialized views send both kinds, and before the first hook with `transaction: false` a job `commit;`, **also when that hook is empty** (lines 3-7 stand before the check).
- **Grants**: nothing without a configuration. If the relation was there: one query of the present grants, then one job with all `revoke` and `grant` statements that are needed; else only the grants (GL`adapters/apply_grants.sql`:42-55, 123-171).
- **Docs**: API calls only (BQ`adapters.sql`:108-145).
- **Comment**: dbt puts a comment before every text (dbt-adapters `base/connections.py`:390-393, CONN:341).

**Not covered here, named**: microbatch (the statements of one batch are those of insert_overwrite; which batches a run has is in no artifact), snapshots, materialized views, Python models and materializations of a project or package, functions, clone and copy, partitioning by ingestion time, Iceberg tables. After the latest version of a versioned model dbt also writes a view under the name without the version (CORE`run.py`:278-348); it is a relation of its own.

## 3. Comparison with `RawNode.jobs`

Read side by side with `Adapter/Script.lean`, `Sent.lean`, `Update.lean` and `Dbt.lean` at 5b5a5c43; up to 16b4d9ec only the reading of dbt functions changed in these files. The order of the jobs, the order of the statements in a job, the conditions and columns of the merge, the partition expressions, the place of the headers and declarations, and the choice of hooks agree in the cases read. Three points do not follow from the product or its premises, and seven differences are intended.

### Found

| | case | dbt | Flowtract | effect |
|---|---|---|---|---|
| F1 | snapshot with a hook `{"sql": "", "transaction": false}` (empty or only white space) | sends a job `commit;` | accepts the snapshot and writes no job: `Dbt.snapshotHooks` leaves blank hooks out with the reason that they are not sent | if BigQuery refuses `commit;` outside a transaction, every run of the snapshot fails while a verification can be established. That BigQuery refuses it was not checked. Repair: refuse blank hooks of this kind too |
| F2 | view model, something that is no view under its name, no full refresh | sends the pre-hooks and stops | writes the creation of the view | no wrong rows are claimed for a run that ends, but the premise that names it speaks of a **statement** that fails because it cannot replace what is there. Here dbt sends no such statement. The theorem about the whole path needs a premise that says it: under the name of a view model there is nothing or a view, or the run asks for a full refresh |
| F3 | incremental model with `on_schema_change` other than `ignore` | writes the columns of the merge in the order of the intermediate table | in the order of the existing table | same meaning, other text: the theorem needs the columns as a parameter that the relation fixes, or equality up to their order |

**Settings sent for one kind of node and accepted silently for another** (found for Dataform: partitioning and clustering of a plain view). Looked for in dbt by comparing the options and clauses of the macros with `Dbt.configFields`, `optionShapes` and `expiryProblems`: `partition_by`, `cluster_by`, `require_partition_filter`, `partition_expiration_days` and `kms_key_name` of a view are not sent (BQ`adapters.sql`:69-82, IMPL:1342-1348) and are read as not sent; `enable_change_history` of a view stops dbt and is refused; `partition_expiration_days` of a table without partitioning by time is sent (IMPL:1322-1323) and refused; `require_partition_filter` is sent only with `partition_by` (1315-1319) and read so; `grant_access_to` is used for views and materialized views only. No case of this kind was found for table, view and incremental. Seeds and snapshots were looked at less closely, materialized views not.

### Intended, and in the way of "equal up to white space"

The texts of `RawNode.jobs` are made to be analysed. Equality up to white space with what dbt sends is **false** for almost every node, for these reasons. None is a defect, but the theorem has to be stated for another function or needs a clause for each.

| | difference | place |
|---|---|---|
| I1 | a view is written as `create or replace table` | `RawNode.textWith` |
| I2 | settings added for the analysis (`contractOptions`), and `OPTIONS` of the intermediate table left out | `wholeText`, `DbtUpdate.temporary` |
| I3 | `options (…)` in small letters, its entries in another order, and left out when empty | `optionsText`, `Dbt.optionsOf` |
| I4 | the primary key of a column is written behind the columns; foreign keys are left out | `contractColumns`, `Dbt.keysOf` |
| I5 | copy_partitions is written as an `assert` and the merge of insert_overwrite in one job, instead of a query and copy jobs | `DbtUpdate.jobs`, `copyRows` |
| I6 | declarations added by Flowtract: the time span of a batch, the unknown flag about NULL keys | `windowDeclarations`, `nullsFlagDeclaration` |
| I7 | not written: grants, queries for the columns of a contract, the view without the version, API drops, docs | head of `Script.lean` |

## 4. Proposal for the definition and the theorem

Implementer's proposal, not carried out.

1. `Whole/SentDbt.lean` states chapter 2 as a relation between the entries of the compile results, the facts about the warehouse and a list of steps; a step is a job with its text or an API call (drop, copy, load, description). Its facts are: what stood under the name when the cache was filled, whether that is replaceable, the columns at the moment they are asked, the flag, and the flag about NULL keys. A case dbt stops in is a list of steps and the mark that it stopped, so that the relation is total; the cases named above are "not covered".
2. The theorem compares the **steps**, not the raw texts: hooks and headers up to `SameScript` (`Whole/Texts.lean`: the same tokens without white space, comments and closing semicolons, where a gap between two signs or beside `.`, `@`, `-` counts); every other difference gets a lemma of its own; I1 to I4 through one stated correspondence of a creation (same name, clauses, query, and the same set of options); I5 as a theorem about meaning with the premise about partitions that the report already shows; I7 as steps that change no row and no column.
3. I3 can go away by writing `OPTIONS` as dbt does, in its order and also when empty. That changes texts people see and is therefore only proposed.

## 5. What was not examined

- Whether a contract column that differs from the query only in letter case is handled as dbt does (`columns_spec_ddl.sql`:59).
- The texts of snapshots line by line, and materialized views beyond their hooks.
- Anything a macro of a project overrides: an outside premise, as before.
