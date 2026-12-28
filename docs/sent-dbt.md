# What dbt sends: reading of the official source

Written on 2026-12-28 by the implementer (P1-8 of phase 20). Not reviewed and not approved. Chapters 1 and 2 are a reading of source code: dbt was not run for them, and BigQuery was not used. The definition made from it is `formal/Flowtract/Whole/SentDbt.lean`, the comparison with what Flowtract writes `SentDbtWritten.lean`; chapter 4 says what is proved and what is open.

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
| snapshot | no table (view, materialized view, external) | dbt stops before the hooks | GL`materializations/snapshots/snapshot.sql`:10-18 |
| snapshot | absent | hooks (`transaction: false`, then the others); a query for the columns of what follows; `create or replace table … as ( select *, … from ( q ) sbq );`; grants; docs; hooks (the others, then `transaction: false`) | `snapshot.sql`:21-38, 82-105; `helpers.sql`:237-252 |
| snapshot | a table | hooks as before; API check of the types; with `check` or `new_record` a query for the columns of the query; job that makes the intermediate table; missing columns added by API; a query for its columns; `merge …`; grants; docs; hooks; API drop of the intermediate table before the last hooks | `snapshot.sql`:40-105; `helpers.sql`:41-230; `snapshot_merge.sql`:7-34; `strategies.sql`:51-190 |
| materialized view | absent | hooks (both kinds); one job `create materialized view if not exists … partition by … cluster by … OPTIONS(…) as q`; grants; docs; hooks (both kinds) | GL`materializations/models/materialized_view.sql`:1-121, BQ`relations/materialized_view/create.sql`:1-11 |
| materialized view | one is there, its settings unchanged, no full refresh | the same with `call bq.refresh_materialized_view('…')` as the job. **A changed query is not noticed** | `materialized_view.sql`:44-83 |
| materialized view | one is there, settings changed | `on_configuration_change: apply`: `alter materialized view … set OPTIONS(…)`, or drop and create in one job if partitioning or clustering changed; `continue`: nothing and **no hook inside a transaction**; `fail`: dbt stops | `materialized_view.sql`:55-83, 84-121 |
| materialized view | one is there with full refresh, or a view | one job: drop, then create | GL`relations/replace.sql`:7-50 |
| materialized view | a table | rename to a backup, create, drop the backup; read, but not written in the definition | the same |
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
- **Hooks**: one job each, trimmed; an empty one is not sent (GL`materializations/hooks.sql`:1-15). Models of the kinds table, view and incremental send only hooks **without** `transaction: false`; those with it are never sent. Seeds, snapshots and materialized views send both kinds, and before the first hook with `transaction: false` a job `commit;`, **also when that hook is empty** (lines 3-7 stand before the check). BigQuery refuses this job, because no transaction is open (observed by the coordinating session on 2026-12-28, not here), so every run of such a node fails.
- **Grants**: nothing without a configuration. If the relation was there: one query of the present grants, then one job with all `revoke` and `grant` statements that are needed; else only the grants (GL`adapters/apply_grants.sql`:42-55, 123-171).
- **Docs**: API calls only (BQ`adapters.sql`:108-145).
- **Comment**: dbt puts a comment before every text (dbt-adapters `base/connections.py`:390-393, CONN:341).

**Not covered here, named**: the whole run of a microbatch model (what one batch sends is defined and compared, chapter 4, point 7; which batches a run has is in no artifact), a materialized view over a table, Python models and materializations of a project or package, functions, clone and copy, partitioning by ingestion time, Iceberg tables. After the latest version of a versioned model dbt also writes a view under the name without the version (CORE`run.py`:278-348); it is a relation of its own.

## 3. Comparison with `RawNode.jobs`

Read side by side with `Adapter/Script.lean`, `Sent.lean`, `Update.lean` and `Dbt.lean` at 5b5a5c43; up to 16b4d9ec only the reading of dbt functions changed in these files. The order of the jobs, the order of the statements in a job, the conditions and columns of the merge, the partition expressions, the place of the headers and declarations, and the choice of hooks agree in the cases read. Three points do not follow from the product or its premises, and eight differences are intended.

### Found

| | case | dbt | Flowtract | effect |
|---|---|---|---|---|
| F1, **repaired** (64f95db1) | snapshot with a hook `{"sql": "", "transaction": false}` (empty or only white space) | sends a job `commit;` | accepted the snapshot and wrote no job | a verification could be established although every run of the snapshot fails. Now refused (4), with the way out: remove the hook, or leave `transaction: false` out |
| F2 | view model, something that is no view under its name, no full refresh | sends the pre-hooks and stops | writes the creation of the view | no wrong rows are claimed for a run that ends, but the premise that names it speaks of a **statement** that fails because it cannot replace what is there. Here dbt sends no such statement. The theorem about the whole path needs a premise that says it: under the name of a view model there is nothing or a view, or the run asks for a full refresh |
| F3 | incremental model with `on_schema_change` other than `ignore` | writes the columns of the merge in the order of the intermediate table | in the order of the existing table | same meaning, other text: a named difference. The theorem takes the list dbt uses. A snapshot has the same difference: its merge lists the columns in the order of the intermediate table |

**Settings sent for one kind of node and accepted silently for another** (found for Dataform: partitioning and clustering of a plain view). Looked for in dbt by comparing the options and clauses of the macros with `Dbt.configFields`, `optionShapes` and `expiryProblems`: `partition_by`, `cluster_by`, `require_partition_filter`, `partition_expiration_days` and `kms_key_name` of a view are not sent (BQ`adapters.sql`:69-82, IMPL:1342-1348) and are read as not sent; `enable_change_history` of a view stops dbt and is refused; `partition_expiration_days` of a table without partitioning by time is sent (IMPL:1322-1323) and refused; `require_partition_filter` is sent only with `partition_by` (1315-1319) and read so; `grant_access_to` is used for views and materialized views only. No case of this kind was found for table, view and incremental. For snapshots `sql_header` and `require_partition_filter` are refused; for materialized views only the settings `OPTIONS` takes are read. No case was found there either.

**Hooks with `transaction: false`, per kind.** Snapshot: every such hook refused, empty or not (`Dbt.snapshotHooks`). Seed: any hook refused. Materialized view: every such hook refused, the empty one included (`Dbt.outsideHookProblems`). Functions: any hook refused. Table, view, incremental: dbt never sends them; read as not sent, with the warning `hook_not_run`.

**A hook that makes or drops the target.** dbt fills its cache before on-run-start and does not notice what a hook does. Samples with altered artifacts, `read` only (2026-12-28, not committed): an on-run-start hook that drops, or creates, the target; a pre-hook of the model that does so with its own table; a post-hook of another model that drops the target. All end with 0. (An earlier state of this record said that none gives a warning. That was wrong: the script looked for the warnings in the wrong place of the answer.)

| Who sends it | What `read` says |
| --- | --- |
| on-run-start hook that drops the target | warning `table_written_elsewhere`, "runs before every node" |
| on-run-start hook `create table if not exists` of the target | no warning. The model's own case "the table is there" is met, with its premise about the columns |
| post-hook of another model that drops, replaces, renames onto or empties the table | warning `table_written_elsewhere` for every node that reads or makes the table and does not depend on that model, with the order: unknown, or after the node |
| the same with a text that cannot be read (`EXECUTE IMMEDIATE`, a macro, a `ref` the entry does not declare) | warning `object_perhaps_made_elsewhere` |
| the model's own pre-hook | no warning: the conversion reads the hook |

The reader of `wip/d20-order` (5dabf9b8) gives the same answers; there the turn comes from `Adapter.turnOf`, and `Adapter.written_told` proves that such an entry is named unless the node depends on it. Where the node does depend on it, the hook belongs to the closure, and the conversion refuses a statement that writes the table of another node; that was read in the code, not run.

- The model's own pre-hook: Flowtract writes the hook and then the job for the state at the start, which is what dbt does. After a drop the update fails in both. One exception: a pre-hook of a *view* model that drops a table of the same name. dbt still stops (F2), so the run fails and leaves no wrong rows; Flowtract takes the run as one that ends. Named by `ViewStands`, which speaks of the state before every hook.
- on-run-start and hooks of other nodes are outside the closure. The warnings above and the general premise cover them, that nothing outside the closure writes a table of it. Neither says *when* the state was looked up.
- Proposed: the premise below speaks of the state **when the run starts, before every hook**.

**Queries that only ask for columns** (snapshots, contracts, comparison of columns) are jobs of their own and can fail. They read the same query over the same tables as the job after them, and ask for no row; that they fail only where that job does is the reasoning the product already uses for contracts, not a theorem.

**Proposed sentence for the report** (F2; dbt only, only where a node of the closure is a view): "If something stands under the name of this view when the run starts, before any hook, it is a view, or the run asks for a full refresh." It is a statement about what earlier runs left. For tables that keep their content it should be one sentence with what is said today about the declared partitioning and clustering. The definition is `Whole.Dbt.ViewStands`; `view_ends_iff` proves that dbt does not stop by itself exactly when it holds. Printing it, for every view of the closure, and the clause in `Setup.Means` are not built here.

### Intended, and in the way of "equal up to white space"

The texts of `RawNode.jobs` are made to be analysed. Equality up to white space with what dbt sends is **false** for almost every node, for these reasons. None is a defect, but the theorem has to be stated for another function or needs a clause for each.

| | difference | place |
|---|---|---|
| I1 | a view is written as `create or replace table`. **Not the same in general**: a table stores a NULL array as the empty one and `-0.0` as `0.0`, and fails on an array with a NULL element; a view keeps all three | `RawNode.textWith`; the model reads the node as a view again (`Translate.queryStage`) |
| I2 | settings added for the analysis (`contractOptions`), and `OPTIONS` of the intermediate table left out | `wholeText`, `DbtUpdate.temporary` |
| I3 | `options (…)` in small letters, its entries in another order, `true` for `True`, and left out when empty | `optionsText`, `Dbt.optionsOf` |
| I4 | foreign keys are left out of the statement; their columns and the tables they name are read apart (since 2026-12-28 the primary key of a column stands beside the column, as dbt writes it) | `contractColumns`, `Dbt.foreignKeys` |
| I5 | copy_partitions is written as an `assert` and the merge of insert_overwrite in one job, instead of a query and copy jobs. Both stand in the same place (`update_copied`, `copied_place`), and the rows after them are those of the copies (`Translate.step_copies_read`) | `DbtUpdate.jobs`, `copyRows` |
| I6 | declarations added by Flowtract: the time span of a batch (its two variables stand where dbt writes the two times in quotation marks: `batch_code`), the unknown flag about NULL keys | `windowDeclarations`, `nullsFlagDeclaration` |
| I7 | not written: grants, queries for the columns of a contract, the view without the version, API drops, docs. The drop is in the compared list of creation and full refresh (chapter 4, point 3) | head of `Script.lean` |

## 4. The definition and what is proved

Implementer's work, not reviewed and not approved.

**Definition** (`Whole/SentDbt.lean`; imports the JSON values of Flowtract and nothing else, so no function that plans or writes a statement). `Settings` is what dbt holds of a node, `World` what it finds in the warehouse, `Step` a job, a question, or a call that is no SQL. `sends` gives for every node and every state either a list of steps, with the reason if dbt stops itself, or the name of a case that is not covered: the whole run of a microbatch model (one batch is `incremental` with `Settings.batch`), partitioning by the time of ingestion, a materialized view over a table, a snapshot with a contract or a strategy of the project, and what `Settings.foreign` names (Python, Iceberg, functions, the view without the version).

**Proved** (`Whole/SentDbtWritten.lean`), if the declaration Flowtract read and the settings of dbt say the same (`Agrees`, `SameSnapshot`), for both values of the flag about NULL keys:

| what Flowtract writes | against dbt | theorem |
|---|---|---|
| the jobs that update an incremental model: append, merge, insert_overwrite dynamic and static, with and without comparison of the columns | the same jobs, statements and order, letter by letter, but for the `OPTIONS` of the intermediate table; the columns are those dbt lists | `update_written` |
| the jobs of an update with `copy_partitions` | the job of the intermediate table is the same but for its `OPTIONS`; the second job holds the statements in the place of the copies and then the same `drop` | `update_copied` |
| every update run of an accepted incremental model, a batch included | the pre-hooks, these jobs, the post-hooks; the declarations of the time span of a batch are added in one place of one job | `node_ran` |
| the code of a batch | dbt's text with the two variables in the place of the two times; it is closed | `batch_code` |
| the script of a batch that makes the table, full refresh included | the declarations, then the same up to white space, comments and empty statements, with one `OPTIONS` clause in both | `batch_made`, `batch_refreshed` |
| the jobs that update a snapshot | the same, with the same exception and the same condition; the columns of the query and of `check_cols` are in the table | `SameSnapshot.jobs_written` |
| the query that creates a snapshot | letter by letter | `SameSnapshot.creation_written` |
| the scripts of the creation and of an update of an accepted snapshot, hooks included | the same up to white space, comments and empty statements, with one `OPTIONS` clause in both; the update text by text | `snapshot_created`, `snapshot_updated` |
| the script of an accepted view, hooks included | the same script with the first words `create or replace table` in place of `create or replace view` and one `OPTIONS` clause (I1) | `node_viewed` |
| nothing for a seed; its table is an input | everything dbt does for an accepted seed is directed at the table of the seed only | `accepted_seed_only` |
| the statement that creates the table of a model | `SameText`, with one and the same `OPTIONS` clause in both; its parts are closed texts by hypothesis here, which the refusals discharge (`made_text`) | `creation_written` |

**The entry** (`Whole/SentDbtEntry.lean`): `Settings.ofEntry` reads the settings from an entry of the manifest with rules written anew from the source, and names what it does not read (materialized views, Python, another catalog, nested contract columns, letters outside ASCII in a label, …). `answer` puts the three compile results, the state of the warehouse and `sends` together; the Jinja of the hooks is a parameter. A seed is taken to have rows.

**One finite comparison** (2026-12-28, by hand, not committed; no proof): `answer` and `RawNode.jobs` on the real dbt artifacts of `testdata/shop` (shop, history, keys, copies, contracts, readings), for a first run, a full refresh and an update, with invented columns. 65 pairs of job lists are the same (`SameJobs`, after `OPTIONS(…)`, the empty clause and `create or replace view` were written as Flowtract writes them), 29 differ, each for one of these reasons:

- I2: the expiration of the intermediate table, the settings for the columns of a contract; I5: `copy_partitions`.
- I3 has one more part: Flowtract writes `require_partition_filter = true`, dbt `True`.
- The creation of a snapshot: Flowtract wrote `as select …`, dbt writes `as ( select … )`. Gone since: Flowtract writes the parentheses too.
- The Jinja of a hook, which the comparison did not evaluate.
- A model with `full_refresh: false`, and a table whose SQL depends on the flag, in a run with `--full-refresh`: dbt sends the text rendered under the flag. Flowtract has no place for it; that the SQL does not depend on the flag is an outside premise of the product, which is printed.

No defect was found this way.

Also proved of the definition: over something that is no view and without full refresh, dbt sends nothing but the pre-hooks of a view model and stops (`view_stops`), otherwise it does not stop by itself (`view_goes_on`); an incremental model over a view makes the table (`incremental_over_view`).

**Open.** The theorem asked for, "for every node the reader accepts", is **not** reached:

1. **One entry read twice: done for incremental models** (`Whole/SentDbtRead.lean`). `statement_read`: for an entry whose settings the reader accepts, what `Settings.ofEntry` and `Adapter.Dbt.statementOf` read is the same declaration (`Agrees`): strategy, key, predicates, partitioning, the lists of columns, clustering, header, contract. `entry_written` puts it together with `update_written`: the jobs Flowtract writes from the entry are, text by text, those of the definition. It is stated for all three strategies; for a batch without the added declarations (`bare`). Its hypotheses are the differences that are left:
   - I4, the foreign keys of an enforced contract: dbt writes them, Flowtract reads them apart. They are no hypothesis but part of what is said: the texts are compared with those of dbt without its foreign keys (`Settings.withoutReferences`), which are those of dbt itself where the contract has none (`references_free`). BigQuery does not enforce them. No lemma says that the statement with them leaves the same rows. The difference about a `primary_key` beside a column is gone (I9).
   - I10, a `sql_header` of white space only: dbt sends it, Flowtract writes none. For creation and full refresh this is proved to change nothing (`blank_header`), so it is no hypothesis there; for update runs it still is.
   - The header of the update is read from the compile result of the update, the rest from that of the creation. The theorem is for one entry with equal headers; that the other settings are equal is what `changedProblems` checks, with no theorem here.
   - `microbatch` and `copy_partitions`: point 7.
   - The definition covers a range of `partition_by` only as three numbers; anything else is named as not covered.
2. **From the update to the run of a node: done for update runs** (`Whole/SentDbtJobs.lean`, `node_update`). For a table that is there, without a full refresh: the texts that `RawNode.jobs` of the node `modelNode` reads joins are the pre-hooks, the update and the post-hooks, job by job; dbt sends the same, but for `OPTIONS` of the intermediate table (I2) and the grants (I7). Hypotheses beside those of point 1:
   - I11, the texts of the hooks: **the same since 2026-12-28**. dbt takes blanks off both ends (the `strip` of Python, which also takes U+00A0 and U+3000), and Flowtract now writes the text without them too (`hookSent`); a hook of nothing but blanks is left out on both sides. `hooks_read` proves the two lists equal, for the hooks dbt runs, under one hypothesis: that the Jinja of a hook has the value Flowtract determines (`Renders`). `node_update` takes the equality as a hypothesis (`hpre`, `hpost`); `node_updated` discharges it, and those about the declaration and the refusals, for an accepted model. A hook that holds only comments or semicolons is sent as a job of its own and BigQuery refuses it (tried once per form): it is refused, and every hook that is left holds a statement (`Dbt.hook_states`).
   - The statements of a job are compared as a list of texts. The joining is proved for creation and full refresh (point 3), not put together with `node_update`.
3. **Creation and full refresh: done** for models of the kind `incremental` (`Whole/SentDbtCreation.lean`, `node_created`, `node_refreshed`) and for tables that every run makes anew (`node_rebuilt`: the kind `table`, and `full_refresh: true`). The scripts that `RawNode.jobs` of the node `modelNode` reads gives, hooks included and joined, are those of the definition up to white space, comments and empty statements (`SameJobs`), if both
   have the same `OPTIONS` clause; the second half of each theorem gives the scripts of dbt with its own clause (I3) and with the grants (I7). The third part says that both clauses hold the same options (`options_read`, `SameOptions`): the same names and values, one by one; only the order and the spelling of `true` may differ. Flowtract adds the settings for the columns of a contract (I2).
   Options that change rows or success, and what covers their **effect**, which the theorem does not speak about: `expiration_timestamp` (from `hours_to_expiration`), the table goes away: outside premise, form by `optionProblems`; `partition_expiration_days`, rows go away: the model lets any row that can fade be missing, form by `expiryProblems`; `require_partition_filter`, readers without a filter fail: refused or an outside premise; `enable_change_history`, DML after streaming can fail: outside premise; `kms_key_name`, the job fails without the key: outside premise. Description, labels and tags change no row; a form BigQuery refuses is refused (`docProblems`, `labelProblems`). dbt-bigquery 1.12.5 sends no `default_rounding_mode`.
   **The drop through the API is in the compared list.** The second half of each theorem says everything dbt does to the warehouse, in order (`Plan.acts`, `making`): the pre-hooks, the drop of what stands under the name if it is a view or a table with another partitioning or clustering (IMPL:274-284), the job that makes the table, the post-hooks, the grants, the calls for descriptions. Only questions that change nothing (`ask`) are left out.
   Flowtract writes no such drop, so the first half does not show it. Between the drop and the creation the name holds nothing: a header, a query or `_dbt_max_partition` that reads the own name fails there. No delivered translation has such a creation: `Translate.step_own_unread` proves for every node with a table or a view of its own that neither the creation nor the full refresh, the statements around the query included, reads the own name before a statement of the node makes it. Such a statement is refused (4). **Open**: a pre-hook that makes the own table itself, which a later statement then reads. dbt drops after the pre-hooks. Where the table of the hook has the partitioning and clustering of the model it drops nothing, and other ones are refused; but dbt decides about a view from what it saw before the hooks, so that a pre-hook which replaces a view by a table is followed by a drop that no statement here shows. What stays trusted is what is trusted of every read: that the analyzer names the tables a statement reads.
   The run model has a step of its own for it (`Sending.delete` in `Whole/Run.lean`, beside `job`, because no text is sent: whatever kind of object stands under the name goes, or the call fails and dbt stops). A theorem that ties `Plan` to a `Sending` and `Jobs` of that model is **open**.
   The full refresh takes the query and the `sql_header` of the result compiled with the flag. Hypotheses beside those of point 1 (`Accepted`): the Jinja of the hooks (I11), and that no key stands twice in `labels` or in `meta` (`KeysOnce`; the reading of the artifact refuses a repeated key, and that this gives `KeysOnce` is not proved). `Accepted` asks that the node read has no reason to be unsupported; that all compile results needed are there, that no setting and no header of another compile result is refused, and that the update has a declaration to write from (`statement_some`) follow from it (`supported_means`).
   **Descriptions in every language are covered** (`escaped_json`): the definition writes a description as `json.dumps` of CPython does (`Lib/json/encoder.py`, read in 3.13), and the text of Flowtract is the same character by character. **Labels too**, for the letters of `printedAlone`: Python (`unicode_repr`, `Objects/unicodeobject.c` of CPython) writes a printable character as it is, and so does Flowtract. The definition names blocks of letters that are printable (Latin, Greek and Cyrillic, Hebrew, Arabic, Devanagari, Thai, Japanese, Chinese, Korean), compared once with `str.isprintable` of Python 3.13. Still not covered, because `Settings.ofEntry` refuses the entry, so that the theorems say nothing about it: a label or a resource tag with another character outside ASCII, `'` or `\`.
   **That the joined texts are closed is proved, no hypothesis** (`Whole/SentDbtClosed.lean`, `made_text`): a model whose compiled query leaves a comment or a quotation mark open is refused (`Dbt.openQuery`), and so is one whose settings do, asked of the texts as they stand joined (`Dbt.joinedProblems`). All hypotheses that can be computed hold together on two invented entries with an enforced contract, a primary key beside a column and a foreign key (`Whole/SentDbtExample.lean`, an evaluation at build time, not a proof). That a table's SQL is the same under the full-refresh flag is an outside premise of the product, as before.
4. Of the named differences only F3 (as a condition), I2 and I6 (NULL keys) are dealt with in the theorems. No lemma about what a reader of the target finds exists for I1, I3, I4, the time span of I6, and I7. For I5 it is `Translate.step_copies_read`. For I1 there is none without a condition on the rows (table above). A lemma about the API drop may ask only of the target and of
   the tables the query reads that their rows do not fade, not of every table.
5. **Snapshots: done** (`Whole/SentDbtSnapshot.lean`). A snapshot whose settings leave a comment or a quotation mark open is refused now, as a model is (`Dbt.snapshotRefusal`). Not said: columns of `check_cols` that are missing from the table.
   **Seeds** (`Whole/SentDbtSeed.lean`): dbt loads the rows with a call that is no SQL; Flowtract writes nothing, and the seed is an input whose rows are confirmed outside. Proved is that all dbt does for it, the grants included, is directed at its own table. A seed with hooks that run is not accepted (`seed_unhooked`). Materialized views are defined, not compared by a theorem.
6. **A view written as a table (I1): the text is done, the reader is open.** `node_viewed` (`Whole/SentDbtView.lean`) says for every accepted view, first creation and later runs, that what Flowtract writes and what dbt sends are one text but for the word `table` or `view` and the clause `OPTIONS`; dbt also drops what stands there and is no view, under a full refresh. The query of dbt
   stands without parentheses, so that a comment at its end takes the `;` behind it with it; that this changes nothing is `last_ended`. That the analyzer resolves the query alike in both statements is trusted. *Effect of what is open*: nothing proved says that a reader of the view finds what a reader of the table `RawNode.jobs` writes would find; it is false for a NULL array, an array with a NULL element and `-0.0`. *Way out*: compare the view with the node of the model that `translate` makes of it, which is read as a query and not as a stored table, and state the lemma there; or keep a condition on the columns of the view.
7. **`microbatch` and `copy_partitions`: done, but for the points named here** (`Whole/SentDbtBatch.lean`). dbt runs the incremental materialization once per batch, with the code of the batch, the pre-hooks only for the first and the post-hooks only for the last, and no full refresh after the first (`Settings.batch`). Flowtract verifies one batch, for every time span.
   A batched model with a hook that runs is refused (`batch_unhooked`), and so is a batch text that leaves a comment or a quotation mark open.
   Not proved: that a variable of the type TIMESTAMP and the time dbt writes in quotation marks give the same value in the comparison (I6); that dbt puts the filter around the same tables (the Jinja values: outside premise); which batches run, and that they succeed one after another (`Dbt.batchPremise`).
   For `copy_partitions`, `update_copied` and `step_copies_read` are two theorems, joined only by the job both speak about (`copied_place`); a theorem that starts from the copies of `update` in the run model is **open** with the `Sending` of point 3.

**What "the same text" means here.** `SameText` ignores white space and comments between the parts of a text, and nothing else (`same_parts`): names, words and strings are the same character by character, letter case included, and a blank is compared where it decides the reading (`my-project`, `>=`). The query, the header and the hooks of the author
stand in both texts as they are; what may differ are the words of the tool and the blanks around them. Names are never folded.

**`sql_header` over the compile results.** `changedProblems` does not compare it; the creation, the update and the full refresh each take the one of their own result (`Dbt.headerOf`), as dbt does. So no equality is needed for the product. `entry_written` and `node_update` are stated for one entry and still ask for it (point 1).

## 5. What was not examined

- Whether a contract column that differs from the query only in letter case is handled as dbt does (`columns_spec_ddl.sql`:59).
- The statements that add, drop and change columns under `on_schema_change`: a step without its text.
- What `translate` and `verify` answer for the samples of chapter 3: only `read` was run.
- Anything a macro of a project overrides: an outside premise, as before.
