# What Dataform sends: the reading of its source

Written on 2026-12-28 by the implementer (part of P1-8 of phase 20), not reviewed and not approved. It is the ground of `formal/Flowtract/Whole/SentDataform.lean` (what is sent); `Whole/SentAgrees.lean` compares Flowtract's texts with it. Chapter 5 says what is not settled.

Read: github.com/dataform-co/dataform at the tag `3.2.1` (`version.bzl` names 3.2.1). The published npm package `@dataform/cli` 3.2.1 was compared in one place only (`createOrReplace` in `bundle.js`: the same). Lines are those of the tag. Short names of files, all below `cli/api/`:
**ES** `dbadapters/execution_sql.ts`, **BQ** `dbadapters/bigquery.ts`, **RUN** `commands/run.ts`, **BUILD** `commands/build.ts`, **STATE** `commands/state.ts`, **QT** `utils/query_transforms.ts`.

This is a reading of a source, no proof and no observation. What BigQuery does with a text is said only where a document or an observation is named.

## 1. What the tool looks at

| Question | Answer | Lines |
|---|---|---|
| When | once, before the first job, for all entries of `tables`; never again during the run, also not before a retry | BUILD 16-27, STATE 4-15 |
| For which entries | `tables` only. Operations and assertions are sent without a look | BUILD 16-27 |
| Kinds | `TABLE`, `VIEW`, everything else `UNKNOWN` (materialized view, external table, snapshot) | BQ 324-365 |
| `UNKNOWN` | has the number 0 and is filtered out: the tool treats the name as **absent** | STATE 11-13, `protos/db_adapter.proto` 56-60 |
| Columns | top-level names of the schema, in its order; used only by an update with `onSchemaChange` IGNORE | BQ 357, ES 213 |
| Is it an update | the target is there, is no view, and (no full refresh asked, or `protected` without `--override-protected`) | ES 90-100 |
| Datasets | the missing ones are listed once at the start, for actions that have tasks and write to their target | RUN 408-443, 132-139 |

## 2. What is sent, by case

Everything of one entry of `tables` is **one text and so one job** (ES 142-154, QT 93-114). There is no transaction around it: what was done before an error stays.

| Entry | State of the warehouse | Texts, in this order | Lines |
|---|---|---|---|
| table | absent, unknown kind, or table | `preOps`; `create or replace table`; `postOps` | ES 156-176, 584-609 |
| table | view | `preOps`; **`drop view if exists`**; `create or replace table`; `postOps` | ES 165-171, 71-80, 277-279 |
| view | absent, unknown kind, or view | `preOps`; `create or replace view`; `postOps` | ES 156-176 |
| view | table | `preOps`; **`drop table if exists`**; `create or replace view`; `postOps` | ES 165-171 |
| materialized view | as for a view (a materialized view that is there is an unknown kind, so nothing is dropped) | as for a view, with `create or replace materialized view` | ES 600 |
| table, view | full refresh asked | no difference | ES 156-176 |
| incremental, creation | absent or unknown kind; or a table with full refresh asked and not protected | as for a table | ES 178-206 |
| incremental, creation | view | `preOps`; `drop view if exists`; `create or replace table`; `postOps` | ES 196-206 |
| incremental, update, IGNORE | table | `incrementalPreOps`; the DML with the columns of the **existing** table; `incrementalPostOps` | ES 102-132, 212-214 |
| incremental, update, FAIL, EXTEND, SYNCHRONIZE | table | one block that holds everything, see below | ES 301-333, 335-582 |
| operation | any | its texts that are not blank, one job; `hasOutput` changes no text and drops nothing | ES 238-248 |
| assertion | any | **two jobs**: `create or replace view <name>`, then `select sum(1) as row_count from <name>`; a table under the name is not dropped | ES 259-275, 611-614 |
| property graph | any | `CREATE OR REPLACE PROPERTY GRAPH` | ES 250-257 |
| any, disabled | any | nothing; the action counts as successful | ES 235, 239, 260, RUN 34-36, 559-564 |
| operation without a text that is not blank | any | nothing | ES 242-245 |
| table compiled at run time | as for its type | the text comes from a program at run time; the state is the one read before the run | RUN 582-598, 887-983 |
| notebook, data preparation | any | nothing: this command line tool does not run them | BUILD 56-67 |

**The creating statement** (ES 584-609): name, `partition by`, `cluster by`, `OPTIONS(...)`, `as`, query. The clauses and the options are written **for views too**. `partition_expiration_days` and `require_partition_filter` stand there only with `partitionBy` and only if they are neither 0 nor false; then every entry of `additionalOptions` as it is written.

**The DML of an update.** The query is `incrementalQuery`, or `query` if that is absent or empty (ES 138-140); with a non-empty `where` it is put into `select * from (...) as subquery where ...` (ES 82-88).

| Declared | Statement | Lines |
|---|---|---|
| no strategy, unspecified or MERGE, without `uniqueKey` | `insert into ... select` | ES 60-69, 291-299 |
| the same with `uniqueKey` | `merge ... on` equality of the keys, `updatePartitionFilter` behind `DATAFORM_DEST.`, the non-blank `incrementalPredicates` | ES 637-665, 281-289 |
| INSERT_OVERWRITE | temporary staging table; a block that declares the list of partitions and merges `ON FALSE`; drop of the staging table | ES 624-635, 667-705 |

**The block of an update that compares columns** (ES 301-582): `incrementalPreOps`; an empty **real** table `<name>_df_temp_<id>_empty` in the dataset of the target; comparison through INFORMATION_SCHEMA; drop of the empty table; an error for a difference the policy forbids; temporary staging table with the query; for EXTEND and SYNCHRONIZE `ALTER TABLE` through EXECUTE IMMEDIATE; the DML through EXECUTE IMMEDIATE, with the columns of the **query**; drop of the staging table; `incrementalPostOps`. On an error the empty table is dropped and the error raised again.

**Documents of core 1.4.8 or older**: `preOps` and `postOps` also around an update (ES 102-132).

**Joining** (QT 71-114): each text is trimmed, a blank one is left out, each text but the last one with code gets a `;` **before** its trailing comments; the last gets none.

**A missing dataset** (RUN 698-781, QT 144-152): no job of its own. The first task that writes there is wrapped, in the same job: `create schema if not exists ...; begin ... end;`. Other tasks wait and are sent unwrapped after a success. The check of an assertion is never wrapped. For an operation this happens only with `hasOutput`.

## 3. The run around the jobs

- **Order**: an action starts when the actions it depends on, as far as they are in the run, have ended successfully; otherwise it is skipped (RUN 455-537). A failed assertion (a row count above 0) is a failure (RUN 848-855).
- **Retry, asked for**: `--action-retry-limit`, 0 by default, sends the **whole text** again up to that many times (RUN 822-832). The source exempts tasks of the type `operation`, but the tasks of operations have the type `statement` (ES 247), so **operations are sent again as well**.
- **Retry, always**: up to 3 attempts of the whole text if the message of BigQuery says that retrying may solve the problem (BQ 46, 503-593).
- **Settings of a job** (BQ 469-485, 506): the project of the credentials, not the one of the target; standard SQL; location, labels, reservation; no default dataset.
- **Afterwards**: for an entry of `tables`, description, column descriptions, policy tags and labels are set through the API; if that fails, the action has failed although the rows are written (RUN 658-682, BQ 382-411).

## 4. Compared with what Flowtract writes (`RawNode.jobs`)

### 4.1 Defects found: settings sent for a kind of object that has no such clause or option

| Setting | Kind | What the tool does | Before | Now |
|---|---|---|---|---|
| `partitionBy`, `clusterBy` | plain view | writes the clause into CREATE VIEW, which has none in the documented form | accepted without a reason | refused (`Never.viewPartition`, `Never.viewCluster`) |
| `partitionExpirationDays`, `requirePartitionFilter` with `partitionBy` | plain view | writes the options | accepted | refused through `partitionBy` |
| `partitionExpirationDays` with `partitionBy` | materialized view | writes `partition_expiration_days`, which is not among the documented options of a materialized view | accepted | refused (`Never.materializedExpiration`) |

The compiler lets them pass: `publish("v", {type: "view"}).query(...).bigquery({partitionBy: "d"})` is compiled by the real CLI 3.2.1 without an error (tried on 2026-12-28, exit code 0, no `graphErrors`; inside the config block it is an error, `core/actions/view.ts` 675-686). That BigQuery refuses the statements follows from its documents. Observed on 2026-12-29 by the main session, one run of each statement on a fictional table (a finite observation, no proof): `CREATE MATERIALIZED VIEW ... PARTITION BY d OPTIONS(partition_expiration_days = 3)` fails with `Unknown option: partition_expiration_days`, the same with `require_partition_filter = true` fails likewise, and without the option the statement is accepted. The clauses on a plain view were not observed. `verify` was not run on a project with these settings.

Accepted and **not sent**, so without effect: `updatePartitionFilter` and `incrementalPredicates` on anything but an update with keys or a replacement of partitions; `where` on a kind that is not incremental; `partitionExpirationDays` and `requirePartitionFilter` without `partitionBy`. 

**Policy tags and descriptions**, which the tool sets through the API after the run (chapter 3). Official pages read on 2026-12-28 (seven, three of them in part): none says that a policy tag can be set on a column of a view or materialized view. The introduction to column-level security names BigLake tables, BigQuery tables and BigQuery Omni tables as what it supports, and says that views enforce the tags of the tables they read. So whether the call succeeds for a view is **open and not observed**; it is a printed outside premise (`Dataform.viewPremises`). The call comes after the rows are written; if it fails, the action is reported as failed and what waits for it does not run.

The introduction to materialized views says that single columns of a materialized view cannot have descriptions, while the tool sends them. Observed on 2026-12-29 by the main session (API, one run, fictional objects, no proof): a description and labels of the object itself are accepted for a table, a view and a materialized view; descriptions of columns for a table and a view; for a materialized view that call fails with `Schema update for materialized views is not supported.` The action then fails after the view is made. So an entry in `actionDescriptor.columns` of a materialized view is **refused** (`Never.materializedColumns`, `Dataform.columns_fit`).

`setMetadata` (`cli/api/dbadapters/bigquery.ts` 390-401) sends the schema it has read in the same call also where only a description or labels are set. Whether the observed call for the description and the labels of a materialized view carried the unchanged schema is not recorded; until that is seen, it stays a printed premise (`Dataform.materializedPremises`).

### 4.2 What is proved

`creation_agrees` and `update_agrees` (`Whole/SentAgrees.lean`), for one entry of `tables` that the reading does not refuse:

- **Creation** of a table, view, materialized view or incremental table: the job is `preOps`, the drop, the creating statement, `postOps`. The creating statement has the tokens of the text written from Flowtract's clauses and options (`clausesOf`, `writtenOptions`), words compared without letter case; for tables and incremental tables this is `RawNode.wholeText`. The query is the same text.
- **Update** with `onSchemaChange` IGNORE, by a document newer than core 1.4.8: the job is `incrementalPreOps`, the update, `incrementalPostOps`. Its statements have the same tokens as `DataformUpdate.statements`, for all three methods, if the staging table is given the name the tool chose.

Tokens are compared without white space and comments. Hypotheses that the reading does not check: the days of an expiration are written as an integer (the compiler does so); the update query leaves no quotation or comment open; `incrementalQuery` is not empty; the words the tool adds to the staging name close no backquote. For a table, `materialized` is not true (the reading refuses it).

Checked beside the proofs, on tasks recorded from the real CLI (`research/execution-sql/dataform`), a finite comparison:

- The definition of what is sent, against 102 recorded actions: 81 have the same characters, 2 differ for a known reason (blank lines and a closing `;` from splitting the staging script in three; a byte order mark missing in the repository's copy), 19 are named as not covered (3 compiled at run time, 16 that compare columns).
- The hypotheses above, evaluated for the 83 recorded entries of `tables`: they hold for 62. The others are 2 disabled entries, 3 compiled at run time, and 16 that compare columns.

**The jobs** (`Whole/SentJobs.lean`). `creation_jobs` and `update_jobs` carry this to `RawNode.jobs`, from which the conversion starts, for the runs `create`, `refresh` and `incremental` of tables and incremental tables: both sides send exactly one job, with the same texts of the author before and after the statement of the tool, in the same order. That the tool's "empty" and `blankText` agree on the author's texts is no hypothesis: a text without any visible ASCII character that is not blank for Flowtract is refused (`Dataform.oddTexts`, `blank_alike`). Views are not in these two theorems (row 1), and the joining of the texts is not compared (row 4).

**Around the statements** (`Whole/SentJob.lean`, in the meaning of a run of `Whole/Run.lean`):

- `wrapped_ends`, `wrapped_can`: a job whose script stands in the block for a missing dataset does what the script does alone, with the same statements having stood, or it fails at the statement that makes the dataset, before any statement of the script. Every run of the script alone is also one of the wrapped job.
- `dropped_made`: after the drop and the creating statement of a table, the table holds the rows of the query and every other name what it held. Hypotheses: no row fades by age, the table is no temporary one, the job ends normally. `drop_unread`: a query that does not read the dropped name, also not through a view, has the same results with and without the drop.

Trusted: that BigQuery takes the text `create schema if not exists ...; begin ... end;` to mean such a block, and that making a dataset changes no table.

### 4.3 The differences that remain

| # | Difference | What covers it |
|---|---|---|
| 1 | a view is written as `create or replace table` | `creation_agrees` gives the tool's statement with its own kind word, clauses and options; the step from there to `wholeText` is stated for tables only. That the table made by the query has the rows and columns a reader of the view gets is not a theorem here |
| 2 | the drop of a view or table of the other kind, between `preOps` and the creating statement | `dropped_made` and `drop_unread` for a table that replaces a view. Not covered: the drop of a table before a view is made, and rows that fade by age. An operation in `preOps` still sees the old object, one in `postOps` the new |
| 3 | options of a plain view are missing | the options that are accepted are texts, labels and an expiry of the view, which is a premise (`viewOptionFields`) |
| 4 | the joining into one script: `;` before or behind trailing comments, texts of white space only | **not compared here**; the lemma is written for both tools in `Whole/Texts.lean` (another session) |
| 5 | no block around the job for a missing dataset | `wrapped_ends`, `wrapped_can`: proved for a job that is one script; no premise needed. Not yet used in the whole-path theorem |
| 6 | an update that compares columns is written without the comparison | **accepted form without a theorem**. To be proved, or refused at the end of the phase (chapter 5) |
| 7 | the staging table has a fixed name | `update_agrees` holds for every name. That the name does not matter for the rows is not a theorem here |
| 8 | an unknown kind under the name of a node (materialized view, external table, snapshot): the tool takes it for absent | accepted as a premise that is printed (chapter 5); `Found.Known` states it, `dropping_leaves` says what it gives. **Not printed yet** |
| 9 | "blank" of JavaScript includes more characters than `blankText` | nothing remains for the texts around the statement, the conditions and the texts of operations: a text of such characters only is refused (`Dataform.oddTexts`) |
| 10 | an empty `incrementalQuery`: the tool takes `query`, Flowtract keeps the empty text | expected to be refused by the analyzer, not tried |
| 11 | the premise on retries names only "the script of a table" | its first sentence covers every job; the example should name operations too |

## 5. Not settled

- Lemmas for 1, 4, 6 and 7 of the table above and for the open part of 2, and the connection to the whole-path theorem.
- **For the list of the phase** (docs/completion-plan.md, to be added by the main session): "`onSchemaChange` other than IGNORE (Dataform): accepted form without a theorem that the update written without the comparison of columns does what the tool's script does. Prove it, or refuse it at the end of the phase."
- **Where the project itself makes an object of another kind** under the name of a node, by a statement of its own: inside the closure it is refused, because the analyzer is asked for the kinds of `scriptKinds` only, and no statement that creates a view, materialized view, snapshot or external table is among them. An operation **outside** the closure is not read; it falls under the general premise that nothing outside the closure interferes. This was read from the source, not tried.
- Premise for 8, printed only for the nodes for which it matters; the whole-path work puts it into the output: "Before the run there is, under the name of each table and view of the closure, nothing, a table or a logical view (no materialized view, external table or snapshot)."
- `Whole/Sent.lean` says that a statement creating the dataset is sent first and does not concern the contents. The tool sends no such statement of its own: the first task that writes to a missing dataset is wrapped in the same job, `create schema if not exists ...; begin ... end;`, operations only with `hasOutput`, checks of assertions never. In that state the text differs from `texts`.
- Operations and assertions are described in `SentDataform.lean` but not compared.
- **Dataform on Google Cloud** is another program. This source shows neither its statements nor its order, retries or treatment of a view under a table's name. Only comments and settings mention it (such as `preserveGovernanceControls`, Iceberg tables); nothing said here may be carried over to it.
