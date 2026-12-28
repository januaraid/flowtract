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

**Documents of core 1.4.8 or older**: around an update `preOps` and `postOps` are sent **instead of** `incrementalPreOps` and `incrementalPostOps` (`semver.gt(version, "1.4.8")`, ES 102-132).

**Joining** (QT 71-114): each text is trimmed, a blank one is left out, each text but the last one with code gets a `;` **before** its trailing comments; the last gets none.

**A missing dataset** (RUN 698-781, QT 144-152): no job of its own. The first task that writes there is wrapped, in the same job: `create schema if not exists ...; begin ... end;`. Other tasks that write there wait for it. If it succeeds, they are sent unwrapped; **if it fails, the next one that waited is wrapped itself**, and so on, because the dataset may or may not have been made. So more than one job of a run can be wrapped, and one after a failure can meet a dataset that is there. The check of an assertion is never wrapped. For an operation this happens only with `hasOutput`.

## 3. The run around the jobs

- **Order**: an action starts when the actions it depends on, as far as they are in the run, have ended successfully; otherwise it is skipped (RUN 455-537). A failed assertion (a row count above 0) is a failure (RUN 848-855).
- **Retry, asked for**: `--action-retry-limit`, 0 by default, sends the **whole text** again up to that many times (RUN 822-832). The source exempts tasks of the type `operation`, but the tasks of operations have the type `statement` (ES 247), so **operations are sent again as well**. Only the sending is repeated: the count of an assertion that found rows is not.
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

`setMetadata` (`cli/api/dbadapters/bigquery.ts` 380-411, 704-738) sends the schema it has read in the same call also where only a description or labels are set. It writes a description into a field only where the action lists the column; a listed column without a description gets an empty one. Observed by the main session on 2026-12-29 (`tables.patch` on a materialized view, one run each, fictional objects, no proof): description and labels alone, and the same with the unchanged schema, are accepted; the schema with an empty description on each column is refused. An action that lists a column is refused by Flowtract, so for an accepted materialized view the schema goes back as it was read, and nothing is left to confirm: the earlier premise is gone. Labels without a description, where the call carries an empty description of the object, are accepted too (one run).

### 4.2 What is proved

**The relation** (`Respelt`, `Whole/SentAgrees.lean`). Both texts are cut into the same parts. A part that comes from the author, or from what BigQuery reports (names, query, clauses, options, conditions, keys, the columns of the existing table), stands in both **character by character**, in a stated order. A part that is the tool's own wording is the same or is one of the 15 pairs of `spellings`: `OPTIONS(` and `options (`, `)as ` and `) as `, `=` and ` = ` between an option and its value, `,` and `, ` between options, `, ` and `,` between columns where the tool compares them first, nine pairs that differ in blanks and line breaks, and the comment before the last `DROP TABLE`. Nothing is said about tokens, and no difference in the author's text is passed over. That BigQuery takes the two spellings of a pair to mean the same is no theorem; the pairs are listed in `TrustBoundary.lean`. They are harmless only beside closed texts: the product refuses written values that are open (`placedProblems`) and leaves an open query to the analyzer.

- **Creation** (`creation_agrees`, `creation_jobs`) of a table, view, materialized view or incremental table: the job is `preOps`, the drop, the creating statement, `postOps`. For tables and incremental tables the creating statement is `RawNode.wholeText` in this sense.
- **Update** with `onSchemaChange` IGNORE (`update_agrees`, `update_jobs`): the job is `incrementalPreOps`, the update, `incrementalPostOps`; its statements are `DataformUpdate.statements` in this sense, for all three methods, if the staging table is given the name the tool chose.
- **Update** with `onSchemaChange` FAIL, EXTEND or SYNCHRONIZE (`Whole/SentCompared.lean`). `Cli.comparing` says what the block runs for the columns it finds, with every possible decision of the setting. If the table and the new rows have columns of the same names (letter case kept, any order), no setting stops the script or changes a column (`decided_quiet`); the block then makes and drops the empty table and runs `DataformUpdate.statements` in the sense above, with the columns in the order the script lists them and its name of the staging table (`compared_agrees`, `compared_jobs`). **Where the names are compared**: the tool looks after the statements of `incrementalPreOps`, in the same script, and no statement of the author stands between this place and the staging table (`Cli.aroundCompared`, ES 532-582). The product follows the columns through all statements before (`ALTER TABLE`, `DROP` and `CREATE`, also in a text computed for `EXECUTE IMMEDIATE`) and asks for the same names at this place (`Script.keepsColumns`, `Translate.namedAt`); `Translate.Script.Ends.compared` proves it of an update script with `Script.Ends`, which the update script of every node of a delivered translation has. Its other hypotheses: the target is no saved copy and has a name of several parts (`NoSaved`, `nameParts?`), and what the job of the staging table does before it makes that table leaves the columns of the target as they are (`hi`). No theorem about the whole step uses it yet. Refused (4): other names there, a table that is not there at this place, and a condition that decides whether the table is made, dropped or changed. For the table in the warehouse before the run it is the stated premise on the existing table. The empty table changes no other name (`beside_name`); the order of the columns does not matter to what is read of INSERT and MERGE (`insert_order`, `merge_order`), also where the assignments of the MERGE come in another order than its columns (`compared_sets`: that order is the only difference of the texts then). Conditions and names pass through the computed text unchanged (`dynamicText_value`). `compared_jobs` gives both sides whole: the author's statements before, the two statements of the empty table, the update, the author's statements after.
- **Columns added in the middle of the query.** `EXTEND` and `SYNCHRONIZE` append a new column to the table, while the creation puts it where the query has it. The two orders then stay different until a full refresh. These updates name every column, so that no value goes to another column. The first run after such a change of the query finds other columns than the query makes and is outside: the premise on the existing table does not hold for it.
- **Partitions by the time of ingestion.** The query of the tool has no filter on hidden columns (ES 373-377), and BigQuery lists `_PARTITIONTIME` of such a table (observed, one run): FAIL and EXTEND would stop every run, SYNCHRONIZE would try to drop the column. A script that makes such a table is refused (`partitionReasons`); that the table in the warehouse is not one is part of the printed premise (`emptyTableAsks`).
- **Jobs**: `creation_jobs` and `update_jobs` speak of `RawNode.jobs`, from which the conversion starts. Both sides send exactly one job with the same texts of the author before and after, in the same order.
- **Which run it is** (`run_of`): no table seen is `create`; a table seen, a full refresh asked and the table not protected, or its protection overridden, is `refresh`; the rest is `incremental`.
- **Operations** (`operation_jobs`): both sides send one job of the texts of `queries` that are not blank, the same characters in the same order, or nothing. The tool looks at nothing and drops nothing.
- **Assertions** (`assertion_jobs`): Flowtract writes nothing for them and uses them for the order of the run only. The tool sends the statement that makes the view of the assertion's own name and, in a job of its own, the count. `view_alone`: the first of the two leaves the view and writes no other name. The count reads only. This holds where the query is one statement. A `;` in the query begins another statement, which the tool sends as well and which can change any table; the product searches such a query, of an assertion as of a table or a view, for what it writes, like the statements of an operation (`Adapter.Dataform.several_searched`; for dbt the compiled code of a model or a test, `Dbt.writers`). An assertion whose second statement changes the table of a node of the closure stands outside the closure, like any operation there: the target is not refused for it, and the printed premise that nothing outside the closure interferes covers it.
- **Property graphs**: one statement, `CREATE OR REPLACE PROPERTY GRAPH`, with the author's body behind it as it stands (ES 249-257). A `;` in the body is treated like one in a query.

**Around the statements** (`Whole/SentJob.lean`, in the meaning of a run of `Whole/Run.lean`):

- `wrapped_ends`, `wrapped_can`: a job whose script stands in the block for a missing dataset does what the script does alone, with the same statements having stood, or it fails at the statement that makes the dataset, before any statement of the script. Every run of the script alone is also one of the wrapped job.
- `dropped_made`: after the drop and the creating statement of a table, the table holds the rows of the query. `dropped_viewed`: after the drop and the making of a view, the name holds the view. Every other name whose rows do not go by their age holds what it held. Rows of other tables may go by age meanwhile; no table is asked to keep its rows.
- `drop_unread`: a query that does not read the dropped name, also not through a view, has the same results with and without the drop, if the tables it reads keep their rows.

These speak of a job in which both statements have ended. Trusted: that BigQuery takes the text of the block to mean such a block, and that making a dataset changes no table (`TrustBoundary.lean`).

### 4.3 What the theorems suppose, and what the product does there

| Hypothesis | What the product does where it does not hold |
|---|---|
| the entry is not disabled | nothing is sent. A disabled table is read as an external input, and the report lists it (`disabled_table_is_input`); a disabled operation without an output is no node; any other disabled node is refused |
| the text is not made at run time | refused, or an external contract; for an assertion, which is no node, `writers` lists it as an action whose statements are not known. `Cli.sends` answers "not covered" for any such table, operation or assertion (`Programmed`; RUN 582-600, BUILD 119-135) |
| the target names project, dataset and table in characters that are accepted | refused |
| the version is three numbers | accepted with the warning `version_not_confirmed` if there is any digit; read as "1.4.8 or older" where three numbers cannot be read, so two different lists of operations are refused |
| for an update: newer than 1.4.8, or the two lists of operations are the same | refused (`operationsByVersion`); this is the hypothesis of `update_jobs` |
| `onSchemaChange` is absent or IGNORE, or the columns have the same names | refused where the creation and the update make columns of different names; for the table that is there, a premise (`Verify.statePremise`), and that the names agree in letter case is printed for these nodes (`emptyTableAsks`): with SYNCHRONIZE a column `ID` where the SQL makes `id` would be dropped and added empty |
| `incrementalQuery` is there and not empty | unusable input, 3 |
| the days of an expiration are written as an integer | not looked at; the compiler writes them so |

### 4.4 The differences that remain

| # | Difference | What covers it |
|---|---|---|
| 1 | a view is written as `create or replace table` | the text is how the analyzer is asked for the query. **That a view and a table made from the same query give the same rows is false in general**: a table stores a NULL array as an empty one and `-0.0` as `0.0`, and refuses an array with a NULL element, while a view keeps all of these. The model tells the two apart (`GoogleSql/Core/Stored.lean`). What has to be shown in the whole-path theorem is that the delivered node is a view of this query; nothing may be derived from the table the text would make |
| 2 | the drop of a view or table of the other kind, between `preOps` and the creating statement | `dropped_made`, `dropped_viewed`, `drop_unread` where both statements end, for a node without statements around its query. For a node with `preOps` or `postOps` that no object of the other kind stands there is **a printed premise** (`otherKindPremise`). A query that reads the target's own name while an object of the other kind stands there sees the old object; `drop_unread` asks that it does not. If the creating statement fails after the drop, the name is left without an object |
| 3 | options of a plain view are missing | the options that are accepted are texts, labels and an expiry of the view, which is a premise (`viewOptionFields`) |
| 4 | the joining into one script: `;` before or behind trailing comments, texts of white space only | `joined_same` (`Whole/SentJoined.lean`), by the lemma that serves dbt too (`script_finished`, `Whole/Joined.lean`): what the tool joins (`Cli.joined`, QT 71-114) and what Flowtract joins are the same script but for white space, comments and empty statements. Asked of each text (`Cli.Closed`): its quotations and comments are closed (a comment to the end of the line needs no line break), and `trim` takes off its ends only what GoogleSQL counts as white space. For the texts of the author around a statement and for operations both follow from the refusals of the reader (`around_closed`, `operation_script`, `Whole/SentScript.lean`); since then a text that begins or ends with U+1680, U+2028, U+2029 or U+FEFF is refused (`oddEnds`). `script_of` puts it beside `creation_jobs`, `update_jobs` and `compared_jobs`. **A hypothesis there**: the tool's own statement in the middle, which holds the query, is closed, too; `closed_behind` reduces it to the query and the words before it. Trusted (`TrustBoundary.lean`): the tool finds the end of the last word where `Lex.lex` does |
| 5 | no block around the job for a missing dataset | `wrapped_ends`, `wrapped_can`, for a job that is one script. `dataset_first`: the statement that makes the dataset, before any other work, a view or a drop included, fails or changes nothing of what follows. Trusted there: BigQuery carries out a block without DECLARE and EXCEPTION as its statements in their order; the model has no block around the making of a view. `inside_same`: the text in the block is the same script as the text without it. Several jobs of a run can be sent in such a block, when the first one fails: the theorems speak of each job from any state, also with the dataset there already, so each is covered |
| 6 | an update that compares columns is written without the comparison | `compared_agrees`, `compared_jobs`, `beside_name`, `insert_order`, `merge_order` (4.2). Trusted: `INFORMATION_SCHEMA.COLUMNS` lists the columns, `EXECUTE IMMEDIATE` runs the computed text, a carriage return in a condition may become a line feed. `emptied_fails`, `emptied_rows` (`Whole/SentEmpty.lean`): the query that makes the empty table fails only where the update query can fail, on the same tables and with the same meaning of the functions, and gives no row. Trusted: the analyzer reads `select * from (q) as insertions limit 0` as this tree |
| 7 | the staging table has a fixed name | `update_agrees` holds for every name. `staging_name` (`Whole/Renamed.lean`): with another name that the script does not use, every other name holds the same afterwards, with the same error, if any; both names are as good as absent before. Trusted: the analyzer answers both texts by the same tree but for the name |
| 8 | an unknown kind under the name of a node (materialized view, external table, snapshot): the tool takes it for absent | a premise (`completeRunPremise` names the case); `Found.Known` states it, `dropping_leaves` says what it gives. It must not be asked of a node that is itself a materialized view: its own object stands there from the second run on |
| 9 | "blank" of JavaScript includes more characters than `blankText` | a text of such characters only is refused (`Dataform.oddTexts`, `blank_alike`). At the edges of a text with code the tool trims them as well and Flowtract keeps them; a text of the author around a statement, or of an operation, with such a character at an edge is refused (`oddEnds`). For the query itself it is left to the analyzer |
| 10 | a `protected` table, a full refresh asked and `--override-protected` | the tool makes the table anew (`run_of`). **Outside the model**, which says that a protected table is never refreshed; stated in `TrustBoundary.lean` |
| 11 | a job is sent again after a failure (chapter 3) | what an earlier attempt did stays. In particular, if only `postOps` failed after a view was replaced by a table, the second attempt meets a table with the statement `drop view if exists`, because the text is the same, and fails. That is a failure of the run, never another result. The printed premise names "the script of a table" as its example; it should name operations too |

## 5. Not settled

- **The connection to the whole-path theorem** is made for a plain table only: `plain_node` (`Whole/SentNode.lean`) shows that the node `Dataform.node`, about which that theorem speaks, is the one `Cli.ofTable` gives, for an existing dataset. It asks that `materialized` is not true. `Dataform.Plain` does not say this; the reader refuses such a table. For every other entry `Cli.IsNode` says what the node is, and the whole-path theorem does not reach it yet; 1 of the table above belongs there.
- That the job with the drop **and with statements of the author around it** does what Flowtract's script does without the drop is not proved. It is the printed premise named under 2.
- **A query of several statements** in a node that sends only its query is refused with 4 (`checkKinds_refused`, `step_several_refused`): Dataform sends such a text as it stands, and Flowtract would have read it as one query.
- **For the list of the phase** (docs/completion-plan.md, to be added by the main session): `onSchemaChange` other than IGNORE needs no refusal; its theorems are about texts, columns and single scripts, and are not yet connected to the whole-path theorem. The state of the columns there has to be `Whole.Columns`.
- **Where the project itself makes an object of another kind** under the name of a node, by a statement of its own: inside the closure it is refused, because the analyzer is asked for the kinds of `scriptKinds` only, and no statement that creates a view, materialized view, snapshot or external table is among them. An operation **outside** the closure is not read; it falls under the general premise that nothing outside the closure interferes. This was read from the source, not tried.
- The wording of the premise for 8, with the exception for materialized views: "Before the run there is, under the name of each table and logical view of the closure, nothing, a table or a logical view (no materialized view, external table or snapshot); under the name of a materialized view of the closure there may also be a materialized view."
- What is sent for a plain table is written twice: `Dataform.texts` (`Whole/Sent.lean`) and `Cli.ofTable`; `plain_node` shows that they agree. `Cli.ofTable` is the general one and replaces the other when the whole-path theorem speaks of more entries.
- **A job without a statement.** The tool leaves out blank texts only (QT 93-114, ES 238-248): an operation of comments only, or of `;` only, is sent as it stands, and BigQuery refuses it (observed by the main session). Texts of comments before or after the statement of a table are harmless, because the job holds that statement; a lone `;` there is not. The refusal (4) is written on the branch of the dbt work, with one predicate for both tools (`Adapter.noStatement`, `Dataform.idleTexts`), and comes with that merge; it is not on this branch.
- **Dataform on Google Cloud** is another program. This source shows neither its statements nor its order, retries or treatment of a view under a table's name. Only comments and settings mention it (such as `preserveGovernanceControls`, Iceberg tables); nothing said here may be carried over to it.
