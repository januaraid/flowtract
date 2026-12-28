# Work order: operations that make external tables, views, models, indexes and datasets (branch wip/d20-ops, local name d20-ops)

Read first: CLAUDE.md, docs/lean-spec-conventions.md, docs/development-principles.md. Everything needed is in this file and the repository.

## Goal
In a Dataform operation, statements that are no table (CREATE/DROP EXTERNAL TABLE, CREATE/DROP VIEW, CREATE/DROP/ALTER MODEL, indexes, datasets, EXPORT) are read with a stated meaning. An independent review of commit 1a5a7366 found holes (below, in full). The task is: make the branch build, finish the repairs, run the samples, hand back. No new form of statement before that.

## State
Commits on the branch, newest first:
- `7a761450` **WIP, does not build, never compiled at all**: the repairs of the review findings.
- `58b77af7` merge of d20-sound (3fa75253). Its last full build stopped in Translate/Refusal.lean only (`refuses_finished`: `makerFault?` had no lemma). `makerFault_named` was added and has not been compiled; modules after it were not seen green. Conflicts were solved in Translate/Noted.lean and Translate/Told.lean (`RawStmt.changes` has arms for `.unstored (.model c)` and `.aside (.alter .model a)`).
- `40916597` CREATE VIEW in an operation = `Stage.single true q`. Last commit whose full build was green (audit not run on it).
- `1aa1deff` merge of d19-next 31384fc0: full build green, audit 0 violations.
- `1a5a7366` and before: external tables, models, indexes, datasets, EXPORT (this is what was reviewed).
First thing: check out 58b77af7, build all, repair, so that the merge is known good; then go to 7a761450. Rebase is not wanted; put fixes in new commits.

## Decided, and why
1. **Class, not sample.** Every option and every field of the statements for external tables, models and datasets is (a) modelled, (b) without effect, with its ground, (c) a premise shown to the user, or (d) refused. The list comes from the option table of the analyzer / the official documentation; an unlisted option is refused, and the build checks this. In Tree/Script/Read.lean: `filesSettings` (roles rows/drops/checked), `filesOptions`, `filesFaults`, `filesDrops`, `modelOptions`. Still missing: a theorem that nothing outside the list passes (`filesFaults` refuses a name not in `filesOptions`), the same table for datasets checked against its documentation, and a look at every *field* of the three statements (ResolvedCreateExternalTableStmt, ResolvedCreateModelStmt, ResolvedCreateSchemaStmt and the Alter/Drop ones).
2. **One definition of "what is there after this statement"** for CREATE, CREATE OR REPLACE, CREATE IF NOT EXISTS, DROP, DROP IF EXISTS of external tables, views and models: `ObjectKind (files cols parts named | view | model | schema)`, `ScopeObject {name, kind, there}`, `Scope.object?`, `latest`, `Scope.present`, `Scope.makeFault?`, `Scope.make`, `Scope.dropObject`, `Scope.modelNames`, `Scope.goneModels`. It is used by the translation, `modelFault?` and the refusals alike. A statement that the statements before it make fail is refused, so a run that must fail is never counted as normal. The proof is the new file GoogleSql/Tree/Script/Objects.lean: `created`, `dropped`, `effect?` state what BigQuery does apart from the record; main theorem `object_followed`. A name no statement spoke of is unknown; the note of the statement asks to confirm that it succeeds.
3. **Rows of files are not rows of a stored table** (permanently; BigQuery was not observed on this). `fromFiles`, `Row.Held` in GoogleSql/Core/Stored.lean; `InputRow.stored/modes` in Verify.lean hold the storage rules and REQUIRED only where the input is not of files. `InputRow.of_files`: only the types are assumed. The name of the input is now `<table>@@files` (was `@files`): the label of a reading is `t@node`, so a node named `files` could collide with the old marker.
4. **Partition columns**: with WITH PARTITION COLUMNS a declaration of `<table>@@files` by the project is demanded, its columns must be a permutation of the written ones, and its order holds (`Translate.filesColumns declared n written parts`). Ground: the place of the columns is not documented (observation 4).
5. **Order of making and using a model** is exit 4 (outside the range), not 3 (defective input): `modelFault?` moved from `declaredFault?` to `crossFault?`.
6. The search for makers over the whole project exists once: Adapter/Makers.lean, Translate/Told.lean (`makers_told`, `step_told`). Do not write a second one. `RawNode.mayShow` lets an operation whose text contains the word "view" count as one that may make a view.

## Left, in order
1. 58b77af7 green (all targets, audit).
2. 7a761450: compile module by module: GoogleSql/Core/Stored, Check, Several, Established; Tree/Script/Read, Passed, Notes, Inside, Objects; Translate/Interface, Step, Scripts, Asked, Refusal, Delivered, StepSound, Files; Verify, Verify/Lifted, Render, ReportJa, ReportParts; Assess/Diagnosis, Run; Words/Parts/Ops; Traceability, TrustBoundary. Known guesses: in StepSound.lean `run_assembled` the term that takes `modelFault? p.done = none` out of `crossFault? = none` (the `|>` chain) and the projections `.1.2.1`; `step_models` in Files.lean takes `⟨-, -, hm⟩` and should also say that the model used is not among `gone`; the autoparam `(hf : fromFiles t.table = false := by decide)` of `InputRow.notNull` and `inside_notNull` (does `decide` evaluate on string literals? testdata/shop/keys Rows.lean uses `h.notNull (i := 1) (by decide)`); every proof in Objects.lean; `note_toConfirm` in Notes.lean with the new parameters of `filesNote`, `modelNote`.
3. Words for the new definitions in Words/Parts/Ops.lean (ObjectKind and its constructors, ScopeObject fields, `Scope.object?`, `present`, `makeFault?`, `make`, `goneModels`, `created`, `dropped`, `effect?`, `Knows`, `fromFiles`, `marksFiles`, `Row.Held`, `filesAsks`, `inputLead`, `besideOwn`). `reading_names` allow no space and none of は が を に と で ない ならば または かつ すべて 存在 次の 以下; a template names a parameter once.
4. Cite `object_followed` (and the option theorem) under a condition of Traceability.lean that says: a run which the statements themselves make fail is never counted as normal.
5. docs/translate-guide.md: options refused/accepted for external tables, declaration for partition columns, `@@files`, CREATE VIEW in an operation, dropped models.
6. Decide and settle: DROP TABLE without IF EXISTS on the name of a view that was dropped; dataset names written `d` and `p.d` are compared by `mayName`.
7. Product build, samples (below), full build, audit, hand back.
Not now (later steps of this branch, keep them listed as unfinished): external table or view beside other statements in one operation (split the node); a proof instead of the trust text that `CoreNode.models` lists every model the statements make (TrustBoundary.lean); a diagnosis of its own for a declared source that is really a model; an established `verify` with a trained and with a remote model under a contract; metadata import and other formats for external tables; entity types CAPACITY, RESERVATION, ASSIGNMENT.

## Review findings (of 1a5a7366), in full. "Repaired" means: written in 7a761450, neither compiled nor run
Critical
- **C1** `require_hive_partition_filter` was in the list of accepted options and appeared nowhere in the answer. Sample x_hive2 ended with 0. With TRUE, BigQuery refuses every read without a filter on the partition column, so normal execution could be proved of a run that always fails. For tables the same demand is refused or listed (`demandsFilter`). Repaired: refused unless the constant FALSE (`filesFaults`).
- **C2** Two CREATE statements for one external table: the later definition always won. Sample x_swap: CREATE OR REPLACE (a, b), then CREATE IF NOT EXISTS (b, a). The second does nothing in BigQuery; the model had (b, a), and so had `SELECT *` of the target: exchanged columns of one type, which REQ-50 is to catch. Same with x_two ((a), then IF NOT EXISTS (a, b)): `SELECT b` always fails and was accepted. A plain CREATE after a creation always fails, too. Repaired: `Scope.make`, `makeFault?`.
- **C3** DROP MODEL took the name out of the record, so `modelNames` and `modelFault?` did not see it. m_makedrop (one operation makes and drops, the target uses): every run fails, ended with 0. m_drop (o.a makes, o.c after it drops, target waits for both and uses): same. m_usedrop (make, use, drop in one operation): harmless in this order, but the refusal "in the same node" was evaded, so a use before the creation was accepted as well. Repaired: `there := false`, `Done.gone`, `modelFault?`.
Major
- **M1** `InputRow.stored` gave the rows of files the storage rules of tables: no NULL array, no NULL element, no FLOAT64 -0.0. An external table stores nothing. Sample x_arr. The premise text told the reader that of a table nothing has to be looked at. A NULL element makes a CREATE TABLE AS SELECT that reads it fail. Repaired as in decision 3.
- **M2** Two texts had become false: the REQ-08 condition "検証が成立したなら、証明目標が置いた外部入力テーブルの宣言は…" with its summary "だれも書いていない前提が使われることは無い", and the trust statement "every input table of the translation has to be the one declaration of that table". `verified_schemas` and `deliverable_of_step` have a second case: the files of an external table, columns from the SQL. Repaired: the exception is named in title, summary and trust text. The condition must not be narrowed otherwise; split it if that is clearer.
- **M3** A maker the user of the model does not wait for was found only inside the closure (`modelFault?` ranges over `done`). m_undecl (maker not declared): ended with 0, the maker stood only among the nodes not analysed. m_after, m_view (maker after the user, also through a view): called in range. Repaired by the merge of d20-sound with CREATE/ALTER MODEL and views of operations entered in its list; check that external tables made by an operation the reader does not wait for are found, too (undeclared read of one is refused already: x_undecl).
- **M4** m_two: two ordered operations that both CREATE OR REPLACE a model ended with 3 "unusable input". BigQuery runs this; it is outside the range: 4. Same for the undeclared dependency and for "in the same node"; assess counted them as defective input. Repaired: decision 5.
Minor
- **m1** `modelNote` did not say for IF NOT EXISTS that an old model stays (sample m_ine). Repaired: parameter `kept`.
- **m2** assess said of a node that makes only an index, or drops its external table, "the columns of ... are not known, because that node could not be analysed" (i_read, x_drop). The node was analysed and leaves no table. Repaired in Assess/Diagnosis.lean: `.matter .statement` with that sentence.
- **m3** `max_staleness` was in the list although INTERVAL is not read as a constant, so it was always refused (x_stale) and the reason did not say to leave it out. Repaired: `max_staleness` and `metadata_cache_mode` are refused with the reason and the way out.
- **m4** `max_bad_records`, `ignore_unknown_values` accepted (x_bad) without saying that rows or values can be missing. Repaired: role `drops`, named in `filesNote`.
- **m5** `hive_partition_uri_prefix` without WITH PARTITION COLUMNS was accepted (x_hive); BigQuery refuses the CREATE (observation 3). Repaired: refused.
- **m6** The premise "The table ...@files of the environment" spoke of a table nobody can look up. Repaired: `inputLead`, `filesAsks` speak of the files.
- **m7** INSERT or ALTER TABLE after CREATE EXTERNAL TABLE in one operation is refused (right) but as "Table not found" under a wrong feature (x_ins, x_alter). Repaired: `rejectedItem` gets the objects and names them (`besideOwn`).
- **m8** CREATE/DROP MODEL need project.dataset.name; the message says so. Nothing to do.
- **m9** `Origin.isView` / `Origin.isRead` say nothing of operations. Repaired: their texts point to `step_files`, `step_shown`.

## BigQuery observations (once each, on public sample files; finite, no proof)
1. CREATE OR REPLACE EXTERNAL TABLE f (name, abbr), then CREATE EXTERNAL TABLE IF NOT EXISTS f (abbr, name): the table keeps (name, abbr). A plain CREATE EXTERNAL TABLE after the first fails: "Already Exists".
2. With require_hive_partition_filter=TRUE, `SELECT COUNT(*)` without a filter fails: "Cannot query over table ... without a filter over column(s) 'dt' that can be used for partition elimination".
3. hive_partition_uri_prefix without WITH PARTITION COLUMNS is refused at the CREATE: "hive_partition_uri_prefix needs to be used with WITH PARTITION COLUMNS".
4. WITH PARTITION COLUMNS without a column list, columns detected: INFORMATION_SCHEMA lists the partition column FIRST (dt, name, post_abbr). With a written column list: not observed.
5. NULL elements and NULL arrays in Parquet, -0.0 in files: not observed; the safe side of M1 stays.
6. (2026-12-28, one run, PARQUET sample files) `CREATE OR REPLACE EXTERNAL TABLE f (name STRING, post_abbr STRING) WITH PARTITION COLUMNS (dt DATE) OPTIONS (...)`: INFORMATION_SCHEMA.COLUMNS lists name, post_abbr, dt, and `SELECT *` gives them in this order. So with a written column list the partition column came LAST; without one (observation 4) it came first. This is one observation, no documented rule: decision 3.4 (ask for a declaration, its order holds) stays. Record it with the other observations.

## Samples (all invented; project id demo-shop)
Each is a Dataform compile result (JSON as in testdata/shop/artifacts/real/dataform, same keys). Write a small generator outside the repository; do not commit it. Declared source `raw.customers` (customer_id INT64). Target `m.good`, a table. Operation = name, queries, dependencies; "out" = hasOutput true.
```
A = OPTIONS (model_type='logistic_reg') AS SELECT 1 AS label
U = SELECT customer_id, score FROM ML.PREDICT(MODEL `demo-shop.ml.churn`, (SELECT customer_id FROM `demo-shop.raw.customers`))
M = CREATE OR REPLACE MODEL `demo-shop.ml.churn` A
X(cols, fmt, more) = CREATE OR REPLACE EXTERNAL TABLE `demo-shop.x.f` (cols) OPTIONS (format='fmt', uris=['gs://bucket/a/*'] more)
name        target SQL (its dependencies)            operations                                                   expected
x_hive2     SELECT a FROM x.f (x.f)                  x.f out: CREATE OR REPLACE EXTERNAL TABLE x.f (a INT64) WITH PARTITION COLUMNS (dt DATE)
                                                     OPTIONS (format='CSV', uris=[...], hive_partition_uri_prefix='gs://bucket/a', require_hive_partition_filter=TRUE)   4
x_swap      SELECT * FROM x.f (x.f)                  x.f out: X(a INT64, b INT64); CREATE EXTERNAL TABLE IF NOT EXISTS x.f (b INT64, a INT64) OPTIONS (...)     0 with columns a, b
m_makedrop  U (raw.customers, o.a)                   o.a: M; DROP MODEL ml.churn                                  4
m_drop      U (raw.customers, o.a, o.c)              o.a: M;  o.c after o.a: DROP MODEL ml.churn                  4
m_usedrop   SELECT customer_id FROM o.a (o.a)        o.a out: M; CREATE OR REPLACE TABLE o.a AS U; DROP MODEL ml.churn   4
m_undecl    U (raw.customers)                        o.a: M                                                      4, or 0 with the maker named as an outside premise, as step_told has it
m_decl      U (raw.customers, o.a)                   o.a: M                                                      0 with the contract
m_two       U (raw.customers, o.a, o.c)              o.a: M;  o.c after o.a: M                                   4
m_ine       U (raw.customers, o.a)                   o.a: CREATE MODEL IF NOT EXISTS ml.churn A                  0; the note says an old model may stay
m_after     U (raw.customers)                        o.a after m.good: M                                         not in range
m_view      SELECT customer_id, score FROM m.v (m.v), m.v a view with U   o.a after m.v: M                       not in range
x_two       SELECT a, b FROM x.f (x.f)               x.f out: X(a INT64); CREATE EXTERNAL TABLE IF NOT EXISTS x.f (a INT64, b STRING) OPTIONS (...)   b not found, not 0
x_hive      SELECT * FROM x.f (x.f)                  x.f out: X(a INT64) with hive_partition_uri_prefix only     4
x_stale     SELECT a FROM x.f (x.f)                  x.f out: PARQUET, max_staleness=INTERVAL 1 DAY, metadata_cache_mode='AUTOMATIC'   4
x_bad       same                                     CSV, max_bad_records=100, ignore_unknown_values=TRUE         0; note names both
x_arr       SELECT a, f FROM x.f (x.f)               x.f out: X(a ARRAY<INT64>, f FLOAT64; PARQUET)               see M1: no storage rule assumed
x_ins       SELECT a FROM x.f (x.f)                  X(a INT64); INSERT INTO x.f (a) VALUES (1)                   4 with a reason that names the external table
x_alter     same                                     X(a INT64); ALTER TABLE x.f ADD COLUMN b STRING              4, same
x_drop      same                                     X(a INT64); DROP EXTERNAL TABLE x.f                          assess: leaves no table
i_read      SELECT customer_id FROM i.idx (i.idx)    i.idx out: CREATE SEARCH INDEX my_i ON raw.customers(ALL COLUMNS)   assess: leaves no table
x_undecl    SELECT a FROM x.f ()                     x.f out: X(a INT64)                                          refused
x_ok        SELECT a FROM x.f (x.f)                  x.f out: X(a INT64)                                          0
v_op        SELECT customer_id FROM v.w (v.w)        v.w out: CREATE OR REPLACE VIEW v.w AS SELECT customer_id FROM raw.customers   0 (new since 40916597, never run)
v_drop      same                                     the same, then DROP VIEW v.w                                 not 0
hive_decl   SELECT * FROM x.f (x.f)                  x_hive2 without the filter option; with and without a declaration of `x.f@@files` (dt first)   0 with the declared order / 4
```
Six must be run on `translate`: x_hive2, x_swap, m_makedrop, m_drop, m_usedrop, m_undecl; the others on `translate` or `assess`. The expected column is a judgement to check, not a definition; say where an answer differs and why. Then one `verify` ending with 0 on an operation that makes an external table (invented project, small proof), as was done before the repairs.

## Must not be changed
- No proposition, condition, guarantee or refusal weakened in silence: list each change (name, old, new, reason). No sorry, admit, axiom, native_decide, unsafe, partial. What Flowtract does is proved on the real path (`Translate.step`, `Verify.outcome`), not moved to the trust statements. A temporary refusal keeps its requirement and is reported as unfinished.
- CLAUDE.md, docs/completion-plan.md, docs/approvals.md, repository settings, tags; no force push; no push to main. No connection to BigQuery. No permanent test of what is proved.
- In shared files (Traceability, TrustBoundary, Verify/ReportJa, Translate/Step, Translate/Document, Flowtract.lean, docs) as few lines as possible. Do not regenerate fixtures' generated files, Help/Table.json, saved results or the viewer module; say that they need it.
- This branch is merged after d20-sound.

## Done means
`cd formal && lake build Flowtract.Traceability.Open Flowtract flowtract-model flowtract-read flowtract-translate flowtract-verify` exits 0; `bash formal/scripts/verify.sh commit` exits 0; samples run on a product built with the analyzer bundle (analyzer/README.md; the module comes from the cache of analyzer-module.yml or a build), each with exit code and what the answer says. If the bundle cannot be had, say so and leave the runs open. Report per finding (C1–C3, M1–M4, m1–m9): what was done, how it was seen; theorems added, changed, weakened; what is refused or unfinished; last commit.
Theorems whose statements changed on this branch, for that report: `step_inputs_declared`, `established_inputs`, `verified_schemas`, `run_facts`, `step_inputs_read` (case of files); `Finished.fits`, `step_kept_checked`; `Origin.isView`, `Origin.isRead`, `Origin.outer`, `Origin.shown`; `step_files`, `step_shown`, `step_models`, `modelFault_none`, `run_assembled`; `makers_cover`, `changes_named`; `Decls.Fits`; `InputRow.notNull`, `inside_notNull`, `required_named` (hypothesis: input is not of files).

## Not run
A build of 7a761450; a complete build and audit of 58b77af7; the audit of 40916597; forbidden-token check and audit self-test on the merged tree; check_translate.py, check_assess.py, check_verify.py and the other check scripts; the quality check of readings; any sample after the repairs; any product run with a view in an operation.
