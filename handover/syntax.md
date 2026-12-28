# Handover: names and constants checked from the official syntax tree (branch `wip/d20-syntax`)

## Goal
Whether a name was written in the right letter case, and whether a constant hides a conversion (above all a named time zone), is judged from the syntax tree the pinned GoogleSQL parser gives, not from a scan of the text by Flowtract. An independent review of commit 8622dc17 found no critical item, three major and eight minor ones. This branch corrects them. What is left is building, checking and fixing what the build shows; the design is settled.

## Rules that matter here
CLAUDE.md of the repository. Soundness first; nothing silently weakened: each changed statement is listed with old, new, reason. No sorry, admit, new axiom, native_decide, `unsafe`, `partial` in the specification. No logic of Flowtract moved into the trust boundary. No permanent tests of what is proved. Do not change: CLAUDE.md, docs/completion-plan.md, docs/approvals.md, fixtures, saved results, the help table, the viewer module (say which need regenerating). Japanese docstrings (`意味:`/`題名:`/`変数:`), English code and comments. Commit every state that builds; last line `Co-Authored-By: Claude Opus 5.6 <noreply@anthropic.com>`.
Lean 4.36: unused simp arguments are errors; reading names (`reading_names`) contain no space and none of は が を に と で ない ならば または かつ すべて 存在 次の 以下.

## State
- Commit c3221d12: merge of 31384fc0 (on main) and all corrections. NOT known to build as a whole. Built with it: `flowtract-translate`, `Flowtract.Translate.Step`, `Flowtract.Translate.Scripts`, `Flowtract.Words.Parts.Marks` (1379 jobs, no error).
- Not built: `Flowtract` (whole), `Flowtract.Traceability.Open`, `flowtract-model`, `flowtract-read`, `flowtract-verify`. Expect small errors in Traceability (names of statements, readings) and missing words in `Words/Parts/Marks.lean` (perhaps for request_text, statement_text, placedBodies_same, joined_from, checkBundle_kinds: calls, meaningId, syntaxId, withBodies, widened, afterTag?).
- main has moved on to c3907e52; a trial merge showed no conflict.

## Review findings in full, and what was done
M1. `otherKinds`, the list of node kinds with "nothing to read", was a judgement by hand and its text was false: of its 551 kinds 72 have a path field (among them table names: AlterStatementBase.path, DropStatement.name, CloneDataStatement.target_path, CreateViewStatementBase.name, ForeignKeyReference.table_name, GraphTableQuery.graph_reference; functions and models: FunctionDeclaration.name, CallStatement.procedure_name, ModelClause.model_path), 16 a type field (VariableDeclaration.type, FunctionParameter.type, CreateFunctionStatement.return_type, ColumnDefinition.schema, SelectAs.type_name), 13 a string or literal. It must not stay in the trust boundary. Required: compute from the pinned descriptor, for every such kind, all fields of string, path, identifier, type or literal content; each pair needs an entry with a stated reason; a pair without an entry makes the kind unknown, that is refused; checked at build time by the kernel against the descriptor the pin names; one wording in Marks.lean, TrustBoundary, Traceability; where a pair can hold a name, constant or type that matters, read it instead of giving a reason.
  Done: `GoogleSql/Analyzer/SyntaxKinds.lean` (`Descriptors.syntaxKinds` computes kinds and fields, `pinnedKinds` is the expected value); `Tree/Marks.lean` (`FieldUse`, `settledFields`, `fieldUse`, `contentFields?`, `nodeKind`, `content_settled`); a kernel `example` checks table against `pinnedKinds`. Types of DECLARE, parameters, RETURNS, column schemas are read (`typedOnly`, `carrierKinds`).
  Deviation, to be reported: the bytes of the descriptor set are not in the repository, so the kernel cannot check `pinnedKinds` against them at build time. Instead `Translate.checkBundle` compares `ds.syntaxKinds` with `pinnedKinds` in every run and ends with 5 on a difference; proved as `checkBundle_kinds`.
M2. That the question about the meaning and the one about the syntax carry the same text was no theorem; `calls`/`joined` had none; an analysis without its syntax answer was passed on.
  Done: `encodeAnalysis` takes the text out of the finished message (`encodeAnalysis_ok`); `request_text`, `statement_text`, `placedBodies_same`, `asked_statement` (appended function bodies); identifiers `meaning:`/`syntax:`; `joined` makes a failure of an analysis without syntax (`joined_from`). The two check scripts know the new identifiers.
M3. "Rightly written names and constants are not refused" was partly circular (`NamesWritten`, `FoundByName`, `CallStands` used the check's own extraction); the constants use the check's lexer without saying so; limits did not name adjacent strings, backslash names, FORMAT, AT TIME ZONE. A part that stays unproved is split off as a condition without proposition, with reason and way to confirm; the title is never narrowed.
  Done: `TableSpot`, `LikeSpot`, `CallSpot`, `NameStands` speak of nodes of the syntax tree; `tables_found`, `likes_found`, `calls_found` say the check finds exactly those; `names_complete`, `tables_complete` restated on them, `FoundByName` gone; head of `Tree/Written.lean` names the shared lexer; new condition without proposition in Traceability for adjacent strings, backslash names, FORMAT, AT TIME ZONE.
m1. The limit of 512 levels also hit the deeper parse tree: 85 nested derived tables and 260 nested casts, accepted in v0.1.0-dev.6, ended with 4. Nothing accepted before may be refused for this.
  Done: own bound `Analyzer.syntaxDepth` = 8192 with its reason in the docstring. Measured (finite): the module answered up to about 4,600 levels and traps above; decoding and collecting the marks went through 12,000 levels in a thread of 8 MB. Time grows with the square of the depth (4,600 levels 6.5 s, 12,000 levels 44 s): worth a look, soundness is not concerned. Open: the end-to-end exit codes for 85 and 260.
m2. Condition 1 claims refusal at unknown nodes but listed no theorem of it: `tables_ok`, `names_ok` now listed.
m3. `marks_all` said only "listed or of another kind": replaced by `nodes_all`, `unknown_all`, `content_settled`.
m4. Trust statement "a constant without a place was computed from a conversion the syntax tree shows": correct, no change asked.
m5. PermittedConstant.supplied, StructConstant, ValueAgrees quantify over the conversions that reach a literal instead of the whole statement; no theorem relied on the lost part. To be named in the report.
m6. `struct_folded_ok` was referred to by nothing: now by `read_struct_folded` (Tree/Read.lean), listed in Traceability.
m7. Conversion texts were read also where no constant lacks a place: `casts` is a `Thunk` now.
m8. `ALTER TABLE <own table in another letter case> SET OPTIONS` is passed over and accepted, as before; its success is an outside premise. No change asked.
Cost: `marks` is computed once from the syntax answer and only the marks (`SyntaxMarks`) are kept beside the answer (`marks_withSyntax`: they are the same). Processor time of flowtract-translate, one run each, to be completed by the third column:
| input | dev.6 | 8622dc17 | now |
| 20 UNION ALL branches, 150 columns `CASE WHEN x.a > i THEN x.a + 1 ELSE COALESCE(x.a, i) END AS ci` | 4.6 s 332 MB | 8.1 s 405 MB | |
| the same with `CAST('1' AS INT64)` for `x.a + 1` | 3.8 s 279 MB | 8.3 s 349 MB | |
| 200 UNION ALL branches, 15 columns `ABS(a+i) AS ci` | 1.4 s 184 MB | 4.2 s 217 MB | |
| 400 such branches | 3.6 s 308 MB | 7.8 s 378 MB | |

## Left, in order
1. Merge main (c3907e52 or later). Build `Flowtract.Traceability.Open Flowtract flowtract-model flowtract-read flowtract-translate flowtract-verify`; fix; commit.
2. `bash formal/scripts/verify.sh commit`.
3. A command line: the shell is unchanged since v0.1.0-dev.6 apart from viewer assets, so `flowtract` of that release with the four Lean executables of this branch put beside it works for `assess`, `translate`, `verify`; the unchanged release is the base for comparisons. The check scripts need `flowtract-dev` built with the analyzer bundle.
4. Compare exit codes with dev.6: cases of testdata/shop/artifacts/TRANSLATE-CASES.md (`check_translate.py`, section `cases`) and `check_translate_corpus.py --only corpus` (list scripts/translate-corpus-cases.txt). A case accepted before and refused now for an unknown node: read or settle the field, never relax the check. Before the last corrections 44 cases with replaced SQL gave the same classes as dev.6.
5. Samples below; `verify` of `mart.valid_orders` (testdata/shop/dataform) must end with 0; the churn_scores example of testdata/shop/contracts too.
6. The four CPU samples (fill the table).
7. Commit, report in at most 25 lines with old and new of each changed statement (names_complete, tables_complete, NamesWritten, CallStands, marks_all, conversions_*, decode_paired, encodeAnalysis, joined, checkBundle), the deviation of M1, regenerations needed (semantics digest in saved results, goals of the fixtures if they carry it, help table, viewer module if an input changed), what was not run.

## Invented samples (table `demo-shop.raw.t` with a INT64, s STRING, d DATE, ts TIMESTAMP; `raw.u` alike)
Accepted: `FROM t`; `SELECT a FROM u WHERE EXISTS (FROM t)`; `SELECT a FROM demo-shop.raw.t`; ``SELECT a FROM `demo-shop`.`raw`.`t` ``; `WITH t AS (SELECT 1 AS a) SELECT t.a FROM t JOIN raw.t r ON r.a = t.a`; a trailing comment or `;`; `SELECT a, CAST('5' AS INT64) + 1 AS n FROM t`; script `CREATE TEMP TABLE w (a INT64, s STRING, d DATE); INSERT INTO w FROM t; CREATE OR REPLACE TABLE x AS TABLE w`; `CREATE OR REPLACE TABLE x LIKE t AS SELECT * FROM t`; `CREATE TEMP FUNCTION f(x ANY TYPE) AS (x + 1); CREATE OR REPLACE TABLE x AS SELECT f(a) AS a FROM t`.
Refused, name in another letter case: ``SELECT a FROM `demo-shop.raw.T` ``, ``FROM `demo-shop.raw.T` ``, the same in CREATE … AS.
Refused, Z = `'2045-01-01 00:00:00 Factory'` (each accepted with `+00` for ` Factory`): `WHERE ts > Z`; `ts IN (Z)`; `COALESCE(ts, Z)`; `UNNEST([TIMESTAMP Z])`; `(ts, a) = (Z, 1)`; `STRUCT<k TIMESTAMP, b INT64>(Z, 1).k`; `STRUCT(ts, a) IN (STRUCT(Z, 1))`; `RANGE<TIMESTAMP> '[2045-01-01 00:00:00 Factory, UNBOUNDED)'`; `ARRAY<TIMESTAMP>[Z][OFFSET(0)]`; `IF(a > 1, TIMESTAMP Z, NULL)`; `CAST(CAST(STRUCT(Z AS a, a AS b) AS STRUCT<a TIMESTAMP, b INT64>) AS STRUCT<a STRING, b INT64>).a`.
Accepted before and now, as a run-time cast of the written text: a zone in STRUCT columns of a UNION, in CONCAT, in `TIMESTAMP(x, zone)`, in a function with RETURNS TIMESTAMP. Accepted although a string beside it names a zone: `SELECT '2045-01 report Factory' AS n, STRUCT<k TIMESTAMP, b INT64>('2024-01-01 00:00:00+00', 1).k AS k FROM t`.
Depth: 85 nested `SELECT a FROM (…)`; 260 nested `CAST(… AS INT64)` around a column.

## Done means
Everything builds, the audit passes, no exit code differs from dev.6 except the names and constants accepted anew on purpose, the table is filled, the report is written. A wrong established verification that can be reproduced in v0.1.0-dev.6 is reported at once, before anything else.

## Not run on this commit
Whole build, audit, verify, check_translate.py, check_translate_corpus.py, check_verify.py, phase check, Linux or macOS, any sample. No BigQuery observation was needed or made for this work.
