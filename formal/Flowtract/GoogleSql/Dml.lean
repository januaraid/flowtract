import Flowtract.GoogleSql.Core.Equal
import Flowtract.Core.Outcome

/-!
# Flowtract.GoogleSql.Dml — semantics of the statements that write a table

A formal semantics of three GoogleSQL statements, stated the way SQL defines them and
**independently of the update model** of `Flowtract.Pipeline` (this file does not import
it; `Flowtract.GoogleSql.DmlEquiv` proves that the two agree):

* `CREATE OR REPLACE TABLE T AS <query>` — the table is replaced by the result of the
  query, whether or not it exists;
* `INSERT INTO T (…) SELECT … FROM (<query>)` — every row of the result is added to the
  existing rows; duplicates stay; nothing is compared;
* `MERGE T USING (<query>) S ON <condition> [WHEN MATCHED THEN UPDATE SET …]
  [WHEN NOT MATCHED THEN INSERT …]` — a join of the target and the source on the search
  condition under three-valued logic (only TRUE joins; FALSE and NULL do not). A target
  row with a partner is updated from that partner, a source row without a partner is
  inserted, a target row without a partner is left as it is. If an `UPDATE` clause is
  present and one target row has more than one partner, the statement fails
  (BigQuery: "UPDATE/MERGE must match at most one source row for each target row").

A statement is a **state transition on databases**: `Stmt.Sem sem st db O` — `O` is a
permitted outcome of the statement `st` on the database `db` (success with the database
after the statement, failure, divergence). `INSERT` and `MERGE` on a table that does not
exist fail. A failing statement changes nothing: the failure outcome carries no database.

The general semantics is parameterised: the search condition is any three-valued function
of a target row and a source row, the `UPDATE` and `INSERT` clauses are any row functions.
The forms that Dataform and dbt-bigquery send are instances (`keyMerge`, `insertOnly`,
`sourceColumns`): the condition is the conjunction of `T.k = S.k` over the key columns,
`UPDATE SET` assigns every listed column from the source row, `INSERT` inserts the listed
columns of the source row.

## The statements this was written from

Observed in the investigation E1.5 (`docs/execution-sql-investigation.md` chapter 3,
evidence in `research/execution-sql/`, Dataform CLI 3.2.1 and dbt-core 1.12.8 with
dbt-bigquery 1.12.5), for the settings the reading accepts:

* creation and full refresh — Dataform: ``create or replace table `T` as <query>``;
  dbt: ``create or replace table `T` OPTIONS() as ( <query> )``;
* append — Dataform: ``insert into `T` (`k`,`v`,`w`) select `k`,`v`,`w` from (<query>) as
  insertions``; dbt: ``merge into `T` as DBT_INTERNAL_DEST using (<query>) as
  DBT_INTERNAL_SOURCE on (FALSE) when not matched then insert (`k`,`v`,`w`) values
  (`k`,`v`,`w`)``;
* merge by key — Dataform: ``merge `T` DATAFORM_DEST using (<query>) DATAFORM_SOURCE on
  DATAFORM_DEST.k = DATAFORM_SOURCE.k when matched then update set `k` =
  DATAFORM_SOURCE.`k`, … when not matched then insert (`k`,`v`,`w`) values
  (`k`,`v`,`w`)``; dbt: the same shape with `on ( DBT_INTERNAL_SOURCE.k =
  DBT_INTERNAL_DEST.k )`.

The meaning given to `MERGE` and `INSERT` follows the BigQuery reference of the DML
statements (a `MERGE` "performs a JOIN between the target and the source"; the run-time
error for several source rows matching one target row is stated there for a matched clause
that performs an `UPDATE`).

## What is not covered — premises and trust boundaries

Nothing below is proved or checked here. Each item is either a premise that has to hold for
the formalised statement to be the statement really sent, or a part of the real statements
that this semantics does not describe.

1. **That the framework sends these statements at all.** The DML is in no compiled
   artifact. It is the outside premise `OutsidePremise.standardUpdate` of the report; macro
   bodies are not read.
2. **Columns are positions here, names in the real statements.** The real statements
   address columns by name (`insert (k,v,w) values (k,v,w)`, `update set k = S.k`,
   `select k,v,w from (<query>)`), and the list of names is the list of the columns of the
   **existing table**, not of the query. `sourceColumns w` takes the first `w` positions of
   the source row. The two agree only if the columns of the incremental query and the
   columns of the existing table have the same names in the same order. This is part of
   the expected-schema premise (`Pipeline.PreConforms` states the shape; the comparison of
   column names is not defined yet). Observed in E1.5: with a query whose columns are in
   another order the real statement writes the rows by name, which a positional reading
   does not reproduce.
3. **The number of columns.** If the query has more columns than the table, the real
   statement silently does not write them, as `sourceColumns` does; if it has fewer, the
   real statement is rejected, while `sourceColumns` fills in NULL. The equivalence
   theorems therefore take as explicit premises that every row of the table and every row
   of the query result has exactly the `w` columns of the statement.
4. **The comparison of the keys.** `eq3` is the `=` of the core (`Core.eqD`: BOOL, INT64, FLOAT64, STRING, DATE,
   TIMESTAMP) with NULL as SQL has it; a pair it does not compare (STRUCT, ARRAY, JSON, values
   of different types) is treated as not equal. Collation is not covered. A key column that a row does not have is treated as not equal; in SQL such a
   statement is rejected before it runs.
5. **Errors inside a clause.** The search condition and the row functions are total. A
   condition or an assignment that can raise a run-time error, the implicit coercion of the
   inserted values to the column types, a NULL written into a REQUIRED column, default
   values and generated columns are not described.
6. **Other clauses of `MERGE`.** `WHEN NOT MATCHED BY SOURCE`, `DELETE`, a clause with an
   additional condition (`WHEN MATCHED AND …`), several clauses of one kind, an `UPDATE` of
   some columns only by a different rule than "listed columns from the source row". The
   update methods that need them (`insert_overwrite`, `incremental_predicates`,
   `merge_update_columns`, …) are `UpdateMethod.other` and are refused.
7. **Statements around the statement.** Schema-change handling other than the default
   (Dataform: a script with `EXECUTE IMMEDIATE`; dbt: a temporary table created by a CTAS,
   `tables.patch`, a `MERGE … using (select * from <temporary table>)`, `tables.delete`),
   pre- and post-operations and hooks, `drop view|table if exists` or an API deletion when
   the target exists with the other kind, `create schema if not exists`. A database here has
   tables only; a view under the name of the target is not a state of this model.
8. **Options of the table.** `partition by`, `cluster by`, `OPTIONS(…)`, labels,
   descriptions. An empty `OPTIONS()` and the aliases are taken to have no effect.
9. **Atomicity and concurrency.** One statement is one transition: it is applied as a whole
   or not at all (BigQuery documents DML statements as atomic; observed for a failing
   `MERGE` and `INSERT`). Neither framework wraps several statements in a transaction;
   anything that runs concurrently or between two statements is outside this semantics.
10. **A target that does not exist.** That `INSERT` and `MERGE` fail then is BigQuery's
    behaviour for a statement that names a missing table; the frameworks never send these
    statements for a missing table, so it was not observed in E1.5.
11. **The engine.** That BigQuery behaves as this semantics says is a trust boundary
    (`TrustBoundary.EngineConformance`). A finite number of agreeing runs is not a proof.
-/

namespace Flowtract.GoogleSql.Dml

open Flowtract
open Flowtract.GoogleSql.Core (Database Table Row Value eqD)

/-! ## Writing a table -/

/-- 意味: データベース `db` のうち、名前 `n` のテーブルだけを内容 `t` にしたもの。テーブルが
無ければ作り、あれば内容を置き換える。ほかのテーブルは変えない。

例: `writeTable db "mart.sales" [行1, 行2]` では、`mart.sales` が 2 行のテーブルになる。 -/
def writeTable (db : Database) (n : String) (t : Table) : Database :=
  fun x => if x = n then some t else db x

/-- One execution of a statement that evaluates a source query and then writes the target
table. `run` are the permitted outcomes of the source query, `apply src o` the permitted
outcomes of applying its result `src` to the target (`o` a table: the content of the target
after the statement; failure: the statement is rejected at run time).

意味: 「ソースのクエリを評価し、その結果を対象のテーブルに書く」文 1 つの実行の結果。`run` は
ソースのクエリの許される結果、`apply src o` は、ソースの結果 `src` を対象に適用したときに
許される結果（テーブルなら文の後の対象の内容、失敗なら実行時エラー）。文が成功すれば、結果は
対象のテーブルだけを書き換えたデータベースである。ソースのクエリが失敗するか、適用が失敗
すれば、文は失敗し、データベースは変わらない（失敗の結果はデータベースを持たない）。

例: ソースのクエリが 1 行を返し、適用が「既にある 2 行に足す」なら、対象が 3 行になった
データベースでの成功。 -/
inductive Exec (run : Outcome Table → Prop) (apply : Table → Outcome Table → Prop)
    (db : Database) (n : String) : Outcome Database → Prop
  /-- 意味: ソースのクエリが成功し、適用も成功して、対象のテーブルが書き換わった。 -/
  | written {src t : Table} :
      run (.success src) → apply src (.success t) → Exec run apply db n (.success (writeTable db n t))
  /-- 意味: ソースのクエリは成功したが、適用が実行時エラーになった。 -/
  | rejected {src : Table} : run (.success src) → apply src .failure → Exec run apply db n .failure
  /-- 意味: ソースのクエリが失敗した。 -/
  | sourceFails : run .failure → Exec run apply db n .failure
  /-- 意味: ソースのクエリが終わらない。 -/
  | sourceDiverges : run .divergence → Exec run apply db n .divergence

/-! ## INSERT … SELECT -/

/-- The content of the target after `INSERT INTO T (…) SELECT …`: the existing rows and one
row per row of the source, as a bag. Always succeeds.

意味: `INSERT … SELECT` を適用した結果。既にある行 `tgt` に、ソースの行それぞれから作った行
（`row`: SELECT の式の並び）をすべて足したもの（順序は問わない）。同じ行が既にあっても、
ソースの中に同じ行が複数あっても、そのまま足す。必ず成功する。

例: `tgt` が 2 行、`src` が 1 行なら、その 3 行のテーブルでの成功。 -/
def InsertApplied (row : Row → Row) (tgt src : Table) (o : Outcome Table) : Prop :=
  ∃ t, o = .success t ∧ List.Perm (tgt ++ src.map row) t

/-! ## MERGE -/

/-- The clauses of a `MERGE` statement of the form
`ON <on> [WHEN MATCHED THEN UPDATE SET …] [WHEN NOT MATCHED [BY TARGET] THEN INSERT …]`.

意味: MERGE 文の句。結合の条件（ON）、一致した行を更新する句（WHEN MATCHED THEN UPDATE）、
一致しなかったソースの行を挿入する句（WHEN NOT MATCHED THEN INSERT）からなる。後の 2 つは
書かれていないことがある。`WHEN NOT MATCHED BY SOURCE`、`DELETE`、追加の条件つきの句は
表せない。

例: `ON T.k = S.k WHEN MATCHED THEN UPDATE SET … WHEN NOT MATCHED THEN INSERT …`。 -/
structure MergeClauses where
  /-- 意味: 結合の条件。対象の行 `t` とソースの行 `s` について、TRUE・FALSE・NULL のどれかに
  なる（三値論理）。TRUE のときだけ、2 つの行は一致する。例: `T.k = S.k`。 -/
  on : Row → Row → Option Bool
  /-- 意味: `WHEN MATCHED THEN UPDATE SET …`。一致した対象の行 `t` とソースの行 `s` から、
  更新後の行を作る。句が無ければ「なし」（一致した行は変えない）。例: すべての列をソースの行の
  値にする。 -/
  whenMatched : Option (Row → Row → Row)
  /-- 意味: `WHEN NOT MATCHED [BY TARGET] THEN INSERT …`。どの対象の行とも一致しなかった
  ソースの行 `s` から、挿入する行を作る。句が無ければ「なし」（挿入しない）。例: ソースの行を
  そのまま挿入する。 -/
  whenNotMatched : Option (Row → Row)

/-- 意味: 対象の行 `t` とソースの行 `s` が、結合の条件 `on` で一致するかどうか。条件が TRUE の
ときだけ true。FALSE と NULL は一致しない。

例: `T.k = S.k` で、`t` の `k` が 2、`s` の `k` が 2 なら true。どちらかが NULL なら false。 -/
def Matched (on : Row → Row → Option Bool) (t s : Row) : Bool := on t s == some true

/-- The inner join of the target and the source on the search condition.

意味: 対象とソースの、結合の条件による結合。一致する（対象の行、ソースの行）の組すべて。

例: 対象が注文 1・2、ソースが注文 2・3、条件がキーの等値なら、（注文 2、注文 2）の 1 組。 -/
def matchedPairs (on : Row → Row → Option Bool) (tgt src : Table) : List (Row × Row) :=
  tgt.flatMap fun t => (src.filter (Matched on t)).map fun s => (t, s)

/-- 意味: 対象の行のうち、どのソースの行とも一致しないもの（NOT MATCHED BY SOURCE）。この形の
MERGE は、これらの行を変えない。

例: 対象が注文 1・2、ソースが注文 2・3 なら、注文 1 の行。 -/
def notMatchedBySource (on : Row → Row → Option Bool) (tgt src : Table) : Table :=
  tgt.filter fun t => !src.any (Matched on t)

/-- 意味: ソースの行のうち、どの対象の行とも一致しないもの（NOT MATCHED BY TARGET）。同じ行が
ソースに複数あれば、複数のまま含む。

例: 対象が注文 1・2、ソースが注文 2・3 なら、注文 3 の行。 -/
def notMatchedByTarget (on : Row → Row → Option Bool) (tgt src : Table) : Table :=
  src.filter fun s => !tgt.any fun t => Matched on t s

/-- 意味: 対象の行のどれか 1 つに、ソースの行が 2 行以上一致するかどうか。

例: 対象に注文 2 の行があり、ソースに注文 2 の行が 2 行あれば true。 -/
def multipleMatch (on : Row → Row → Option Bool) (tgt src : Table) : Bool :=
  tgt.any fun t => decide (1 < (src.filter (Matched on t)).length)

/-- 意味: MERGE が実行時エラーになる場合かどうか。更新する句（WHEN MATCHED THEN UPDATE）が
あり、対象の 1 行にソースの 2 行以上が一致するとき true。更新する句が無ければ、一致が何行
あってもエラーにならない。

例: `ON FALSE` で挿入だけを行う MERGE は、決して true にならない。 -/
def MergeClauses.fails (c : MergeClauses) (tgt src : Table) : Bool :=
  c.whenMatched.isSome && multipleMatch c.on tgt src

/-- 意味: MERGE が成功するときの、文の後の対象の行。3 つの部分からなる。(1) どのソースの行とも
一致しない対象の行は、そのまま。(2) 一致した（対象の行、ソースの行）の組ごとに、更新する句が
作る行（更新する句が無ければ、対象の行はすべてそのまま）。(3) どの対象の行とも一致しない
ソースの行ごとに、挿入する句が作る行（挿入する句が無ければ、何も足さない）。

例: 対象が注文 1・2、ソースが注文 2（新しい内容）・3、条件がキーの等値、更新・挿入ともソースの
行をそのまま使うなら、注文 1、注文 2（新しい内容）、注文 3。 -/
def MergeClauses.rows (c : MergeClauses) (tgt src : Table) : Table :=
  (match c.whenMatched with
    | none => tgt
    | some upd =>
      notMatchedBySource c.on tgt src ++ (matchedPairs c.on tgt src).map fun p => upd p.1 p.2) ++
  (match c.whenNotMatched with
    | none => []
    | some ins => (notMatchedByTarget c.on tgt src).map ins)

/-- The permitted outcomes of applying the clauses of a `MERGE` to the target rows `tgt`
and the source rows `src`.

意味: MERGE の句を、対象の行 `tgt` とソースの行 `src` に適用したときに許される結果。更新する
句があり、対象の 1 行にソースの 2 行以上が一致すれば、失敗だけが許される。そうでなければ
成功で、文の後の対象は `MergeClauses.rows` の行（順序は問わない）。

例: 対象が注文 1・2、ソースが注文 2 の行 2 つなら、失敗。 -/
def MergeClauses.Applied (c : MergeClauses) (tgt src : Table) (o : Outcome Table) : Prop :=
  if c.fails tgt src then o = .failure
  else ∃ t, o = .success t ∧ List.Perm (c.rows tgt src) t

/-! ## Statements -/

/-- A statement that writes one table. `α` is the type of queries.

意味: テーブル 1 つを書く文。`α` はクエリの型。

例: `MERGE mart.sales USING (SELECT …) ON … WHEN MATCHED THEN UPDATE … WHEN NOT MATCHED THEN
INSERT …`。 -/
inductive Stmt (α : Type) where
  /-- `CREATE OR REPLACE TABLE target AS query`.

  意味: テーブルを、クエリの結果で作る、または置き換える文。テーブルが既にあるかどうかに
  依らない。例: `CREATE OR REPLACE TABLE mart.sales AS SELECT … FROM stg.orders`。 -/
  | createOrReplaceTableAs (target : String) (query : α)
  /-- `INSERT INTO target (…) SELECT row FROM (query)`.

  意味: クエリの結果の行ごとに 1 行を、既にあるテーブルに足す文。`row` は、クエリの結果の行から
  挿入する行を作る SELECT の式の並び。例: `INSERT INTO mart.sales (id, amount) SELECT id,
  amount FROM (SELECT … FROM stg.orders)`。 -/
  | insertSelect (target : String) (query : α) (row : Row → Row)
  /-- `MERGE target USING (source) ON … WHEN …`.

  意味: 既にあるテーブルを、ソースのクエリの結果と結合し、句に従って更新・挿入する文。
  例: `MERGE mart.sales T USING (SELECT …) S ON T.id = S.id WHEN MATCHED THEN UPDATE SET …
  WHEN NOT MATCHED THEN INSERT …`。 -/
  | merge (target : String) (source : α) (clauses : MergeClauses)

/-- 意味: 文が書くテーブルの名前。

例: `MERGE mart.sales USING …` では `mart.sales`。 -/
def Stmt.target {α : Type} : Stmt α → String
  | .createOrReplaceTableAs n _ => n
  | .insertSelect n _ _ => n
  | .merge n _ _ => n

/-- The meaning of a statement: a transition from the database before the statement to the
permitted outcomes. The query of the statement is evaluated on the database before the
statement (it may read the target).

意味: 文の意味。文の前のデータベース `db` に対して、許される結果（文の後のデータベースでの
成功、失敗、終わらない）を定める。文の中のクエリは、文の前のデータベースで評価する（対象の
テーブルの、文の前の内容を読める）。

* `CREATE OR REPLACE TABLE … AS`: クエリが成功すれば、対象のテーブルはその結果そのものになる。
  対象が既にあっても無くても同じ。
* `INSERT … SELECT`: 対象のテーブルが無ければ失敗。あれば、`InsertApplied` のとおり。
* `MERGE`: 対象のテーブルが無ければ失敗。あれば、`MergeClauses.Applied` のとおり。

どの文でも、クエリが失敗すれば文は失敗し、クエリが終わらなければ文も終わらない。成功した文が
変えるのは、対象のテーブルだけである（`Stmt.sem_frame`）。

例: `mart.sales` に 2 行あるデータベースで、結果が 1 行の `INSERT … SELECT` は、`mart.sales` が
3 行になったデータベースで成功する。`mart.sales` が無いデータベースでは失敗する。 -/
def Stmt.Sem {α : Type} (sem : α → Semantics Database Table) : Stmt α → Semantics Database Database
  | .createOrReplaceTableAs n q => fun db O =>
    Exec (sem q db) (fun src o => o = .success src) db n O
  | .insertSelect n q row => fun db O =>
    match db n with
    | none => O = .failure
    | some tgt => Exec (sem q db) (InsertApplied row tgt) db n O
  | .merge n q c => fun db O =>
    match db n with
    | none => O = .failure
    | some tgt => Exec (sem q db) (c.Applied tgt) db n O

/-! ## The forms the frameworks send -/

/-- 意味: 三値論理の AND。どちらかが FALSE なら FALSE、どちらも TRUE なら TRUE、ほかは NULL。 -/
def and3 : Option Bool → Option Bool → Option Bool
  | some false, _ => some false
  | _, some false => some false
  | some true, some true => some true
  | _, _ => none

/-- SQL equality of two values under three-valued logic.

意味: 2 つの値の、SQL の `=` による比較。どちらかが NULL なら NULL、どちらも NULL でなければ、
等しいとき TRUE、等しくないとき FALSE。`=` で比べない型の組は NULL とする。

例: `2 = 2` は TRUE、`2 = 3` は FALSE、`NULL = 2` も `NULL = NULL` も NULL。 -/
def eq3 : Value → Value → Option Bool
  | some a, some b => eqD a b
  | _, _ => none

/-- 意味: 対象の行 `t` の列 `k` とソースの行 `s` の列 `k` の比較 `T.k = S.k`。どちらかの行に
その列が無ければ NULL とする（SQL では、そのような文は実行の前に退けられる）。

例: 列 0 が `t` で 2、`s` で 2 なら TRUE。 -/
def columnEq (k : Nat) (t s : Row) : Option Bool :=
  match t[k]?, s[k]? with
  | some a, some b => eq3 a b
  | _, _ => none

/-- The search condition `T.k₁ = S.k₁ AND … AND T.kₙ = S.kₙ` over the key columns.

意味: キーの列についての結合の条件 `T.k₁ = S.k₁ AND … AND T.kₙ = S.kₙ`（三値論理の AND）。
キーの列の並びが空なら TRUE。

例: キーが列 0 で、`t` の列 0 が 2、`s` の列 0 が NULL なら NULL（一致しない）。 -/
def keyOn (keys : List Nat) (t s : Row) : Option Bool :=
  keys.foldr (fun k acc => and3 (columnEq k t s) acc) (some true)

/-- The first `w` columns of the source row, in order: the row `(S.c₀, …, S.c_{w-1})`. A
column the source row does not have is NULL (the real statement is rejected instead).

意味: ソースの行 `s` の、先頭から `w` 個の列を順に並べた行 `(S.c₀, …, S.c_{w-1})`。文に書かれた
列の一覧（`w` 個）に対応する値である。ソースの行に `w` 個より多い列があれば、余りは書かれ
ない。足りない列は NULL とする（実際の文は、その場合、実行の前に退けられる）。

例: `w` が 2、`s` が（3、300）なら（3、300）。`s` が（3、300、7）でも（3、300）。 -/
def sourceColumns (w : Nat) (s : Row) : Row :=
  (List.range w).map fun j => (s[j]?).getD none

/-- `UPDATE SET c₀ = S.c₀, …, c_{w-1} = S.c_{w-1}`: the `w` listed columns of the target row
are assigned from the source row, further columns of the target row keep their values.

意味: `UPDATE SET c₀ = S.c₀, …, c_{w-1} = S.c_{w-1}` が作る行。対象の行 `t` の、文に書かれた
`w` 個の列をソースの行 `s` の値にし、それより後ろの列は `t` の値のまま残す。

例: `w` が 2、`t` が（2、200）、`s` が（2、250）なら（2、250）。 -/
def setColumns (w : Nat) (t s : Row) : Row :=
  sourceColumns w s ++ t.drop w

/-- The clauses of the merge by key that Dataform and dbt-bigquery send:
`ON T.k₁ = S.k₁ AND … WHEN MATCHED THEN UPDATE SET <all w columns from S>
WHEN NOT MATCHED THEN INSERT (<the w columns>) VALUES (<the w columns of S>)`.

意味: Dataform と dbt（BigQuery）が、キーつきの増分更新で送る MERGE の句。条件はキーの列の
等値、一致した行は文に書かれた `w` 個の列すべてをソースの行の値にし、一致しなかったソースの
行は、その `w` 個の列を挿入する。

例: キーが列 0、`w` が 2 なら、`ON T.c₀ = S.c₀ WHEN MATCHED THEN UPDATE SET c₀ = S.c₀, c₁ = S.c₁
WHEN NOT MATCHED THEN INSERT (c₀, c₁) VALUES (c₀, c₁)`。 -/
def keyMerge (keys : List Nat) (w : Nat) : MergeClauses :=
  ⟨keyOn keys, some (setColumns w), some (sourceColumns w)⟩

/-- The clauses of the insert-only merge that dbt-bigquery sends for an incremental model
without `unique_key`: `ON (FALSE) WHEN NOT MATCHED THEN INSERT (…) VALUES (…)`.

意味: dbt（BigQuery）が、キーの無い増分更新で送る MERGE の句。条件は定数の FALSE で、どの行も
一致しない。更新する句は無く、ソースの行はすべて、`row` が作る行として挿入される。

例: `ON (FALSE) WHEN NOT MATCHED THEN INSERT (c₀, c₁) VALUES (c₀, c₁)`。 -/
def insertOnly (row : Row → Row) : MergeClauses :=
  ⟨fun _ _ => some false, none, some row⟩

/-! ## Properties of the statements -/

/-- **成功した文が変えるのは、対象のテーブルだけである。** 文が成功したとき、対象のテーブルは
文の後に存在し、対象以外のテーブルは、文の前と同じである。

変数:
* `sem` — クエリの意味。例: GoogleSQL のクエリの意味
* `st` — 文。例: `mart.sales` への MERGE
* `db` — 文の前のデータベース。例: `mart.sales` に 2 行あるデータベース
* `db'` — 文の後のデータベース。例: `mart.sales` が 3 行になったデータベース
* `x` — 対象以外のテーブルの名前。例: `stg.orders` -/
theorem Stmt.sem_frame {α : Type} (sem : α → Semantics Database Table) (st : Stmt α)
    (db db' : Database) (h : st.Sem sem db (.success db')) :
    (∃ t, db' st.target = some t) ∧ ∀ x, x ≠ st.target → db' x = db x := by
  have key : ∀ (run : Outcome Table → Prop) (apply : Table → Outcome Table → Prop) (n : String),
      Exec run apply db n (.success db') →
        (∃ t, db' n = some t) ∧ ∀ x, x ≠ n → db' x = db x := by
    intro run apply n he
    cases he with
    | written _ _ => exact ⟨⟨_, by simp [writeTable]; rfl⟩, fun x hx => by simp [writeTable, hx]⟩
  cases st with
  | createOrReplaceTableAs n q => exact key _ _ n h
  | insertSelect n q row =>
    simp only [Stmt.Sem] at h
    split at h
    · cases h
    · exact key _ _ n h
  | merge n q c =>
    simp only [Stmt.Sem] at h
    split at h
    · cases h
    · exact key _ _ n h

/-- **`INSERT … SELECT` は、対象のテーブルが無ければ失敗する。** 許される結果は失敗だけで、
クエリは評価されない。

変数:
* `sem` — クエリの意味。例: GoogleSQL のクエリの意味
* `n` — 対象のテーブルの名前。例: `mart.sales`
* `q` — 文のクエリ。例: `SELECT … FROM stg.orders`
* `row` — 挿入する行を作る式の並び。例: 列をそのまま並べたもの
* `db` — 文の前のデータベース。例: `mart.sales` が無いデータベース
* `O` — 文の結果。例: 失敗 -/
theorem insertSelect_absent {α : Type} (sem : α → Semantics Database Table) (n : String) (q : α)
    (row : Row → Row) (db : Database) (hn : db n = none) (O : Outcome Database) :
    (Stmt.insertSelect n q row).Sem sem db O ↔ O = .failure := by
  simp [Stmt.Sem, hn]

/-- **`MERGE` は、対象のテーブルが無ければ失敗する。** 許される結果は失敗だけで、ソースの
クエリは評価されない。

変数:
* `sem` — クエリの意味。例: GoogleSQL のクエリの意味
* `n` — 対象のテーブルの名前。例: `mart.sales`
* `q` — ソースのクエリ。例: `SELECT … FROM stg.orders`
* `c` — MERGE の句。例: キーの等値での更新と挿入
* `db` — 文の前のデータベース。例: `mart.sales` が無いデータベース
* `O` — 文の結果。例: 失敗 -/
theorem merge_absent {α : Type} (sem : α → Semantics Database Table) (n : String) (q : α)
    (c : MergeClauses) (db : Database) (hn : db n = none) (O : Outcome Database) :
    (Stmt.merge n q c).Sem sem db O ↔ O = .failure := by
  simp [Stmt.Sem, hn]

/-- Kleene conjunction is TRUE exactly when both sides are TRUE. -/
theorem and3_eq_true (a b : Option Bool) : and3 a b = some true ↔ a = some true ∧ b = some true := by
  cases a with
  | none => cases b with
    | none => simp [and3]
    | some y => cases y <;> simp [and3]
  | some x => cases x <;> cases b with
    | none => simp [and3]
    | some y => cases y <;> simp [and3]

/-- `T.k = S.k` is TRUE exactly when both rows have a non-NULL value in column `k` and SQL finds them equal. -/
theorem columnEq_true_iff (k : Nat) (t s : Row) :
    columnEq k t s = some true ↔ ∃ a b, t[k]? = some (some a) ∧ s[k]? = some (some b) ∧ eqD a b = some true := by
  unfold columnEq
  cases t[k]? with
  | none => simp
  | some a =>
    cases s[k]? with
    | none => simp
    | some b =>
      cases a with
      | none => simp [eq3]
      | some x =>
        cases b with
        | none => simp [eq3]
        | some y => simp [eq3]

/-- **キーの等値の条件が TRUE になるのは、キーの列すべてで、2 つの行が NULL でない値を持ち、SQL の
`=` で等しいときであり、そのときに限る。**

変数:
* `keys` — キーの列の位置。例: 列 0
* `t` — 対象の行。例: 注文 2 の行
* `s` — ソースの行。例: 注文 2（新しい内容）の行
* `k` — キーの列の 1 つ。例: 列 0
* `a` — その列の、対象の行の NULL でない値。例: 整数 2
* `b` — その列の、ソースの行の NULL でない値。例: 整数 2 -/
theorem keyOn_true_iff (keys : List Nat) (t s : Row) :
    keyOn keys t s = some true ↔
      ∀ k ∈ keys, ∃ a b, t[k]? = some (some a) ∧ s[k]? = some (some b) ∧ eqD a b = some true := by
  induction keys with
  | nil => simp [keyOn]
  | cons k ks ih =>
    have hc : keyOn (k :: ks) t s = and3 (columnEq k t s) (keyOn ks t s) := rfl
    rw [hc, and3_eq_true, columnEq_true_iff, ih]
    simp

/-- **キーに NULL を含むソースの行は、キーの等値の条件では、どの対象の行とも一致しない。**
ソースの行のキーの列のどれかが、NULL でない値を持たない（NULL であるか、列が無い）なら、
条件は TRUE にならない。相手の行のキーが NULL であっても同じである。

変数:
* `keys` — キーの列の位置。例: 列 0
* `t` — 対象の行。例: キーが NULL の行
* `s` — ソースの行。例: キーが NULL の行
* `k` — キーの列の 1 つで、`s` が NULL でない値を持たないもの。例: 列 0
* `d` — NULL でない任意の値。例: 整数 2 -/
theorem keyOn_null (keys : List Nat) (t s : Row) (k : Nat) (hk : k ∈ keys)
    (hs : ∀ d, s[k]? ≠ some (some d)) : Matched (keyOn keys) t s = false := by
  cases hm : Matched (keyOn keys) t s with
  | false => rfl
  | true =>
    have h : keyOn keys t s = some true := by simpa [Matched] using hm
    obtain ⟨_, d, _, hd, _⟩ := (keyOn_true_iff keys t s).1 h k hk
    exact absurd hd (hs d)

/-- **ちょうど `w` 個の列を持つソースの行については、`w` 個の列を取り出した行は、その行自身で
ある。** 列の数が合っているという前提のもとで、「文に書かれた列をソースから取る」ことと
「ソースの行をそのまま使う」ことが同じになる。

変数:
* `w` — 文に書かれた列の数。例: 2
* `s` — ソースの行。例: （3、300） -/
theorem sourceColumns_eq_self (w : Nat) (s : Row) (hs : s.length = w) : sourceColumns w s = s := by
  subst hs
  apply List.ext_getElem
  · simp [sourceColumns]
  · intro i h₁ h₂
    simp [sourceColumns, List.getElem?_eq_getElem h₂]

/-- **対象の行とソースの行がどちらもちょうど `w` 個の列を持つなら、`w` 個の列すべてを更新した
行は、ソースの行そのものである。**

変数:
* `w` — 文に書かれた列の数。例: 2
* `t` — 対象の行。例: （2、200）
* `s` — ソースの行。例: （2、250） -/
theorem setColumns_eq_source (w : Nat) (t s : Row) (ht : t.length = w) (hs : s.length = w) :
    setColumns w t s = s := by
  subst ht
  simp [setColumns, sourceColumns_eq_self _ s hs]

/-- **`ON FALSE` で挿入だけを行う MERGE の結果は、同じ行を挿入する `INSERT … SELECT` の結果と
同じである。** どの行も一致しないので、エラーにならず、対象の行はすべて残り、ソースの行は
すべて挿入される。Dataform の追加（INSERT）と dbt の追加（MERGE）が、同じ意味の文であることを
述べる。

変数:
* `row` — 挿入する行を作る式の並び。例: 列をそのまま並べたもの
* `tgt` — 文の前の対象の行。例: 注文 1・2 の 2 行
* `src` — ソースのクエリの結果の行。例: 注文 3 の 1 行
* `o` — 適用の結果。例: 注文 1・2・3 の 3 行での成功 -/
theorem insertOnly_applied_iff (row : Row → Row) (tgt src : Table) (o : Outcome Table) :
    (insertOnly row).Applied tgt src o ↔ InsertApplied row tgt src o := by
  have hf : (insertOnly row).fails tgt src = false := by simp [MergeClauses.fails, insertOnly]
  have hall : src.filter (fun s => !tgt.any fun t => Matched (fun _ _ => some false) t s) = src := by
    apply List.filter_eq_self.2
    intro s _
    simp [Matched]
  have hr : (insertOnly row).rows tgt src = tgt ++ src.map row := by
    simp [MergeClauses.rows, insertOnly, notMatchedByTarget, hall]
  simp [MergeClauses.Applied, hf, hr, InsertApplied]

/-- **MERGE では、どの対象の行とも一致しないソースの行は、挿入される。** キーに NULL を含む
ソースの行はこの場合に当たる（`keyOn_null`）。

変数:
* `c` — MERGE の句。例: キーの等値での更新と挿入
* `ins` — 挿入する句が行を作る関数。例: ソースの行をそのまま使う
* `tgt` — 文の前の対象の行。例: 注文 1・2 の 2 行
* `src` — ソースのクエリの結果の行。例: 注文 3 の行を含む
* `s` — ソースの行のうち、どの対象の行とも一致しないもの。例: 注文 3 の行
* `t` — 対象の任意の行。例: 注文 1 の行 -/
theorem merge_inserts_notMatched (c : MergeClauses) (ins : Row → Row)
    (hi : c.whenNotMatched = some ins) (tgt src : Table) (s : Row) (hs : s ∈ src)
    (hno : ∀ t ∈ tgt, Matched c.on t s = false) : ins s ∈ c.rows tgt src := by
  unfold MergeClauses.rows
  rw [hi]
  refine List.mem_append_right _ (List.mem_map.2 ⟨s, List.mem_filter.2 ⟨hs, ?_⟩, rfl⟩)
  simp only [Bool.not_eq_eq_eq_not, Bool.not_true, List.any_eq_false]
  exact fun t ht => by simp [hno t ht]

/-- **どの対象の行とも一致しないソースの行は、ソースにある回数だけ、挿入の対象になる。**
同じ行がソースに複数あっても、1 つにまとめられることはなく、互いに比べられることもない。

変数:
* `on` — 結合の条件。例: キーの等値
* `tgt` — 文の前の対象の行。例: 注文 1 の 1 行
* `src` — ソースのクエリの結果の行。例: 注文 3 の同じ行が 2 つ
* `s` — どの対象の行とも一致しないソースの行。例: 注文 3 の行
* `t` — 対象の任意の行。例: 注文 1 の行 -/
theorem notMatchedByTarget_count (on : Row → Row → Option Bool) (tgt src : Table) (s : Row)
    (hno : ∀ t ∈ tgt, Matched on t s = false) :
    (notMatchedByTarget on tgt src).count s = src.count s := by
  unfold notMatchedByTarget
  apply List.count_filter
  simp only [Bool.not_eq_eq_eq_not, Bool.not_true, List.any_eq_false]
  exact fun t ht => by simp [hno t ht]

/-- **MERGE では、どのソースの行とも一致しない対象の行は、そのまま残る。**

変数:
* `c` — MERGE の句。例: キーの等値での更新と挿入
* `tgt` — 文の前の対象の行。例: 注文 1・2 の 2 行
* `src` — ソースのクエリの結果の行。例: 注文 2・3 の 2 行
* `t` — 対象の行のうち、どのソースの行とも一致しないもの。例: 注文 1 の行
* `s` — ソースの任意の行。例: 注文 2 の行 -/
theorem merge_keeps_notMatched (c : MergeClauses) (tgt src : Table) (t : Row) (ht : t ∈ tgt)
    (hno : ∀ s ∈ src, Matched c.on t s = false) : t ∈ c.rows tgt src := by
  unfold MergeClauses.rows
  refine List.mem_append_left _ ?_
  cases c.whenMatched with
  | none => exact ht
  | some upd =>
    refine List.mem_append_left _ (List.mem_filter.2 ⟨ht, ?_⟩)
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true, List.any_eq_false]
    exact fun s hs => by simp [hno s hs]

/-- **MERGE では、一致した対象の行とソースの行の組ごとに、更新する句が作る行が、文の後の
テーブルに入る。**

変数:
* `c` — MERGE の句。例: キーの等値での更新と挿入
* `upd` — 更新する句が行を作る関数。例: すべての列をソースの行の値にする
* `tgt` — 文の前の対象の行。例: 注文 1・2 の 2 行
* `src` — ソースのクエリの結果の行。例: 注文 2（新しい内容）の 1 行
* `t` — 対象の行。例: 注文 2 の行
* `s` — `t` と一致するソースの行。例: 注文 2（新しい内容）の行 -/
theorem merge_updates_matched (c : MergeClauses) (upd : Row → Row → Row)
    (hu : c.whenMatched = some upd) (tgt src : Table) (t : Row) (ht : t ∈ tgt) (s : Row)
    (hs : s ∈ src) (hm : Matched c.on t s = true) : upd t s ∈ c.rows tgt src := by
  unfold MergeClauses.rows
  rw [hu]
  refine List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨(t, s), ?_, rfl⟩))
  exact List.mem_flatMap.2 ⟨t, ht, List.mem_map.2 ⟨s, List.mem_filter.2 ⟨hs, hm⟩, rfl⟩⟩

end Flowtract.GoogleSql.Dml
