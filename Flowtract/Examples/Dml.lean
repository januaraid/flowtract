import Flowtract.GoogleSql.DmlEquiv

/-!
# Flowtract.Examples.Dml — the statements on concrete tables

Small checked examples of the semantics of the statements (`Flowtract.GoogleSql.Dml`) and of its
agreement with the update model (`Flowtract.GoogleSql.DmlEquiv`). The tables are invented; nothing
here was run on BigQuery, and an example is neither a proof of the general theorems nor a
comparison with the engine.

1. **MERGE on concrete rows**: insert and replacement of the matched row; the run-time
   error when two source rows match one target row; duplicate target rows matched by one
   source row are both updated; NULL keys match nothing and are inserted; equal source
   rows that match nothing are all inserted; the insert-only merge.
2. **Statements as transitions of a database**: `CREATE OR REPLACE TABLE … AS` on a missing
   and on an existing table; `INSERT` and `MERGE` on a missing table fail; a failing source
   query fails the statement.
3. **Agreement with the update model** on these rows, obtained from the general theorems.
4. **The width premise is needed**: with a source row that has a further column the
   statement and the update model give different rows.
-/

namespace Flowtract.Examples.Dml

open Flowtract Flowtract.GoogleSql.Dml Flowtract.Pipeline
open Flowtract.GoogleSql.Core (Database Table Row Value)

/-- 意味: 例のための注文の行。列 0 が注文 ID、列 1 が金額。

例: `order 2 200` は、注文 2、金額 200 の行。 -/
def order (id amount : Int) : Row := [some (.int id), some (.int amount)]

/-- 意味: 例のための、注文 ID が NULL の行。 -/
def orderNull (amount : Int) : Row := [none, some (.int amount)]

/-- 意味: 例のための MERGE の句。Dataform と dbt が送る形で、キーは列 0、列は 2 つ。 -/
def byId : MergeClauses := keyMerge [0] 2

/-! ## 1. MERGE on concrete rows -/

/-- **Insert and replacement**: the existing order 2 is updated from the source row for
order 2, order 3 is inserted, order 1 is not matched by the source and stays. -/
theorem merge_updates_and_inserts :
    byId.fails [order 1 100, order 2 200] [order 2 250, order 3 300] = false ∧
    byId.rows [order 1 100, order 2 200] [order 2 250, order 3 300] =
      [order 1 100, order 2 250, order 3 300] := by decide

/-- The three parts of the join in this example: the matched pair, the target row without a
partner, the source row without a partner. -/
theorem merge_join_parts :
    matchedPairs byId.on [order 1 100, order 2 200] [order 2 250, order 3 300] =
      [(order 2 200, order 2 250)] ∧
    notMatchedBySource byId.on [order 1 100, order 2 200] [order 2 250, order 3 300] =
      [order 1 100] ∧
    notMatchedByTarget byId.on [order 1 100, order 2 200] [order 2 250, order 3 300] =
      [order 3 300] := by decide

/-- **Run-time error**: two source rows match the existing order 2. Failure is the only
permitted outcome. -/
theorem merge_two_sources_fail (o : Outcome Table) :
    byId.Applied [order 1 100, order 2 200] [order 2 250, order 2 260] o ↔ o = .failure := by
  have h : byId.fails [order 1 100, order 2 200] [order 2 250, order 2 260] = true := by decide
  simp [MergeClauses.Applied, h]

/-- Two target rows with the same key matched by **one** source row are not an error: both
are updated. -/
theorem merge_duplicate_targets_updated :
    byId.fails [order 2 200, order 2 210] [order 2 250] = false ∧
    byId.rows [order 2 200, order 2 210] [order 2 250] = [order 2 250, order 2 250] := by decide

/-- **NULL keys**: `T.id = S.id` is NULL, not TRUE, when either side is NULL — also when
both are. The source row with the NULL key matches nothing and is inserted; the existing
row with the NULL key stays. -/
theorem merge_null_key_inserted :
    keyOn [0] (orderNull 100) (orderNull 500) = none ∧
    byId.fails [orderNull 100, order 2 200] [orderNull 500] = false ∧
    byId.rows [orderNull 100, order 2 200] [orderNull 500] =
      [orderNull 100, order 2 200, orderNull 500] := by decide

/-- Equal source rows that match no target row are not compared with each other: all of
them are inserted. -/
theorem merge_duplicate_new_rows_inserted :
    byId.fails [order 1 100] [order 3 300, order 3 300] = false ∧
    byId.rows [order 1 100] [order 3 300, order 3 300] =
      [order 1 100, order 3 300, order 3 300] := by decide

/-- **The insert-only merge** (`ON FALSE WHEN NOT MATCHED THEN INSERT`): nothing matches,
nothing is an error, every source row is inserted — also a row equal to an existing one. -/
theorem insertOnly_inserts_everything :
    (insertOnly (sourceColumns 2)).fails [order 1 100, order 2 200] [order 2 200, order 2 200] =
      false ∧
    (insertOnly (sourceColumns 2)).rows [order 1 100, order 2 200] [order 2 200, order 2 200] =
      [order 1 100, order 2 200, order 2 200, order 2 200] := by decide

/-! ## 2. Statements as transitions of a database -/

/-- 意味: 例のためのクエリの意味。クエリを結果のテーブルそのもので表し、どの入力でもその
テーブルを返して成功する。「なし」は、必ず失敗するクエリ。 -/
def fixed : Option Table → Semantics Database Table
  | some t => fun _ o => o = .success t
  | none => fun _ o => o = .failure

/-- 意味: `mart.sales` が存在しない入力。 -/
def dbAbsent : Database := fun _ => none

/-- 意味: `mart.sales` が存在し、行が `rows` である入力。 -/
def dbWith (rows : Table) : Database := fun t => if t = "mart.sales" then some rows else none

/-- **`CREATE OR REPLACE TABLE … AS` on a missing table** creates it with the result of the
query. -/
theorem create_on_absent (O : Outcome Database) :
    (Stmt.createOrReplaceTableAs "mart.sales" (some [order 1 100])).Sem fixed dbAbsent O ↔
      O = .success (writeTable dbAbsent "mart.sales" [order 1 100]) := by
  rw [createOrReplace_iff]
  constructor
  · rintro ⟨o, ho, rfl⟩
    cases ho
    rfl
  · rintro rfl
    exact ⟨.success [order 1 100], rfl, rfl⟩

/-- **`CREATE OR REPLACE TABLE … AS` on an existing table** replaces its rows, whatever
they were: the outcome is the same table as on a missing one. -/
theorem create_on_existing (rows : Table) (O : Outcome Database) :
    (Stmt.createOrReplaceTableAs "mart.sales" (some [order 1 100])).Sem fixed (dbWith rows) O ↔
      O = .success (writeTable (dbWith rows) "mart.sales" [order 1 100]) := by
  rw [createOrReplace_iff]
  constructor
  · rintro ⟨o, ho, rfl⟩
    cases ho
    rfl
  · rintro rfl
    exact ⟨.success [order 1 100], rfl, rfl⟩

/-- **`INSERT` on a missing table fails**: it does not create the table. -/
theorem insert_on_absent (O : Outcome Database) :
    (Stmt.insertSelect "mart.sales" (some [order 3 300]) (sourceColumns 2)).Sem fixed dbAbsent O ↔
      O = .failure :=
  insertSelect_absent fixed _ _ _ dbAbsent rfl O

/-- **`MERGE` on a missing table fails.** -/
theorem merge_on_absent (O : Outcome Database) :
    (Stmt.merge "mart.sales" (some [order 3 300]) byId).Sem fixed dbAbsent O ↔ O = .failure :=
  merge_absent fixed _ _ _ dbAbsent rfl O

/-- **A table that exists and is empty is not a missing table**: the `INSERT` succeeds and
the table holds the rows of the query. -/
theorem insert_on_empty :
    (Stmt.insertSelect "mart.sales" (some [order 3 300]) (sourceColumns 2)).Sem fixed (dbWith [])
      (.success (writeTable (dbWith []) "mart.sales" [order 3 300])) := by
  have h : dbWith [] "mart.sales" = some [] := rfl
  simp only [Stmt.Sem, h]
  exact .written (src := [order 3 300]) rfl ⟨_, rfl, List.Perm.refl _⟩

/-- **A failing source query fails the statement**, and failure is then the only permitted
outcome: the table is not written. -/
theorem merge_source_fails (rows : Table) (O : Outcome Database) :
    (Stmt.merge "mart.sales" none byId).Sem fixed (dbWith rows) O ↔ O = .failure := by
  have h : dbWith rows "mart.sales" = some rows := rfl
  simp only [Stmt.Sem, h]
  constructor
  · intro he
    cases he with
    | written hq _ => cases hq
    | rejected hq _ => cases hq
    | sourceFails _ => rfl
    | sourceDiverges hq => cases hq
  · rintro rfl
    exact .sourceFails rfl

/-- **The merge statement on a database**: order 2 is updated, order 3 inserted. -/
theorem merge_statement_runs :
    (Stmt.merge "mart.sales" (some [order 2 250, order 3 300]) byId).Sem fixed
      (dbWith [order 1 100, order 2 200])
      (.success (writeTable (dbWith [order 1 100, order 2 200]) "mart.sales"
        [order 1 100, order 2 250, order 3 300])) := by
  have h : dbWith [order 1 100, order 2 200] "mart.sales" = some [order 1 100, order 2 200] := rfl
  simp only [Stmt.Sem, h]
  refine .written (src := [order 2 250, order 3 300]) rfl ?_
  simp only [MergeClauses.Applied, merge_updates_and_inserts.1, Bool.false_eq_true, ite_false]
  exact ⟨_, rfl, by rw [merge_updates_and_inserts.2]⟩

/-! ## 3. Agreement with the update model -/

/-- 題名: 例: 列数が 2 の行では、id で一致させる MERGE の文と、形式モデルのキーによる更新と追加は、同じ結果を許す

On rows of two columns the merge statement by the key in column 0 and the update model
`mergeByKey [0]` permit the same outcomes — whatever the rows are. An instance of the
general theorem. -/
theorem merge_agrees_with_model (pre src : Table) (hpre : ∀ t ∈ pre, t.length = 2)
    (hsrc : ∀ s ∈ src, s.length = 2) (o : Outcome Table) :
    byId.Applied pre src o ↔ Updated (.mergeByKey [0]) pre src o :=
  keyMerge_applied_iff [0] 2 pre src hpre hsrc o

/-- The rows the statement gives in the first example are the rows of the update model. -/
theorem merge_rows_agree :
    byId.rows [order 1 100, order 2 200] [order 2 250, order 3 300] =
      mergeRows [0] [order 1 100, order 2 200] [order 2 250, order 3 300] := by decide

/-- The error of the statement is the error of the update model. -/
theorem merge_error_agrees :
    byId.fails [order 1 100, order 2 200] [order 2 250, order 2 260] =
      mergeConflict [0] [order 1 100, order 2 200] [order 2 250, order 2 260] := by decide

/-- A node declared with `append`, never rebuilt, on an existing table: the outcomes of the
update model are exactly the outcomes of the `INSERT` that Dataform sends or of the
insert-only `MERGE` that dbt sends. -/
theorem append_node_is_its_statements (O : Outcome Database) :
    (∃ o, nodeSem fixed "mart.sales"
        ⟨some [order 1 100], some ⟨some [order 3 300], .append, .never, none⟩⟩
        (dbWith [order 1 100]) o ∧ O = written (dbWith [order 1 100]) "mart.sales" o) ↔
      (Stmt.insertSelect "mart.sales" (some [order 3 300]) (sourceColumns 2)).Sem fixed
          (dbWith [order 1 100]) O ∨
        (Stmt.merge "mart.sales" (some [order 3 300]) (insertOnly (sourceColumns 2))).Sem fixed
          (dbWith [order 1 100]) O := by
  rw [nodeSem_iff_statements fixed "mart.sales" 2 _ (dbWith [order 1 100]) rfl
    (fun inc hi q hq => by
      cases hi
      rcases hq with rfl | rfl <;> rfl)
    (fun pre hp t ht => by
      cases hp
      simp only [List.mem_singleton] at ht
      subst ht
      rfl)
    (fun inc hi src hs s hm => by
      cases hi
      cases hs
      simp only [List.mem_singleton] at hm
      subst hm
      rfl)]
  have hn : dbWith [order 1 100] "mart.sales" = some [order 1 100] := rfl
  simp [nodeStmts, incrementalStmts, hn]

/-! ## 4. The width premise is needed -/

/-- 題名: 例: 列数のそろわない行（既存の 2 列の行に 3 列の行が来る場合）では、MERGE の文と、形式モデルの更新方式とで、結果が違う

**A source row with a further column.** The statement lists two columns and writes two:
the third value of the source row is not written. The update model, which takes the source
row as it is, keeps it. The two differ, so the equivalence theorems cannot do without the
premise that the rows have exactly the columns of the statement. (The real statements
behave like the statement here: with the default handling of schema changes a new column
of the query is silently not written.) -/
theorem width_premise_needed :
    byId.rows [order 2 200] [[some (.int 2), some (.int 250), some (.int 7)]] = [order 2 250] ∧
    mergeRows [0] [order 2 200] [[some (.int 2), some (.int 250), some (.int 7)]] =
      [[some (.int 2), some (.int 250), some (.int 7)]] := by decide

end Flowtract.Examples.Dml
