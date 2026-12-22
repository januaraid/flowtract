import Flowtract.GoogleSql.Dml
import Flowtract.Old.Pipeline

/-!
# Flowtract.GoogleSql.DmlEquiv — the update model and the statements agree

`Flowtract.Old.Pipeline` states what a node does to its table as an **update model**
(`nodeSem`: replacement by the creation query, `Updated .append`, `Updated (.mergeByKey …)`
with `mergeRows` and `mergeConflict`). `Flowtract.GoogleSql.Dml` states, independently, what the
**statements** `CREATE OR REPLACE TABLE … AS`, `INSERT … SELECT` and `MERGE` do to a
database. This file proves that the two say the same, for exactly the three modelled
methods and for the forms of the statements that Dataform and dbt-bigquery send:

| update model | statement | theorem |
| --- | --- | --- |
| replacement (table, first creation, full refresh) | `CREATE OR REPLACE TABLE T AS q` | `createOrReplace_iff`, `createOrReplace_iff_table`, `createOrReplace_iff_creation`, `createOrReplace_iff_refresh` |
| `append` | `INSERT INTO T (…) SELECT … FROM (q)` (Dataform) | `insertSelect_iff_append`, `insertColumns_iff_append` |
| `append` | `MERGE T USING (q) ON FALSE WHEN NOT MATCHED THEN INSERT …` (dbt) | `insertOnlyMerge_iff_append` |
| `mergeByKey keys` | `MERGE T USING (q) ON <key equality> WHEN MATCHED THEN UPDATE SET <all columns> WHEN NOT MATCHED THEN INSERT …` | `keyMerge_iff_mergeByKey` |
| a whole node, every permitted run | the statements of `nodeStmts` | `nodeSem_iff_statements` |

Every theorem is an equivalence of the two relations of permitted outcomes — success with
the same tables (both sides permit every row order), failure of the source query, the
run-time error of a merge, divergence — so that a proposition proved about the update model
holds for the statements and conversely. The outcome of the model is a table, the outcome
of a statement is a database: `written db n` turns the first into the second in the way
`Pipeline.RunDag` writes the table of a node.

The premises are explicit hypotheses of the theorems and are **not** established here:

* **width** — every row of the existing table and every row of the result of the
  incremental query has exactly the `w` columns the statement lists. Without it the two
  sides differ (`Examples`: a source row with a further column). In the product this is to
  come from the typing of the closure and from the expected-schema premise
  (`Pipeline.PreConforms`) about the existing table; that the names and the order of the
  columns agree is the part of that premise this positional model cannot state
  (`Flowtract.GoogleSql.Dml`, item 2 of its list).
* **no reading of the node's own table by the creation and the full-refresh query** — the
  model evaluates these queries on the database without the node's table
  (`Pipeline.dropTable`), the statement evaluates its query on the database as it is. The
  two agree when the meaning of the query does not depend on that table
  (`srcSem_dropTable`: a query that reads another table).
* **the target exists** for `INSERT` and `MERGE`. On a missing target these statements fail
  (`Dml.insertSelect_absent`, `Dml.merge_absent`); the model never applies an update method
  to a missing table — it runs the creation query (`Pipeline.nodeSem_absent`).

No premise is needed about the key columns: a key position outside the row is "no match" on
both sides (`matched_keyOn`), and the update of an empty key list matches every pair on
both sides. Whether such declarations are accepted at all is decided elsewhere (typing of
the closure, reading of the artifacts).

What stays outside is listed in `Flowtract.GoogleSql.Dml`: above all, that the framework really
sends these statements (trust boundary), and everything the real statements do that the
formalised forms do not describe. For `UpdateMethod.other` nothing is proved and no
statement is given (`incrementalStmts` is empty): no verification can rest on it.
-/

namespace Flowtract.GoogleSql.Dml

open Flowtract Flowtract.GoogleSql Flowtract.Old.Pipeline

/-! ## From the outcome of a node to the outcome of a statement -/

/-- 意味: ノードのテーブルについての結果 `o` を、データベースについての結果にしたもの。成功
なら、入力のデータベース `db` の名前 `n` のテーブルをその結果に置き換えたデータベースでの
成功（`Pipeline.RunDag` がノードの結果を書き込むのと同じ）。失敗は失敗、終わらないは
終わらない。

例: `mart.sales` についての「3 行のテーブルでの成功」は、`mart.sales` がその 3 行になった
データベースでの成功になる。 -/
def written (db : Database) (n : String) : Outcome Table → Outcome Database
  | .success t => .success (setTable db n t)
  | .failure => .failure
  | .divergence => .divergence

/-- Writing a table in the semantics of the statements is writing a table in the pipeline
model. -/
theorem writeTable_eq_setTable : writeTable = setTable := rfl

/-! ## The key condition -/

/-- `matchesKey` holds exactly when both rows have the same non-NULL value in every key
column. -/
theorem matchesKey_true_iff (keys : List Nat) (t s : Row) :
    matchesKey keys t s = true ↔
      ∀ k ∈ keys, ∃ d, t[k]? = some (some d) ∧ s[k]? = some (some d) := by
  simp only [matchesKey, List.all_eq_true]
  constructor
  · intro h k hk
    have hc := h k hk
    split at hc
    · rename_i a b ha hb
      have hab : a = b := by simpa using hc
      exact ⟨a, ha, hab ▸ hb⟩
    · cases hc
  · intro h k hk
    obtain ⟨d, ht, hs⟩ := h k hk
    simp [ht, hs]

/-- **SQL の結合の条件 `T.k₁ = S.k₁ AND …` による一致は、更新モデルのキーの一致と同じである。**
MERGE 文の ON 句（三値論理の等値と AND。TRUE のときだけ一致）で 2 つの行が一致することと、
更新モデルの `matchesKey` が成り立つことは、どのキーの列の並び、どの 2 つの行についても同じで
ある。キーの位置が行の列の範囲の外にあるとき、どちらも「一致しない」である。

変数:
* `keys` — キーの列の位置。例: 列 0 -/
theorem matched_keyOn (keys : List Nat) : Matched (keyOn keys) = matchesKey keys := by
  funext t s
  rw [Bool.eq_iff_iff]
  simp only [Matched, beq_iff_eq]
  rw [keyOn_true_iff, matchesKey_true_iff]

/-- **MERGE 文が実行時エラーになる条件は、更新モデルの `mergeConflict` と同じである。** 対象の
1 行にソースの 2 行以上が一致すること。

変数:
* `keys` — キーの列の位置。例: 列 0
* `pre` — 文の前の対象の行（更新前の状態）。例: 注文 1・2 の 2 行
* `src` — ソースのクエリの結果の行。例: 注文 2 の行が 2 行 -/
theorem multipleMatch_keyOn (keys : List Nat) (pre src : Table) :
    multipleMatch (keyOn keys) pre src = mergeConflict keys pre src := by
  simp [multipleMatch, mergeConflict, matched_keyOn, List.countP_eq_length_filter]

/-! ## The rows of a merge: join on the one side, row-by-row replacement on the other -/

/-- If at most one element satisfies `p` and `find?` finds `s`, the elements that satisfy
`p` are `s` alone. -/
theorem filter_eq_singleton {α : Type} (p : α → Bool) :
    ∀ (l : List α) (s : α), l.find? p = some s → (l.filter p).length ≤ 1 → l.filter p = [s]
  | [], s, h, _ => by simp at h
  | a :: l, s, h, hl => by
    by_cases ha : p a = true
    · have hs : a = s := by simpa [List.find?, ha] using h
      subst hs
      have hl' : (l.filter p).length = 0 := by
        simp only [List.filter_cons, ha, ite_true, List.length_cons] at hl
        omega
      simp [ha, List.eq_nil_of_length_eq_zero hl']
    · have ha' : p a = false := by simpa using ha
      have h' : l.find? p = some s := by simpa [List.find?, ha'] using h
      have hl' : (l.filter p).length ≤ 1 := by simpa [List.filter_cons, ha'] using hl
      simpa [List.filter_cons, ha'] using filter_eq_singleton p l s h' hl'

/-- The join view and the row-by-row view of the target side of a merge give the same bag:
when every target row has at most one partner, replacing each target row by the update
from its partner (or keeping it) is, up to order, the unmatched target rows together with
the updates of the joined pairs. -/
theorem perm_matched (m : Row → Row → Bool) (upd : Row → Row → Row) (src : Table) :
    ∀ tgt : Table, (∀ t ∈ tgt, (src.filter (m t)).length ≤ 1) →
      List.Perm (tgt.map fun t => ((src.find? (m t)).map (upd t)).getD t)
        (tgt.filter (fun t => !src.any (m t)) ++
          (tgt.flatMap fun t => (src.filter (m t)).map fun s => (t, s)).map fun p => upd p.1 p.2)
  | [], _ => by simp
  | t :: tgt, h => by
    have ih := perm_matched m upd src tgt fun x hx => h x (List.mem_cons_of_mem _ hx)
    cases hf : src.find? (m t) with
    | none =>
      have hnone := List.find?_eq_none.1 hf
      have hany : src.any (m t) = false := List.any_eq_false.2 hnone
      have hfil : src.filter (m t) = [] := List.filter_eq_nil_iff.2 hnone
      simp only [List.map_cons, hf, Option.map_none, Option.getD_none, List.filter_cons, hany,
        Bool.not_false, ite_true, List.flatMap_cons, hfil, List.map_nil, List.nil_append,
        List.cons_append]
      exact ih.cons t
    | some s =>
      have hany : src.any (m t) = true :=
        List.any_eq_true.2 ⟨s, List.mem_of_find?_eq_some hf, List.find?_some hf⟩
      have hfil : src.filter (m t) = [s] :=
        filter_eq_singleton (m t) src s hf (h t List.mem_cons_self)
      simp only [List.map_cons, hf, Option.map_some, Option.getD_some, List.filter_cons, hany,
        Bool.not_true, Bool.false_eq_true, ite_false, List.flatMap_cons, hfil, List.map_nil,
        List.cons_append, List.nil_append]
      exact (ih.cons _).trans List.perm_middle.symm

/-- **エラーにならないとき、MERGE 文の後の行は、更新モデルの `mergeRows` の行と同じである
（順序を除く）。** 文の側は、結合による 3 つの部分（一致しなかった対象の行、一致した組ごとの
更新後の行、一致しなかったソースの行の挿入）で述べ、モデルの側は、対象の行を 1 行ずつ、一致する
ソースの行に置き換えるという形で述べている。対象の行とソースの行がどれも、文に書かれた `w` 個の
列をちょうど持つことが前提である。

変数:
* `keys` — キーの列の位置。例: 列 0
* `w` — 文に書かれた列の数。例: 2
* `pre` — 文の前の対象の行（更新前の状態）。例: 注文 1・2 の 2 行
* `src` — ソースのクエリの結果の行。例: 注文 2（新しい内容）と注文 3 の 2 行
* `t` — 対象の任意の行。例: 注文 1 の行
* `s` — ソースの任意の行。例: 注文 3 の行 -/
theorem keyMerge_rows_perm (keys : List Nat) (w : Nat) (pre src : Table)
    (hpre : ∀ t ∈ pre, t.length = w) (hsrc : ∀ s ∈ src, s.length = w)
    (hno : mergeConflict keys pre src = false) :
    List.Perm ((keyMerge keys w).rows pre src) (mergeRows keys pre src) := by
  have h1 : ∀ t ∈ pre, (src.filter (matchesKey keys t)).length ≤ 1 := by
    intro t ht
    have hc := List.any_eq_false.1 hno t ht
    simp only [List.countP_eq_length_filter, decide_eq_true_eq] at hc
    omega
  have hp := perm_matched (matchesKey keys) (setColumns w) src pre h1
  have hmap : (pre.map fun t => ((src.find? (matchesKey keys t)).map (setColumns w t)).getD t) =
      pre.map fun t => (src.find? (matchesKey keys t)).getD t := by
    apply List.map_congr_left
    intro t ht
    cases hf : src.find? (matchesKey keys t) with
    | none => rfl
    | some s =>
      simp [setColumns_eq_source w t s (hpre t ht) (hsrc s (List.mem_of_find?_eq_some hf))]
  have hins : (notMatchedByTarget (keyOn keys) pre src).map (sourceColumns w) =
      src.filter (fun s => !pre.any fun t => matchesKey keys t s) := by
    unfold notMatchedByTarget
    rw [matched_keyOn]
    have hid : ∀ s ∈ src.filter (fun s => !pre.any fun t => matchesKey keys t s),
        sourceColumns w s = id s :=
      fun s hs => sourceColumns_eq_self w s (hsrc s (List.mem_filter.1 hs).1)
    rw [List.map_congr_left hid, List.map_id]
  have hrows : (keyMerge keys w).rows pre src =
      (notMatchedBySource (keyOn keys) pre src ++
        (matchedPairs (keyOn keys) pre src).map fun p => setColumns w p.1 p.2) ++
      (notMatchedByTarget (keyOn keys) pre src).map (sourceColumns w) := rfl
  rw [hrows, hins]
  unfold mergeRows notMatchedBySource matchedPairs
  rw [matched_keyOn, ← hmap]
  exact hp.symm.append_right _

/-- 題名: 行の列数がそろっていれば、キーで更新と挿入をする MERGE の適用は、更新方式「キーによる更新と追加」と同じ結果を許す

**キーの等値の MERGE 文の句を適用した結果は、更新モデルの「キーによる更新と追加」の結果と
同じである。** 許される結果の全体が等しい: 対象の 1 行にソースの 2 行以上が一致すれば、どちらも
失敗だけを許し、そうでなければ、どちらも成功だけを許し、文の後のテーブルは同じ行（順序を除く）で
ある。対象の行とソースの行がどれも、文に書かれた `w` 個の列をちょうど持つことが前提である。

変数:
* `keys` — キーの列の位置。例: 列 0
* `w` — 文に書かれた列の数。例: 2
* `pre` — 文の前の対象の行（更新前の状態）。例: 注文 1・2 の 2 行
* `src` — ソースのクエリの結果の行。例: 注文 2（新しい内容）と注文 3 の 2 行
* `o` — 適用の結果。例: 注文 1、注文 2（新しい内容）、注文 3 の 3 行での成功
* `t` — 対象の任意の行。例: 注文 1 の行
* `s` — ソースの任意の行。例: 注文 3 の行 -/
theorem keyMerge_applied_iff (keys : List Nat) (w : Nat) (pre src : Table)
    (hpre : ∀ t ∈ pre, t.length = w) (hsrc : ∀ s ∈ src, s.length = w) (o : Outcome Table) :
    (keyMerge keys w).Applied pre src o ↔ Updated (.mergeByKey keys) pre src o := by
  have hf : (keyMerge keys w).fails pre src = mergeConflict keys pre src := by
    simp [MergeClauses.fails, keyMerge, multipleMatch_keyOn]
  cases hc : mergeConflict keys pre src with
  | true => simp [MergeClauses.Applied, Updated, hf, hc]
  | false =>
    have hp := keyMerge_rows_perm keys w pre src hpre hsrc hc
    simp only [MergeClauses.Applied, Updated, hf, hc, Bool.false_eq_true, ite_false]
    exact ⟨fun ⟨t, ht, h⟩ => ⟨t, ht, hp.symm.trans h⟩, fun ⟨t, ht, h⟩ => ⟨t, ht, hp.trans h⟩⟩

/-- **`INSERT … SELECT` を適用した結果は、更新モデルの「追加」の結果と同じである。** 挿入する
行を作る式の並びが、ソースの行をそのまま返すことが前提である。

変数:
* `row` — 挿入する行を作る式の並び。例: 文に書かれた列をソースから取り出す
* `pre` — 文の前の対象の行（更新前の状態）。例: 注文 1・2 の 2 行
* `src` — ソースのクエリの結果の行。例: 注文 3 の 1 行
* `o` — 適用の結果。例: 注文 1・2・3 の 3 行での成功
* `s` — ソースの任意の行。例: 注文 3 の行 -/
theorem insertApplied_iff (row : Row → Row) (pre src : Table) (hrow : ∀ s ∈ src, row s = s)
    (o : Outcome Table) : InsertApplied row pre src o ↔ Updated .append pre src o := by
  have hid : src.map row = src := by
    have h : ∀ s ∈ src, row s = id s := hrow
    rw [List.map_congr_left h, List.map_id]
  simp [InsertApplied, Updated, hid]

/-! ## Statements and update runs -/

/-- A statement that evaluates a source query and writes the target is an update run of the
model, when applying the result means the same on both sides. -/
theorem exec_iff_updateRun {run : Outcome Table → Prop} {apply : Table → Outcome Table → Prop}
    {m : UpdateMethod} {pre : Table} (db : Database) (n : String)
    (h : ∀ src, run (.success src) → ∀ o, apply src o ↔ Updated m pre src o)
    (hd : ∀ src, ¬ Updated m pre src .divergence) (O : Outcome Database) :
    Exec run apply db n O ↔ ∃ o, UpdateRun run m pre o ∧ O = written db n o := by
  constructor
  · intro he
    cases he with
    | written hq ha => exact ⟨_, .applied hq ((h _ hq _).1 ha), rfl⟩
    | rejected hq ha => exact ⟨.failure, .applied hq ((h _ hq _).1 ha), rfl⟩
    | sourceFails hq => exact ⟨.failure, .fail hq, rfl⟩
    | sourceDiverges hq => exact ⟨.divergence, .diverge hq, rfl⟩
  · rintro ⟨o, hu, rfl⟩
    cases hu with
    | @applied q o hq hu' =>
      cases o with
      | success t => exact .written hq ((h _ hq _).2 hu')
      | failure => exact .rejected hq ((h _ hq _).2 hu')
      | divergence => exact absurd hu' (hd _)
    | fail hq => exact .sourceFails hq
    | diverge hq => exact .sourceDiverges hq

/-- 題名: CREATE OR REPLACE TABLE … AS SELECT の文の意味は、クエリの結果をそのテーブルに書いたものである

**`CREATE OR REPLACE TABLE T AS q` の結果は、クエリ `q` の結果でテーブル `T` を置き換えた
ものであり、それに限る。** クエリが成功すれば、テーブルが既にあっても無くても、その結果が文の
後のテーブルになる。クエリが失敗すれば文は失敗し、終わらなければ文も終わらない。

変数:
* `sem` — クエリの意味。例: GoogleSQL のクエリの意味
* `n` — 対象のテーブルの名前。例: `mart.sales`
* `q` — 文のクエリ。例: `SELECT … FROM stg.orders`
* `db` — 文の前のデータベース。例: `mart.sales` に 2 行あるデータベース
* `O` — 文の結果。例: `mart.sales` がクエリの結果の 3 行になったデータベースでの成功
* `o` — クエリの結果。例: 3 行のテーブルでの成功 -/
theorem createOrReplace_iff {α : Type} (sem : α → Semantics Database Table) (n : String) (q : α)
    (db : Database) (O : Outcome Database) :
    (Stmt.createOrReplaceTableAs n q).Sem sem db O ↔ ∃ o, sem q db o ∧ O = written db n o := by
  constructor
  · intro he
    cases he with
    | written hq ha => cases ha; exact ⟨_, hq, rfl⟩
    | rejected hq ha => cases ha
    | sourceFails hq => exact ⟨.failure, hq, rfl⟩
    | sourceDiverges hq => exact ⟨.divergence, hq, rfl⟩
  · rintro ⟨o, ho, rfl⟩
    cases o with
    | success t => exact .written ho rfl
    | failure => exact .sourceFails ho
    | divergence => exact .sourceDiverges ho

/-- 題名: CREATE OR REPLACE TABLE … AS SELECT の文の意味は、全件置換のノードの意味と同じである

**全件置換のノード（table）の意味は、`CREATE OR REPLACE TABLE T AS <クエリ>` の意味と同じで
ある。** ノードのテーブルについて更新モデルが許す結果を書き込んだものと、文が許す結果は、
どの入力のデータベースについても一致する。

変数:
* `sem` — クエリの意味。例: GoogleSQL のクエリの意味
* `n` — ノードの名前（対象のテーブルの名前）。例: `stg.orders`
* `q` — ノードのクエリ。例: `SELECT … FROM raw.orders`
* `db` — 入力のデータベース。例: `raw.orders` に 3 行あるデータベース
* `O` — 文の結果。例: `stg.orders` がクエリの結果になったデータベースでの成功
* `o` — ノードのテーブルについての結果。例: 3 行のテーブルでの成功 -/
theorem createOrReplace_iff_table {α : Type} (sem : α → Semantics Database Table) (n : String)
    (q : α) (db : Database) (O : Outcome Database) :
    (Stmt.createOrReplaceTableAs n q).Sem sem db O ↔
      ∃ o, nodeSem sem n (.table q) db o ∧ O = written db n o := by
  rw [nodeSem_table]
  exact createOrReplace_iff sem n q db O

/-- A table that does not exist is not changed by removing it. -/
theorem dropTable_absent (db : Database) (n : String) (hn : db n = none) : dropTable db n = db := by
  have h := withPre_self db n
  rw [hn] at h
  exact h

/-- 題名: 全件更新のクエリを持たない増分更新のノードで、テーブルが無いとき、作成のクエリの CREATE OR REPLACE の文の意味は、そのノードの意味と同じである

**増分更新のノードの初回の作成（テーブルがまだ無く、全件更新のクエリを別に持たない）の意味は、
作成のクエリによる `CREATE OR REPLACE TABLE … AS` の意味と同じである。**

変数:
* `sem` — クエリの意味。例: GoogleSQL のクエリの意味
* `n` — ノードの名前。例: `mart.sales`
* `P` — ノードの解決済みの定義。例: 作成のクエリと増分クエリを持つ `mart.sales` の定義
* `inc` — そのノードの増分実行のための宣言。例: 方式「追加」の宣言
* `db` — 入力のデータベース。例: `mart.sales` がまだ無いデータベース
* `O` — 文の結果。例: `mart.sales` が作成のクエリの結果になったデータベースでの成功
* `o` — ノードのテーブルについての結果。例: 3 行のテーブルでの成功 -/
theorem createOrReplace_iff_creation {α : Type} (sem : α → Semantics Database Table) (n : String)
    (P : NodeProgram α) (inc : Incremental α) (hi : P.incremental = some inc)
    (hr : inc.refresh = none) (db : Database) (hn : db n = none) (O : Outcome Database) :
    (Stmt.createOrReplaceTableAs n P.create).Sem sem db O ↔
      ∃ o, nodeSem sem n P db o ∧ O = written db n o := by
  rw [createOrReplace_iff]
  constructor
  · rintro ⟨o, ho, rfl⟩
    refine ⟨o, (nodeSem_creation sem n P inc hi hr db hn o).2 ?_, rfl⟩
    rw [dropTable_absent db n hn]
    exact ho
  · rintro ⟨o, ho, rfl⟩
    have h := (nodeSem_creation sem n P inc hi hr db hn o).1 ho
    rw [dropTable_absent db n hn] at h
    exact ⟨o, h, rfl⟩

/-- 題名: クエリが自分のテーブルに依らなければ、CREATE OR REPLACE の文の意味は、テーブルを消してから実行したクエリの結果を書いたものである

**全件更新の経路の意味は、全件更新のクエリによる `CREATE OR REPLACE TABLE … AS` の意味と
同じである。** 更新モデルは、全件更新のクエリを、自分のテーブルを「存在しない」とした入力で
評価する。文は、クエリを文の前のデータベースそのもので評価する。クエリの意味が自分のテーブルに
依らない（`hq`）とき、この 2 つは一致する。

変数:
* `sem` — クエリの意味。例: GoogleSQL のクエリの意味
* `n` — ノードの名前。例: `mart.sales`
* `q` — 全件更新のクエリ（別に持たなければ作成のクエリ）。例: `SELECT … FROM stg.orders`
* `db` — 入力のデータベース（更新前の状態を含む）。例: `mart.sales` に 2 行あるデータベース
* `O` — 文の結果。例: `mart.sales` がクエリの結果になったデータベースでの成功
* `o` — ノードのテーブルについての結果。例: 3 行のテーブルでの成功 -/
theorem createOrReplace_iff_refresh {α : Type} (sem : α → Semantics Database Table) (n : String)
    (q : α) (db : Database) (hq : sem q db = sem q (dropTable db n)) (O : Outcome Database) :
    (Stmt.createOrReplaceTableAs n q).Sem sem db O ↔
      ∃ o, sem q (dropTable db n) o ∧ O = written db n o := by
  rw [createOrReplace_iff, hq]

/-- 題名: 全件更新が許され、全件更新のクエリが自分のテーブルに依らなければ、その CREATE OR REPLACE の文の結果は、そのノードにも許される結果である

**全件更新が許されている増分更新のノードで、全件更新のクエリによる `CREATE OR REPLACE
TABLE … AS` が許す結果は、どれも、ノードの意味（更新モデル）が許す結果である。** 前提は、
全件更新のクエリの意味が自分のテーブルに依らないこと（`hq`）。テーブルが既にあっても、まだ
無くてもよい。逆（ノードの意味が許す結果は、送りうる文のどれかが許す）は
`nodeSem_iff_statements` が述べる。

変数:
* `sem` — クエリの意味。例: GoogleSQL のクエリの意味
* `n` — ノードの名前。例: `mart.sales`
* `P` — ノードの定義。例: 作成のクエリ、増分クエリ、方式「追加」
* `inc` — ノードの増分更新の宣言。例: 全件更新が許されている宣言
* `db` — 入力のデータベース（更新前の状態を含む）。例: `mart.sales` に 2 行あるデータベース
* `O` — 文の結果。例: `mart.sales` がクエリの結果になったデータベースでの成功 -/
theorem createOrReplace_refresh_permitted {α : Type} (sem : α → Semantics Database Table)
    (n : String) (P : NodeProgram α) (inc : Incremental α) (hi : P.incremental = some inc)
    (ha : inc.fullRefresh = .allowed) (db : Database)
    (hq : sem (P.refreshQuery inc) db = sem (P.refreshQuery inc) (dropTable db n))
    (O : Outcome Database)
    (h : (Stmt.createOrReplaceTableAs n (P.refreshQuery inc)).Sem sem db O) :
    ∃ o, nodeSem sem n P db o ∧ O = written db n o := by
  obtain ⟨o, ho, rfl⟩ := (createOrReplace_iff_refresh sem n (P.refreshQuery inc) db hq O).1 h
  refine ⟨o, ?_, rfl⟩
  simp only [nodeSem, hi]
  cases db n with
  | none => exact Or.inr ⟨ha, ho⟩
  | some pre => exact Or.inl ⟨ha, ho⟩

/-- A query of the current fragment that reads another table than `n` means the same
whether or not the table `n` exists. -/
theorem srcSem_dropTable (env : Env) (q : Query) (n : String) (hne : q.source ≠ n)
    (db : Database) : srcSem env q db = srcSem env q (dropTable db n) := by
  have hs : dropTable db n q.source = db q.source := by simp [dropTable, withPre, hne]
  funext o
  simp only [srcSem, srcCore, Query.Fails, hs]

/-- 題名: 既存のテーブルがあり、列の並べ替えが増分クエリの結果の行を変えなければ、INSERT … SELECT の文の意味は、更新方式「追加」の意味と同じである

**テーブルが既にあるとき、`INSERT … SELECT` の意味は、更新モデルの「追加」による増分実行の
意味と同じである。** 挿入する行を作る式の並びが、クエリの結果の行をそのまま返すことが前提で
ある。成功の結果（同じ行、順序を除く）、クエリの失敗、終わらない場合のすべてが一致する。

変数:
* `sem` — クエリの意味。例: GoogleSQL のクエリの意味
* `n` — 対象のテーブルの名前。例: `mart.sales`
* `q` — 増分クエリ。例: `SELECT … FROM stg.orders WHERE …`
* `row` — 挿入する行を作る式の並び。例: 文に書かれた列をソースから取り出す
* `db` — 文の前のデータベース。例: `mart.sales` に 2 行あるデータベース
* `pre` — 文の前の対象の行（更新前の状態）。例: その 2 行
* `O` — 文の結果。例: `mart.sales` が 3 行になったデータベースでの成功
* `src` — 増分クエリの結果の行。例: 注文 3 の 1 行
* `s` — その任意の行。例: 注文 3 の行
* `o` — ノードのテーブルについての結果。例: 3 行のテーブルでの成功 -/
theorem insertSelect_iff_append {α : Type} (sem : α → Semantics Database Table) (n : String)
    (q : α) (row : Row → Row) (db : Database) (pre : Table) (hn : db n = some pre)
    (hrow : ∀ src, sem q db (.success src) → ∀ s ∈ src, row s = s) (O : Outcome Database) :
    (Stmt.insertSelect n q row).Sem sem db O ↔
      ∃ o, UpdateRun (sem q db) .append pre o ∧ O = written db n o := by
  simp only [Stmt.Sem, hn]
  exact exec_iff_updateRun db n (fun src hs o => insertApplied_iff row pre src (hrow src hs) o)
    (fun src h => by obtain ⟨t, ht, _⟩ := h; cases ht) O

/-- 題名: 既存のテーブルがあり、増分クエリの結果の行の列数がそろっていれば、列を並べた INSERT … SELECT の文の意味は、更新方式「追加」の増分実行の意味と同じである

**Dataform が「追加」で送る形の `INSERT INTO T (列) SELECT 列 FROM (<増分クエリ>)` の意味は、
更新モデルの「追加」による増分実行の意味と同じである。** 増分クエリの結果の行がどれも、文に
書かれた `w` 個の列をちょうど持つことが前提である。

変数:
* `sem` — クエリの意味。例: GoogleSQL のクエリの意味
* `n` — 対象のテーブルの名前。例: `mart.sales`
* `q` — 増分クエリ。例: `SELECT … FROM stg.orders WHERE …`
* `w` — 文に書かれた列の数。例: 2
* `db` — 文の前のデータベース。例: `mart.sales` に 2 行あるデータベース
* `pre` — 文の前の対象の行（更新前の状態）。例: その 2 行
* `O` — 文の結果。例: `mart.sales` が 3 行になったデータベースでの成功
* `src` — 増分クエリの結果の行。例: 注文 3 の 1 行
* `s` — その任意の行。例: 注文 3 の行
* `o` — ノードのテーブルについての結果。例: 3 行のテーブルでの成功 -/
theorem insertColumns_iff_append {α : Type} (sem : α → Semantics Database Table) (n : String)
    (q : α) (w : Nat) (db : Database) (pre : Table) (hn : db n = some pre)
    (hsrc : ∀ src, sem q db (.success src) → ∀ s ∈ src, s.length = w) (O : Outcome Database) :
    (Stmt.insertSelect n q (sourceColumns w)).Sem sem db O ↔
      ∃ o, UpdateRun (sem q db) .append pre o ∧ O = written db n o :=
  insertSelect_iff_append sem n q (sourceColumns w) db pre hn
    (fun src hs s hm => sourceColumns_eq_self w s (hsrc src hs s hm)) O

/-- 題名: 既存のテーブルがあり、増分クエリの結果の行の列数がそろっていれば、挿入だけの MERGE の文の意味は、更新方式「追加」の増分実行の意味と同じである

**dbt（BigQuery）が「追加」で送る形の `MERGE … ON (FALSE) WHEN NOT MATCHED THEN INSERT …` の
意味は、更新モデルの「追加」による増分実行の意味と同じである。** 増分クエリの結果の行がどれも、
文に書かれた `w` 個の列をちょうど持つことが前提である。

変数:
* `sem` — クエリの意味。例: GoogleSQL のクエリの意味
* `n` — 対象のテーブルの名前。例: `mart.sales`
* `q` — 増分クエリ。例: `SELECT … FROM stg.orders WHERE …`
* `w` — 文に書かれた列の数。例: 2
* `db` — 文の前のデータベース。例: `mart.sales` に 2 行あるデータベース
* `pre` — 文の前の対象の行（更新前の状態）。例: その 2 行
* `O` — 文の結果。例: `mart.sales` が 3 行になったデータベースでの成功
* `src` — 増分クエリの結果の行。例: 注文 3 の 1 行
* `s` — その任意の行。例: 注文 3 の行
* `o` — ノードのテーブルについての結果。例: 3 行のテーブルでの成功 -/
theorem insertOnlyMerge_iff_append {α : Type} (sem : α → Semantics Database Table) (n : String)
    (q : α) (w : Nat) (db : Database) (pre : Table) (hn : db n = some pre)
    (hsrc : ∀ src, sem q db (.success src) → ∀ s ∈ src, s.length = w) (O : Outcome Database) :
    (Stmt.merge n q (insertOnly (sourceColumns w))).Sem sem db O ↔
      ∃ o, UpdateRun (sem q db) .append pre o ∧ O = written db n o := by
  simp only [Stmt.Sem, hn]
  exact exec_iff_updateRun db n
    (fun src hs o => (insertOnly_applied_iff (sourceColumns w) pre src o).trans
      (insertApplied_iff (sourceColumns w) pre src
        (fun s hm => sourceColumns_eq_self w s (hsrc src hs s hm)) o))
    (fun src h => by obtain ⟨t, ht, _⟩ := h; cases ht) O

/-- 題名: 既存のテーブルと増分クエリの結果の行の列数がそろっていれば、キーで一致した行を更新し一致しない行を挿入する MERGE の文の意味は、更新方式「キーによる更新と追加」の意味と同じである

**テーブルが既にあるとき、Dataform と dbt（BigQuery）が送る形のキーの等値の MERGE 文の意味は、
更新モデルの「キーによる更新と追加」による増分実行の意味と同じである。** 成功の結果（同じ行、
順序を除く）、対象の 1 行にソースの 2 行以上が一致したときの実行時エラー、クエリの失敗、終わら
ない場合のすべてが一致する。更新前の行と増分クエリの結果の行がどれも、文に書かれた `w` 個の
列をちょうど持つことが前提である。

変数:
* `sem` — クエリの意味。例: GoogleSQL のクエリの意味
* `n` — 対象のテーブルの名前。例: `mart.sales`
* `q` — 増分クエリ。例: `SELECT … FROM stg.orders WHERE …`
* `keys` — キーの列の位置。例: 列 0
* `w` — 文に書かれた列の数。例: 2
* `db` — 文の前のデータベース。例: `mart.sales` に 2 行あるデータベース
* `pre` — 文の前の対象の行（更新前の状態）。例: 注文 1・2 の 2 行
* `O` — 文の結果。例: `mart.sales` が 3 行になったデータベースでの成功
* `t` — 更新前の任意の行。例: 注文 1 の行
* `src` — 増分クエリの結果の行。例: 注文 2（新しい内容）と注文 3 の 2 行
* `s` — その任意の行。例: 注文 3 の行
* `o` — ノードのテーブルについての結果。例: 3 行のテーブルでの成功 -/
theorem keyMerge_iff_mergeByKey {α : Type} (sem : α → Semantics Database Table) (n : String)
    (q : α) (keys : List Nat) (w : Nat) (db : Database) (pre : Table) (hn : db n = some pre)
    (hpre : ∀ t ∈ pre, t.length = w)
    (hsrc : ∀ src, sem q db (.success src) → ∀ s ∈ src, s.length = w) (O : Outcome Database) :
    (Stmt.merge n q (keyMerge keys w)).Sem sem db O ↔
      ∃ o, UpdateRun (sem q db) (.mergeByKey keys) pre o ∧ O = written db n o := by
  simp only [Stmt.Sem, hn]
  refine exec_iff_updateRun db n
    (fun src hs o => keyMerge_applied_iff keys w pre src hpre (hsrc src hs) o) (fun src h => ?_) O
  simp only [Updated] at h
  split at h
  · cases h
  · obtain ⟨t, ht, _⟩ := h
    cases ht

/-! ## A whole node: every permitted run is one of the statements -/

/-- The statements of the incremental run of a node, for the update methods with a formal
meaning. For `append` both observed forms are listed (Dataform sends the `INSERT`, dbt the
insert-only `MERGE`); for an update method without a formal meaning there is none.

意味: 増分実行でフレームワークが送る文。更新方式が「追加」なら、Dataform の形
（`INSERT … SELECT`）と dbt の形（`ON FALSE` で挿入だけを行う MERGE）の 2 つ。「キーによる更新と
追加」なら、キーの等値の MERGE 文 1 つ。意味を定めていない方式（その他）には、文を与えない。
`w` は、文に書かれる列の数（既にあるテーブルの列の数）。

例: 方式が「キーによる更新と追加」（キーは列 0）なら、`MERGE T USING (<増分クエリ>) ON T.c₀ = S.c₀
WHEN MATCHED THEN UPDATE SET … WHEN NOT MATCHED THEN INSERT …`。 -/
def incrementalStmts {α : Type} (n : String) (w : Nat) (inc : Incremental α) : List (Stmt α) :=
  match inc.method with
  | .append =>
    [.insertSelect n inc.query (sourceColumns w), .merge n inc.query (insertOnly (sourceColumns w))]
  | .mergeByKey keys => [.merge n inc.query (keyMerge keys w)]
  | .other _ => []

/-- The statements a framework may send for a node on the database `db`: one of them is
sent in a run, depending on the state of the table and on whether the run is a full
refresh.

意味: 入力のデータベース `db` に対する実行で、フレームワークがノードについて送りうる文の一覧。
1 回の実行で送られるのは、このうちの 1 つである。

* table・view（増分の宣言が無い）: 作成のクエリによる `CREATE OR REPLACE TABLE … AS`。ビューも、
  この文で表す: モデルでは、ビューは、実行のときのテーブルに対するクエリの結果で丸ごと置き換え
  られるテーブルである（読まれるたびに評価し直されることは、モデルに無い。フレームワークが実際に
  送る `CREATE OR REPLACE VIEW` の意味は定義していない）。
* 増分更新のノードで、全件更新が許されている: 全件更新のクエリ（別に持たなければ作成のクエリ）に
  よる `CREATE OR REPLACE TABLE … AS`。テーブルがあっても無くても送りうる。
* 増分更新のノードで、テーブルがまだ無い: 作成のクエリによる `CREATE OR REPLACE TABLE … AS`。
* 増分更新のノードで、テーブルがある: 増分実行の文（`incrementalStmts`）。

例: `mart.sales` が既にあり、方式が「追加」、全件更新が許されているなら、`CREATE OR REPLACE
TABLE`（全件更新）と、`INSERT … SELECT` または挿入だけの MERGE（増分実行）。 -/
def nodeStmts {α : Type} (n : String) (w : Nat) (P : NodeProgram α) (db : Database) :
    List (Stmt α) :=
  match P.incremental with
  | none => [.createOrReplaceTableAs n P.create]
  | some inc =>
    (if inc.fullRefresh = .allowed then [.createOrReplaceTableAs n (P.refreshQuery inc)] else []) ++
      (match db n with
        | none => [.createOrReplaceTableAs n P.create]
        | some _ => incrementalStmts n w inc)

/-- 題名: 対応している更新方式のノードで、作成と全件更新のクエリが自分のテーブルに依らず、行の列数がそろっていれば、ノードの意味は、対応する文のどれかを実行した意味と同じである

**ノードの意味（更新モデル）が許す結果は、フレームワークが送りうる文のどれかが許す結果で
あり、逆も成り立つ。** ノードのテーブルについて `nodeSem` が許す結果を書き込んだデータベースの
結果と、`nodeStmts` の文のどれかの意味が許す結果は、一致する。したがって、更新モデルについて
証明した命題は、送られる文が `nodeStmts` のどれであっても、その文の意味について成り立ち、
文の意味が許す結果で、更新モデルが許さないものは無い。

前提（この定理は確かめない。仮定として受け取る）:

* `hsup` — 更新方式に意味が定められている（「追加」か「キーによる更新と追加」）。
* `hself` — 作成のクエリと全件更新のクエリの意味が、自分のテーブルの有無に依らない。
* `hpre` — 既にあるテーブルの行がどれも、文に書かれる `w` 個の列をちょうど持つ。
* `hsrc` — 増分クエリの結果の行がどれも、その `w` 個の列をちょうど持つ。

フレームワークが実際にこれらの文を送ることは、この定理の外にある（信頼境界）。

変数:
* `sem` — クエリの意味。例: GoogleSQL のクエリの意味
* `n` — ノードの名前。例: `mart.sales`
* `w` — 文に書かれる列の数。例: 2
* `P` — ノードの解決済みの定義。例: 作成のクエリと増分クエリを持つ `mart.sales` の定義
* `db` — 入力のデータベース（更新前の状態を含む）。例: `mart.sales` に 2 行あるデータベース
* `inc` — そのノードの増分実行のための宣言。例: 方式「追加」、全件更新は許される
* `q` — 作成のクエリまたは全件更新のクエリ。例: `SELECT … FROM stg.orders`
* `pre` — 更新前のテーブルの行。例: 注文 1・2 の 2 行
* `t` — その任意の行。例: 注文 1 の行
* `src` — 増分クエリの結果の行。例: 注文 3 の 1 行
* `s` — その任意の行。例: 注文 3 の行
* `O` — データベースについての結果。例: `mart.sales` が 3 行になったデータベースでの成功
* `o` — ノードのテーブルについての結果。例: 3 行のテーブルでの成功
* `st` — 送りうる文の 1 つ。例: `INSERT INTO mart.sales … SELECT …` -/
theorem nodeSem_iff_statements {α : Type} (sem : α → Semantics Database Table) (n : String)
    (w : Nat) (P : NodeProgram α) (db : Database)
    (hsup : P.methodSupported = true)
    (hself : ∀ inc, P.incremental = some inc → ∀ q, q = P.create ∨ q = P.refreshQuery inc →
      sem q db = sem q (dropTable db n))
    (hpre : ∀ pre, db n = some pre → ∀ t ∈ pre, t.length = w)
    (hsrc : ∀ inc, P.incremental = some inc → ∀ src, sem inc.query db (.success src) →
      ∀ s ∈ src, s.length = w)
    (O : Outcome Database) :
    (∃ o, nodeSem sem n P db o ∧ O = written db n o) ↔
      ∃ st ∈ nodeStmts n w P db, st.Sem sem db O := by
  cases hi : P.incremental with
  | none =>
    have hnode : nodeSem sem n P db = sem P.create db := by
      funext o
      simp [nodeSem, hi]
    simp only [nodeStmts, hi, hnode, List.mem_singleton, exists_eq_left]
    exact (createOrReplace_iff sem n P.create db O).symm
  | some inc =>
    have hcreate := hself inc hi P.create (Or.inl rfl)
    have hrefresh := hself inc hi (P.refreshQuery inc) (Or.inr rfl)
    have hC : (Stmt.createOrReplaceTableAs n P.create).Sem sem db O ↔
        ∃ o, sem P.create (dropTable db n) o ∧ O = written db n o :=
      createOrReplace_iff_refresh sem n P.create db hcreate O
    have hR : (Stmt.createOrReplaceTableAs n (P.refreshQuery inc)).Sem sem db O ↔
        ∃ o, sem (P.refreshQuery inc) (dropTable db n) o ∧ O = written db n o :=
      createOrReplace_iff_refresh sem n (P.refreshQuery inc) db hrefresh O
    cases hn : db n with
    | none =>
      have hnode : ∀ o, nodeSem sem n P db o ↔
          sem P.create (dropTable db n) o ∨
            (inc.fullRefresh = .allowed ∧ sem (P.refreshQuery inc) (dropTable db n) o) :=
        nodeSem_absent sem n P inc hi db hn
      simp only [nodeStmts, hi, hn, List.mem_append, List.mem_singleton]
      constructor
      · rintro ⟨o, ho, rfl⟩
        rcases (hnode o).1 ho with h | ⟨hf, h⟩
        · exact ⟨_, Or.inr rfl, hC.2 ⟨o, h, rfl⟩⟩
        · exact ⟨_, Or.inl (by simp [hf]), hR.2 ⟨o, h, rfl⟩⟩
      · rintro ⟨st, hst | hst, hsem⟩
        · by_cases hf : inc.fullRefresh = .allowed
          · simp only [hf, ite_true, List.mem_singleton] at hst
            subst hst
            obtain ⟨o, h, rfl⟩ := hR.1 hsem
            exact ⟨o, (hnode o).2 (Or.inr ⟨hf, h⟩), rfl⟩
          · simp [hf] at hst
        · subst hst
          obtain ⟨o, h, rfl⟩ := hC.1 hsem
          exact ⟨o, (hnode o).2 (Or.inl h), rfl⟩
    | some pre =>
      have hnode : ∀ o, nodeSem sem n P db o ↔
          (inc.fullRefresh = .allowed ∧ sem (P.refreshQuery inc) (dropTable db n) o) ∨
            UpdateRun (sem inc.query db) inc.method pre o :=
        nodeSem_existing sem n P inc hi db pre hn
      have hw := hpre pre hn
      have hs := hsrc inc hi
      have hI : (∃ st ∈ incrementalStmts n w inc, st.Sem sem db O) ↔
          ∃ o, UpdateRun (sem inc.query db) inc.method pre o ∧ O = written db n o := by
        cases hm : inc.method with
        | append =>
          simp only [incrementalStmts, hm, List.mem_cons, List.not_mem_nil, or_false]
          constructor
          · rintro ⟨st, rfl | rfl, hsem⟩
            · exact (insertColumns_iff_append sem n inc.query w db pre hn hs O).1 hsem
            · exact (insertOnlyMerge_iff_append sem n inc.query w db pre hn hs O).1 hsem
          · intro h
            exact ⟨_, Or.inl rfl, (insertColumns_iff_append sem n inc.query w db pre hn hs O).2 h⟩
        | mergeByKey keys =>
          simp only [incrementalStmts, hm, List.mem_singleton, exists_eq_left]
          exact keyMerge_iff_mergeByKey sem n inc.query keys w db pre hn hw hs O
        | other name =>
          simp [NodeProgram.methodSupported, NodeProgram.unsupportedMethod, hi, hm] at hsup
      simp only [nodeStmts, hi, hn, List.mem_append]
      constructor
      · rintro ⟨o, ho, rfl⟩
        rcases (hnode o).1 ho with ⟨hf, h⟩ | h
        · exact ⟨_, Or.inl (by simp [hf]), hR.2 ⟨o, h, rfl⟩⟩
        · obtain ⟨st, hst, hsem⟩ := hI.2 ⟨o, h, rfl⟩
          exact ⟨st, Or.inr hst, hsem⟩
      · rintro ⟨st, hst | hst, hsem⟩
        · by_cases hf : inc.fullRefresh = .allowed
          · simp only [hf, ite_true, List.mem_singleton] at hst
            subst hst
            obtain ⟨o, h, rfl⟩ := hR.1 hsem
            exact ⟨o, (hnode o).2 (Or.inl ⟨hf, h⟩), rfl⟩
          · simp [hf] at hst
        · obtain ⟨o, h, rfl⟩ := hI.1 ⟨st, hst, hsem⟩
          exact ⟨o, (hnode o).2 (Or.inr h), rfl⟩

end Flowtract.GoogleSql.Dml
