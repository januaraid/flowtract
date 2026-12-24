import Flowtract.Obligation
import Flowtract.GoogleSql.Core.Several

/-!
# Flowtract.Verify.TypedNode — a typed node keeps the schema of its table

`Pipeline.nodeSem_keeps` says that a node keeps what holds of every row of its table if its queries give such
rows. Here the queries are plans of the core, and what they give follows from their types
(`Rel.answer_typed`, `Rel.answer_stored`). The product has no path for incremental nodes; for a node without an incremental
part the core states the same directly (`Closure.run_stored`).
-/

namespace Flowtract.Verify

open GoogleSql.Core Pipeline

/-- 意味: 1 つの文に許される結果。エンジンの選択のどれかで文を実行し、結果を列の型 `cols` のテーブルとして書いたときの内容（行の順は
問わない）か、そのとき起こりうる失敗。 -/
def statementSem (w : World) (node : String) (q : Statement) : Semantics Database Table
  | db, .success t => ∃ ch, (q.query.answer q.cols w db ch node).ok = true ∧ (q.query.answer q.cols w db ch node).rows.Perm t
  | db, .failure => ∃ ch, (q.query.answer q.cols w db ch node).errs ≠ []
  | _, .divergence => False

/-- 意味: 文の列の型。実行計画に、宣言された契約とテーブルの型の表 `cat` のもとで、文が述べる列の型が付くときだけ決まる。 -/
def statementType (contracts : List GoogleSql.Core.Contract) (cat : Catalog) (q : Statement) : Option (List SqlType) :=
  if q.query.type? { tables := cat, contracts := contracts } [] = some q.cols then some q.cols else none

/-- 題名: 型の付いたノードの 1 回の実行では、入力のテーブルと既にあるテーブルが列の型に合っていれば、実行の後のテーブルも同じ列の型に合う

**A typed node keeps the schema of its table**, whichever run it is: first creation, full refresh or incremental run.
What is said of the rows is `Row.Stored`: values of the types of the columns, as a table can hold them (no NULL array, no
array with a NULL element). It is said of the rows before the run and of those after it, so the statement applies again to
the next run.

変数:
* `w` — 実行日と、外部の処理の答え。例: 外部の処理を呼ばないノードの、任意の世界
* `contracts` — 宣言された契約。例: なし
* `cat` — ノードが読めるテーブルの列の型の表。例: `raw.orders` は INT64 の 2 列
* `n` — ノードの名前。例: `mart.orders_current`
* `P` — ノードの定義。例: 作成のクエリと、方式「追加」の増分クエリ
* `s` — ノードの出力の列の型の並び。例: INT64 の 2 列
* `db` — 入力のデータベース（更新前の状態を含む）
* `t` — 実行の後のこのノードのテーブル -/
theorem typedNode_keeps_schema {w : World} {contracts : List GoogleSql.Core.Contract} (hw : w.Conforms contracts) {cat : Catalog} {n : String}
    {P : NodeProgram Statement} {s : List SqlType} {db : Database}
    (hfit : Decls.Fits { tables := cat, contracts := contracts } db) (hown : cat n = none)
    (hty : typeNode (statementType contracts) cat n P = .ok s) (hm : P.methodSupported = true)
    (hpre : ∀ pre, db n = some pre → ∀ r ∈ pre, r.Stored s) {t : Table}
    (h : nodeSem (statementSem w n) n P db (.success t)) : ∀ r ∈ t, r.Stored s := by
  have typed : ∀ {cat' : Catalog} {db' : Database} {q : Statement} {u : Table},
      Decls.Fits { tables := cat', contracts := contracts } db' → statementType contracts cat' q = some s →
      statementSem w n q db' (.success u) → ∀ r ∈ u, r.Stored s := by
    intro cat' db' q u hf hq hs r hr
    obtain ⟨ch, -, hp⟩ := hs
    unfold statementType at hq
    split at hq
    · rename_i ht
      cases hq
      exact ⟨Rel.answer_typed (D := { tables := cat', contracts := contracts }) hw hf ht r (hp.mem_iff.2 hr), Rel.answer_stored r (hp.mem_iff.2 hr)⟩
    · cases hq
  have hdrop : Decls.Fits { tables := cat, contracts := contracts } (dropTable db n) := by
    intro m ts hm'
    have hne : m ≠ n := fun e => by subst e; simp [hown] at hm'
    simpa [dropTable, withPre, hne] using hfit m ts hm'
  obtain ⟨hc, hi⟩ := (typeNode_ok_iff _ _ _ _ _).1 hty
  refine nodeSem_keeps (statementSem w n) n P db ?_ ?_ ?_ hm hpre t h
  · intro u hu
    split at hu
    · exact typed hdrop hc hu
    · exact typed hfit hc hu
  · intro inc hinc u hu
    have := (hi inc hinc).2
    unfold refreshTyped at this
    unfold NodeProgram.refreshQuery at hu
    cases hr : inc.refresh with
    | none => rw [hr] at hu; exact typed hdrop hc hu
    | some q => rw [hr] at hu this; exact typed hdrop (by simpa using this) hu
  · intro inc pre hinc hp u hu
    have := (hi inc hinc).1
    unfold incrementalTyped at this
    have hq : statementType contracts (cat.set n s) inc.query = some s := by
      simp only [Bool.and_eq_true, beq_iff_eq] at this
      exact this.1
    refine typed ?_ hq hu
    intro m ts hm'
    simp only [Catalog.set] at hm'
    split at hm'
    · rename_i e; cases hm'; exact ⟨pre, e ▸ hp, hpre pre hp⟩
    · exact hfit m ts hm'

end Flowtract.Verify
