import Flowtract.GoogleSql.Core.SeveralTables
import Flowtract.GoogleSql.Ground

/-!
# Flowtract.GoogleSql.Core.VectorSearch — what the documentation says of the rows of `VECTOR_SEARCH`

A call of `VECTOR_SEARCH` that no contract of the project fits gets a contract Flowtract makes from the shape of the call
(`Translate.ContractDecl.made`). It says what the reference page of the function says of the rows, and nothing else (page "Search functions",
`VECTOR_SEARCH`, "Output", read on 2026-12-28):

* a row has the columns `query`, a STRUCT with all columns of a row of the query table, `base`, a STRUCT with all columns of a row of the base table, and `distance`;
* a row of the query table gives `top_k` rows, 10 by default; a negative `top_k` gives all rows.

* a call that gives one value (`query_value`) in place of the query table has the columns `base` and `distance` only, and gives up to `top_k` rows in all.

BigQuery takes a `top_k` only as a literal or a query parameter (observed: a script variable is refused), so its value stands in the statement.

**Not said**, on purpose: that the rows are the nearest ones (a search that uses an index is approximate), that a query row gives as many rows as `top_k`, anything
about `distance`, that equal calls give equal rows, and that a call succeeds.
-/

namespace Flowtract.GoogleSql.Core

/-- 意味: `top_k` を渡さない呼び出しの、`top_k` の値と、その根拠。 -/
def defaultTopK : Grounded Nat where
  rule := 10
  grounds := [.states "search_functions#vector_search"]

/-- 意味: `VECTOR_SEARCH` の呼び出しで、検索の 1 行に対する結果の行数の上限。`top_k` を渡さなければ 10、1 以上の定数なら、その値。
0 以下、NULL、整数でない値については、上限を述べない。ページは、負の値ではすべての行が返ると述べ、0 と NULL については何も述べない。`options` は、定数の引数の名前、`consts` は、その値で、同じ順に並ぶ。 -/
def topKOf (options : List String) (consts : Row) : Option Nat :=
  match (options.zip consts).find? (·.1 = "top_k") with
  | none => some defaultTopK.rule
  | some (_, some (.int k)) => if 1 ≤ k then some k.toNat else none
  | _ => none

namespace Clause

/-- 意味: `VECTOR_SEARCH` の結果の行について前提とすることと、その根拠。 -/
def searchedRule : Grounded (List Nat → List String → Args → Table → Prop) where
  rule := fun widths options a t => rowsPaired widths 1 0 a t ∧ ∀ k, topKOf options a.consts = some k → atMostPerRow widths 1 k a t
  grounds := [.states "search_functions#vector_search",
    .seen "two equal rows of the query table: each gets its own rows (4 for a top_k of 2); a top_k of 0 gives no row, a NULL as many as 10 allows",
    .conservative "the page does not say that a call succeeds, nor how a search with an index differs from an exact one: a call may fail, and nothing is said of the nearest rows, of a least number of rows and of the distance"]

/-- 意味: `VECTOR_SEARCH` の結果の行について、参照文書が述べること。どの行も、検索の表の行 1 つと、探される表の行 1 つの組であり、検索の 1 行に対する行は、
多くても `top_k` 行。`widths` は、渡す表のそれぞれの列の数で、探される表が先に並ぶ。最も近い行であること、行数の下限、距離の値は、述べない。 -/
def searched (widths : List Nat) (options : List String) : Args → Table → Prop := searchedRule.rule widths options

/-- 意味: 検索の行を 1 つの値（`query_value`）で渡す `VECTOR_SEARCH` の結果の行について前提とすることと、その根拠。 -/
def searchedValueRule : Grounded (List Nat → List String → Args → Table → Prop) where
  rule := fun widths options a t => rowsTaken widths 0 a t ∧ ∀ k, topKOf options a.consts = some k → t.length ≤ k
  grounds := [.states "search_functions#vector_search",
    .conservative "the page does not say that a call succeeds, what a NULL value gives, nor that a row of the base table comes back once at most: a call may fail, and nothing is said of the nearest rows, of a least number of rows, of repeated rows and of the distance"]

/-- 意味: 検索の行を 1 つの値で渡す `VECTOR_SEARCH` の結果の行について、参照文書が述べること。どの行も、探される表の行 1 つであり、結果の全体は、多くても `top_k` 行。`widths` は、
探される表の列の数だけの並び。 -/
def searchedValue (widths : List Nat) (options : List String) : Args → Table → Prop := searchedValueRule.rule widths options

end Clause

/-- 題名: `VECTOR_SEARCH` の結果のどの行も、渡した検索の表の行 1 つと、渡した探される表の行 1 つの組であり、検索の表の同じ内容の行 1 つにつき、`top_k` 行を超えない

**About the tables that are handed over**: which of the two is which is part of what is proved.

述べていないこと: 最も近い行であること、行数の下限、距離の値、呼び出しが成功すること。

変数:
* `ts`、`us` — 探される表と検索の表の、列の型
* `B`、`Q` — 渡した、探される表と検索の表
* `options` — 定数の引数の名前
* `a` — 外部の処理が受け取る引数
* `t` — 結果
* `x` — 検索の表の行
* `k` — `top_k` -/
theorem searched_rows {ts us : List SqlType} {B Q : Table} {options : List String} {a : Args} {t : Table}
    (hB : ∀ r ∈ B, r.length = ts.length) (hQ : ∀ r ∈ Q, r.length = us.length) (ha : a.rows.Perm (Form.unite 0 0 [ts, us] [B, Q]))
    (h : Clause.searched ([ts, us].map (·.length)) options a t) :
    (∀ r ∈ t, ∃ x ∈ Q, ∃ y ∈ B, r[0]? = some (some (.struct x)) ∧ r[1]? = some (some (.struct y))) ∧
      ∀ k, topKOf options a.consts = some k → ∀ x ∈ Q, t.countP (fun r => r[0]? = some (some (.struct x))) ≤ Q.count x * k := by
  have hw : ∀ (k : Nat) (u : Table) (vs : List SqlType), [B, Q][k]? = some u → [ts, us][k]? = some vs → ∀ r ∈ u, r.length = vs.length := by
    intro k u vs h1 h2
    match k, h1, h2 with
    | 0, h1, h2 => cases h1; cases h2; exact hB
    | 1, h1, h2 => cases h1; cases h2; exact hQ
    | _ + 2, h1, _ => simp at h1
  have b := Args.table_unite (j := 0) (t := B) rfl hw ha rfl
  have q := Args.table_unite (j := 1) (t := Q) rfl hw ha rfl
  refine ⟨fun r hr => ?_, fun k hk x hx => ?_⟩
  · obtain ⟨x, hx, y, hy, h1, h2⟩ := h.1 r hr
    exact ⟨x, q.mem_iff.1 hx, y, b.mem_iff.1 hy, h1, h2⟩
  · have := h.2 k hk x (q.mem_iff.2 hx)
    rwa [q.count_eq] at this

/-- 題名: 検索の行を 1 つの値で渡す `VECTOR_SEARCH` の結果のどの行も、渡した探される表の行 1 つであり、結果の全体は `top_k` 行を超えない

述べていないこと: 最も近い行であること、行数の下限、同じ行が 2 度返らないこと、距離の値、呼び出しが成功すること。

変数:
* `ts` — 探される表の、列の型
* `B` — 渡した、探される表
* `options` — 定数の引数の名前
* `a` — 外部の処理が受け取る引数
* `t` — 結果
* `k` — `top_k` -/
theorem searched_value_rows {ts : List SqlType} {B : Table} {options : List String} {a : Args} {t : Table}
    (hB : ∀ r ∈ B, r.length = ts.length) (ha : a.rows.Perm (Form.unite 0 0 [ts] [B])) (h : Clause.searchedValue ([ts].map (·.length)) options a t) :
    (∀ r ∈ t, ∃ y ∈ B, r[0]? = some (some (.struct y))) ∧ ∀ k, topKOf options a.consts = some k → t.length ≤ k := by
  have hw : ∀ (k : Nat) (u : Table) (vs : List SqlType), [B][k]? = some u → [ts][k]? = some vs → ∀ r ∈ u, r.length = vs.length := by
    intro k u vs h1 h2
    match k, h1, h2 with
    | 0, h1, h2 => cases h1; cases h2; exact hB
    | _ + 1, h1, _ => simp at h1
  have b := Args.table_unite (j := 0) (t := B) rfl hw ha rfl
  refine ⟨fun r hr => ?_, h.2⟩
  obtain ⟨y, hy, h1⟩ := h.1 r hr
  exact ⟨y, b.mem_iff.1 hy, h1⟩

end Flowtract.GoogleSql.Core
