import Flowtract.GoogleSql.Core.SeveralTables

/-!
# Flowtract.GoogleSql.Core.VectorSearch — what the documentation says of the rows of `VECTOR_SEARCH`

A call of `VECTOR_SEARCH` that no contract of the project fits gets a contract Flowtract makes from the shape of the call
(`Translate.ContractDecl.made`). It says what the reference page of the function says of the rows, and nothing else (page "Search functions",
`VECTOR_SEARCH`, "Output", read on 2026-12-28):

* a row has the columns `query`, a STRUCT with all columns of a row of the query table, `base`, a STRUCT with all columns of a row of the base table, and `distance`;
* "each query row yields `top_k` rows, 10 by default"; a negative `top_k` gives all rows.

**Not said**, on purpose: that the rows are the nearest ones (a search that uses an index is approximate), that a query row gives as many rows as `top_k`, anything
about `distance`, that equal calls give equal rows, and that a call succeeds.
-/

namespace Flowtract.GoogleSql.Core

/-- 意味: `VECTOR_SEARCH` の呼び出しで、検索の 1 行に対する結果の行数の上限。`top_k` を渡さなければ 10、1 以上の定数なら、その値。
0 以下、NULL、整数でない値については、上限を述べない。`options` は、定数の引数の名前、`consts` は、その値で、同じ順に並ぶ。 -/
def topKOf (options : List String) (consts : Row) : Option Nat :=
  match (options.zip consts).find? (·.1 = "top_k") with
  | none => some 10
  | some (_, some (.int k)) => if 1 ≤ k then some k.toNat else none
  | _ => none

namespace Clause

/-- 意味: `VECTOR_SEARCH` の結果の行について、参照文書が述べること。どの行も、検索の表の行 1 つと、探される表の行 1 つの組であり、検索の 1 行に対する行は、
多くても `top_k` 行。`widths` は、渡す表のそれぞれの列の数で、探される表が先に並ぶ。最も近い行であること、行数の下限、距離の値は、述べない。 -/
def searched (widths : List Nat) (options : List String) : Args → Table → Prop := fun a t =>
  rowsPaired widths 1 0 a t ∧ ∀ k, topKOf options a.consts = some k → atMostPerRow widths 1 k a t

end Clause

/-- 題名: `VECTOR_SEARCH` の結果の行数は、検索の表の、同じ内容の行 1 つにつき、`top_k` 行を超えない

変数:
* `widths` — 渡す表のそれぞれの列の数
* `options` — 定数の引数の名前
* `a` — 引数
* `t` — 結果
* `x` — 検索の表の行
* `k` — `top_k` -/
theorem searched_bound {widths : List Nat} {options : List String} {a : Args} {t : Table} (h : Clause.searched widths options a t) {k : Nat}
    (hk : topKOf options a.consts = some k) {x : Row} (hx : x ∈ a.table widths 1) :
    t.countP (fun r => r[0]? = some (some (.struct x))) ≤ (a.table widths 1).count x * k := h.2 k hk x hx

end Flowtract.GoogleSql.Core
