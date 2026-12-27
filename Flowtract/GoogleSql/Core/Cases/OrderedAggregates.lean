import Flowtract.GoogleSql.Core.Order
import Flowtract.GoogleSql.Core.Lemmas

/-!
# Flowtract.GoogleSql.Core.Cases.OrderedAggregates — ORDER BY inside an aggregate

    SELECT order_id, ARRAY_AGG(status ORDER BY updated_on DESC LIMIT 1), STRING_AGG(status, '>' ORDER BY updated_on)
    FROM t GROUP BY order_id

Computed: with different dates both columns are fixed, whatever order the engine reads the rows
in; with equal dates they are not.
-/

namespace Flowtract.GoogleSql.Core.Cases.OrderedAggregates

/-- `order_id`, `updated_on`, `status`. -/
def decls : Decls := { tables := fun n => if n = "t" then some [.int64, .date, .string] else none }
def query : Rel := .agg [.col 0]
  [⟨.arrayAggBy (some 1) [{ desc := true }], [.col 2, .col 1]⟩, ⟨.stringAgg ">" none [{ desc := false }], [.col 2, .col 1]⟩] (.scan "t")

example : query.type? decls [] = some [.int64, .array .string, .string] := by decide

def version (d : Int) (s : String) : Row := [Value.int 1, some (.date d), some (.str s)]
def table (rows : List Row) : Database := fun n => if n = "t" then some rows else none
def world : World := ⟨⟨.ofDay 0 (by decide), .plain⟩, fun _ _ _ => .error .external⟩
/-- The engine reads every list backwards. -/
def back : Choice := .node { order := fun _ => { run := List.reverse, perm := List.reverse_perm } } fun _ => .plain

/-- 題名: 日付が違えば、読む順序によらず、最新の状態と履歴が決まる -/
theorem fixed : ∀ ch ∈ [Choice.plain, back],
    (query.run world (table [version 5 "paid", version 3 "new"]) ch).rows =
      [[Value.int 1, some (.arr [some (.str "paid")]), some (.str "new>paid")]] := by decide

/-- 題名: 日付が同じなら、読む順序によって結果が変わる -/
theorem tied : (query.run world (table [version 5 "paid", version 5 "new"]) .plain).rows ≠
    (query.run world (table [version 5 "paid", version 5 "new"]) back).rows := by decide

end Flowtract.GoogleSql.Core.Cases.OrderedAggregates
