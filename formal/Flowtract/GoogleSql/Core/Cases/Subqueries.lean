import Flowtract.GoogleSql.Core.Lemmas

/-!
# Flowtract.GoogleSql.Core.Cases.Subqueries — a subquery that no row asks for

A subquery that does not use its outer row is evaluated once, whether or not there is an outer
row. BigQuery was seen to fail with "more than one row" where the outer table is empty, where
the join above has no match, and where a condition outside drops the row (finite observations,
`research/`). `Rel.Fault.manyRowsAlone` states it in the reference, `Den.apply` computes it.

A subquery with a condition on its outer row keeps no row without one and does not fail so
(`Rel.waits`), as observed.

Refused although no failure was seen, since nothing says that it cannot happen: the subquery in
a branch of IF that is not taken, in a column nobody reads, and under LIMIT 0.
-/

namespace Flowtract.GoogleSql.Core.Cases.Subqueries

def i (n : Int) : Value := .int n
def w : World := ⟨⟨0, by decide⟩, fun _ _ _ => .error .external⟩
/-- `t(k)`, `u(k, x)`. -/
def db (t u : Table) : Database := fun n => if n = "t" then some t else if n = "u" then some u else none
/-- `u` with two rows of the key 1. -/
def two : Table := [[i 1, i 1], [i 1, i 2]]
def errs (q : Rel) (t u : Table) : List Err := (q.run w (db t u) .plain).errs
/-- `(SELECT x FROM u)` for every row of `q` with `n` columns. -/
def value (n : Nat) (q : Rel) : Rel := .apply .scalar n (.project [.col 1] (.scan "u")) q
def key (n : Int) : Expr := .call .eq [.col 0, .lit .int64 (i n)]

/-- `SELECT (SELECT x FROM u) FROM t` over an empty `t`; with one row in `u` it is fine. -/
example : errs (.project [.col 1] (value 1 (.scan "t"))) [] two = [.manyRows] ∧
    errs (.project [.col 1] (value 1 (.scan "t"))) [] [[i 1, i 1]] = [] := by decide
/-- `SELECT k FROM t WHERE k = (SELECT x FROM u)` over an empty `t`. -/
example : errs (.project [.col 0] (.filter (.call .eq [.col 0, .col 1]) (value 1 (.scan "t")))) [] two = [.manyRows] := by decide
/-- Above a join without a match. -/
example : Err.manyRows ∈ errs (value 3 (.join .inner 1 2 (.call .eq [.col 0, .col 1]) (.scan "t") (.scan "u"))) [[i 5]] two := by decide
/-- The outer row is dropped: by a condition below the subquery, and by one outside. -/
example : Err.manyRows ∈ errs (value 1 (.filter (key 2) (.scan "t"))) [[i 1]] two ∧
    Err.manyRows ∈ errs (.filter (key 2) (value 1 (.scan "t"))) [[i 1]] two := by decide
/-- An error inside, over an empty `t`: `(SELECT DIV(1, x - 1) FROM u)`; so also in ARRAY(…). -/
def inside : Rel := .project [.call .div [.lit .int64 (i 1), .call .sub [.col 1, .lit .int64 (i 1)]]] (.scan "u")
example : Err.divByZero ∈ errs (.apply .scalar 1 inside (.scan "t")) [] [[i 1, i 1]] ∧
    Err.divByZero ∈ errs (.apply .scalar 1 (.agg [] [⟨.arrayAgg, [.col 0]⟩] inside) (.scan "t")) [] two ∧
    Err.divByZero ∈ errs (.apply .exists 1 inside (.scan "t")) [] two := by decide
/-- EXISTS and ARRAY(…) have no limit of rows. -/
example : errs (.apply .exists 1 (.scan "u") (.scan "t")) [] two = [] ∧
    errs (.apply .scalar 1 (.agg [] [⟨.arrayAgg, [.col 1]⟩] (.scan "u")) (.scan "t")) [] two = [] := by decide

/-- `(SELECT x FROM u WHERE u.k = t.k)`: no row without an outer row. -/
def lookup : Rel := .project [.col 1] (.filter (.call .eq [.col 0, .outer 0]) (.scan "u"))
example : lookup.waits = true ∧ errs (.apply .scalar 1 lookup (.scan "t")) [] two = [] ∧
    errs (.apply .scalar 1 lookup (.scan "t")) [[i 1]] two ≠ [] := by decide
/-- The condition decides without the outer row, so the subquery does not wait for it:
`WHERE u.k = 1 OR u.k = t.k`. -/
def either : Rel := .project [.col 1] (.filter (.conn true [key 1, .call .eq [.col 0, .outer 0]]) (.scan "u"))
example : either.waits = false ∧ errs (.apply .scalar 1 either (.scan "t")) [] two = [.manyRows] := by decide

/-- On the safe side: a branch that is not taken, an unread column, LIMIT 0. -/
example : Err.manyRows ∈ errs (.project [.ite (key 2) (.col 1) (.col 0)] (value 1 (.scan "t"))) [[i 1]] two ∧
    Err.manyRows ∈ errs (.project [.col 0] (value 1 (.scan "t"))) [[i 1]] two ∧
    Err.manyRows ∈ errs (.limit [] 0 (value 1 (.scan "t"))) [[i 1]] two := by decide

/-- An expression over no row is not evaluated: `SELECT DIV(1, 0) FROM t`. -/
example : errs (.project [.call .div [.lit .int64 (i 1), .lit .int64 (i 0)]] (.scan "t")) [] [] = [] := by decide

/-- The condition on the column's own table is evaluated before the join. -/
example : Err.divByZero ∈ errs (.filter (.conn false [.call .eq [.col 0, .col 1],
    .call .lt [.lit .int64 (i 0), .call .div [.lit .int64 (i 1), .col 1]]])
    (.join .inner 1 2 (.lit .bool (some (.bool true))) (.scan "t") (.scan "u"))) [[i 1]] [[i 0, i 0], [i 1, i 0]] := by decide

end Flowtract.GoogleSql.Core.Cases.Subqueries
