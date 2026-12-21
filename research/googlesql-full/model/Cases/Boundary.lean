import GModel.Laws

/-!
# Boundary cases, computed by the kernel

Finite examples, no proofs about all inputs. They fix the intent of definitions that no
business case uses, and show that permitted sets are neither empty nor single where the
documentation leaves a choice. The same kind of queries is compared with BigQuery (`bq/`).
-/

namespace Cases.Boundary

open GModel

def w0 : World := ⟨0, fun _ _ => .error .raised⟩
def db (t : Table) : Database := fun n => if n = "t" then some t else none
def t : Rel := .table "t"
def div (a b : Expr) : Expr := .call .div [a, b]
def i (x : Int) : Val := .int x

/-! ## Expressions: `FALSE AND e`, `NULL AND e`, `TRUE AND e` with a failing `e` -/

def bad : Expr := .call .eq [div (.lit (i 1)) (.lit (i 0)), .lit (i 1)]
def den (e : Expr) : Val × Bool × List Err := let d := e.den w0 []; (d.val, d.ok, d.errs)

example : den (.and (.lit (.bool false)) bad) = (.bool false, true, [.divByZero]) := by decide
example : den (.and (.lit .null) bad) = (.null, true, [.divByZero]) := by decide
example : den (.and (.lit (.bool true)) bad) = (.null, false, [.divByZero]) := by decide
example : den (.or bad (.lit (.bool true))) = (.bool true, true, [.divByZero]) := by decide
example : den (.ite (.lit .null) bad (.lit (i 2))) = (i 2, true, []) := by decide
example : den (.ifNull (.lit (i 2)) bad) = (i 2, true, []) := by decide
/-- `SAFE.` covers the function, not its argument. -/
example : den (.safe .abs [div (.lit (i 1)) (.lit (i 0))]) = (.null, false, [.divByZero]) := by decide
example : den (.safe .abs [.lit (i int64Min)]) = (.null, true, []) := by decide

/-! ## Order-dependent operators -/

def two : Database := db [[i 1, i 5], [i 1, i 6]]

example : ((Rel.agg [.col 0] [.anyValue (.col 1)] t).run w0 .id two).rows = [[i 1, i 5]] := by decide
example : ((Rel.agg [.col 0] [.anyValue (.col 1)] t).run w0 .rev two).rows = [[i 1, i 6]] := by decide
/-- ANY_VALUE passes over NULL. -/
example : ((Rel.agg [.col 0] [.anyValue (.col 1)] t).run w0 .id (db [[i 1, .null], [i 1, i 5]])).rows = [[i 1, i 5]] := by decide
example : ((Rel.agg [.col 0] [.arrayAgg (.col 1)] t).run w0 .rev (db [[i 1, i 5], [i 1, .null]])).rows =
    [[i 1, .arr [.null, i 5]]] := by decide
example : ((Rel.limit [] 1 t).run w0 .rev two).rows = [[i 1, i 6]] := by decide
/-- GENERATE_UUID per row: different choices, different values. -/
example : ((Rel.volatile t).run w0 .id two).rows = [[i 1, i 5, i 0], [i 1, i 6, i 1]] := by decide

/-! ## Aggregates, windows, outer joins -/

example : ((Rel.agg [] [.min (.col 0), .max (.col 0), .count (.col 0)] t).run w0 .id
    (db [[i 3], [.null], [i (-2)]])).rows = [[i (-2), i 3, i 2]] := by decide
example : ((Rel.window [] [(.col 0, ⟨false⟩)] (.lag (.col 0)) t).run w0 .id (db [[i 2], [.null], [i 1]])).rows =
    [[.null, .null], [i 1, .null], [i 2, i 1]] := by decide
example : ((Rel.window [] [(.col 0, ⟨false⟩)] (.sumRows (.col 1)) t).run w0 .id
    (db [[i 1, i 5], [i 2, .null], [i 3, i 7]])).rows = [[i 1, i 5, i 5], [i 2, .null, i 5], [i 3, i 7, i 12]] := by
  decide
def self : Rel := .join .full 1 1 (.call .eq [.col 0, .col 1]) t (.filter (.call .lt [.lit (i 1), .col 0]) t)
example : (self.run w0 .id (db [[i 1], [i 2], [.null]])).rows = [[i 1, .null], [i 2, i 2], [.null, .null]] := by decide
example : ((Rel.distinct t).run w0 .id (db [[.null], [i 1], [.null]])).rows = [[.null], [i 1]] := by decide

/-! ## Subqueries -/

def sub (k : SubKind) (need : Expr := .lit (.bool true)) : Rel := .apply k need (.filter (.call .eq [.col 0, .col 1]) (.values [[i 1], [i 2], [i 2]])) t
example : ((sub .scalar).run w0 .id (db [[i 1], [i 3]])).rows = [[i 1, i 1], [i 3, .null]] := by decide
example : ((sub .exists).run w0 .id (db [[i 2], [.null]])).rows = [[i 2, .bool true], [.null, .bool false]] := by decide
/-- Two rows in a scalar subquery: the statement cannot succeed. -/
example : ((sub .scalar).run w0 .id (db [[i 2]])).errs = [.manyRows, .manyRows] ∧
    ((sub .scalar).run w0 .id (db [[i 2]])).ok = false := by decide

/-- `IF(x > 0, 0, (subquery with two rows))`: success and failure are both permitted. The
documentation says the error is ignored; the one observed run failed (`bq/`, 49). -/
example : let pos : Expr := .call .lt [.lit (i 0), .col 0]
    let d := (Rel.project [.ite pos (.lit (i 0)) (.col 1)] (sub .scalar (.ite pos (.lit (.bool false)) (.lit (.bool true))))).run
      w0 .id (db [[i 2]])
    d.rows = [[i 0]] ∧ d.ok = true ∧ d.errs = [.manyRows, .manyRows] := by decide

end Cases.Boundary
