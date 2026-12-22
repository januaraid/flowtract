import GModel.Early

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
example : ((sub .scalar).run w0 .id (db [[i 2]])).errs = [.manyRows] ∧
    ((sub .scalar).run w0 .id (db [[i 2]])).ok = false := by decide

/-- `IF(x > 0, 0, (subquery with two rows))`: success and failure are both permitted. The
documentation says the error is ignored; the one observed run failed (`bq/`, 49). -/
example : let pos : Expr := .call .lt [.lit (i 0), .col 0]
    let d := (Rel.project [.ite pos (.lit (i 0)) (.col 1)] (sub .scalar (.ite pos (.lit (.bool false)) (.lit (.bool true))))).run
      w0 .id (db [[i 2]])
    d.rows = [[i 0]] ∧ d.ok = true ∧ d.errs = [.manyRows] := by decide

/-! ## A dropped row keeps its possible error under every operator

`x` is 0 and 5, and WHERE drops 0. An operator between the WHERE and the division must not
make the error impossible (`GModel.Early`). -/

def zeroFive : Database := db [[i 0], [i 5]]
def nonZero : Rel := .filter (.call .not [.call .eq [.col 0, .lit (i 0)]]) t
def div100 (e : Expr) : Expr := div (.lit (i 100)) e
def errsOf (q : Rel) (d : Database) : List Err := (q.run w0 .id d).errs

/-- `SELECT DIV(100, x) FROM t WHERE x != 0` -/
example : errsOf (.project [div100 (.col 0)] nonZero) zeroFive = [.divByZero] := by decide
/-- … with `ROW_NUMBER() OVER (ORDER BY x)` beside it. -/
def withWindow : Rel := .project [div100 (.col 0), .col 1] (.window [] [(.col 0, ⟨false⟩)] .rowNumber nonZero)
example : .divByZero ∈ errsOf withWindow zeroFive := by decide
/-- `SELECT DIV(100, x), COUNT(*) FROM t WHERE x != 0 GROUP BY x` -/
def withGroups : Rel := .project [div100 (.col 0), .col 1] (.agg [.col 0] [.countStar] nonZero)
example : .divByZero ∈ errsOf withGroups zeroFive := by decide
/-- … also when no dropped row is aggregated: the key exists before the aggregation. -/
example : .divByZero ∈ (withGroups.run w0 { Choice.id with late := fun _ _ => [], late_sub := fun _ _ => List.nil_sublist _ }
    zeroFive).errs := by decide
/-- `SELECT x, DIV(100, SUM(y)) FROM t WHERE x != 0 GROUP BY x`: the sum of the group of 0 is 0. -/
example : .divByZero ∈ errsOf (.project [.col 0, div100 (.col 1)] (.agg [.col 0] [.sum (.col 1)] nonZero))
    (db [[i 0, i 0], [i 5, i 1]]) := by decide
/-- `SELECT DIV(100, ARRAY_LENGTH(a)) FROM t, UNNEST(a)`: the row with the empty array. -/
example : errsOf (.project [div100 (.call .arrayLength [.col 0])] (.unnest (.col 0) false t))
    (db [[.arr []], [.arr [i 1]]]) = [.divByZero] := by decide
/-- `a JOIN b ON a.x = b.x WHERE DIV(100, a.x) > 1`, with an empty `b`. -/
def withJoin : Rel := .filter (.call .lt [.lit (i 1), div100 (.col 0)])
  (.join .inner 1 1 (.call .eq [.col 0, .col 1]) (.table "a") (.table "b"))
def aOnly : Database := fun n => if n = "a" then some [[i 0]] else if n = "b" then some [] else none
example : errsOf withJoin aOnly = [.divByZero] := by decide

/-- So no verification of these queries is established on these inputs. -/
theorem dropped_rows_refute (post : Table → Prop) :
    ¬ Verified w0 withWindow zeroFive post ∧ ¬ Verified w0 withGroups zeroFive post ∧
      ¬ Verified w0 withJoin aOnly post :=
  ⟨Rel.fails .id (by decide), Rel.fails .id (by decide), Rel.fails .id (by decide)⟩

/-- The reference has the same failure: the division meets the dropped row. -/
example : withWindow.Fault w0 .id zeroFive [] [] := by
  refine .project (e := div100 (.col 0)) (c := [some (i 0), none]) List.mem_cons_self ?_ (by decide)
  exact .window (c := [some (i 0)]) (.filter (.result (r := [i 0]) (by decide)))

/-- Where nothing is dropped, an aggregation adds nothing. -/
example : errsOf (.project [div100 (.col 0)] (.agg [] [.sum (.col 0)] t)) (db [[i 0], [i 5]]) = [] := by decide

/-! ## Aggregates and windows in a branch that is not chosen -/

/-- `SELECT IF(COUNT(*) > 0, 0, SUM(DIV(1, d))) FROM t`: success and failure are both
permitted. The one observed run failed (`bq/`, 70). -/
example : let some? : Expr := .call .lt [.lit (i 0), .col 0]
    let d := (Rel.project [.ite some? (.lit (i 0)) (.col 1)]
      (.agg [] [.countStar, .onlyIf (.ite some? (.lit (.bool false)) (.lit (.bool true))) (.sum (div (.lit (i 1)) (.col 0)))] t)).run
        w0 .id (db [[i 0]])
    d.rows = [[i 0]] ∧ d.ok = true ∧ .divByZero ∈ d.errs := by decide
/-- Chosen, the same aggregate fails for certain. -/
example : ((Rel.agg [] [.onlyIf (.lit (.bool true)) (.sum (div (.lit (i 1)) (.col 0)))] t).run w0 .id (db [[i 0]])).ok = false := by
  decide
/-- The same for a window function: `IF(x = 0, 0, SUM(DIV(1, x)) OVER (PARTITION BY x …))`. -/
example : let zero : Expr := .call .eq [.col 0, .lit (i 0)]
    let d := (Rel.project [.ite zero (.lit (i 0)) (.col 1)]
      (.window [.col 0] [] (.onlyIf (.call .not [zero]) (.sumRows (div (.lit (i 1)) (.col 0)))) t)).run w0 .id zeroFive
    d.rows = [[i 0], [i 0]] ∧ d.ok = true ∧ .divByZero ∈ d.errs := by decide

/-- A limit of the model: `SELECT y FROM (SELECT x, DIV(1, x) AS y FROM t) WHERE x != 0`.
An engine that evaluates the division late succeeds; the model does not permit this success.
A failure is permitted, so no verification is established wrongly. -/
example : let d := (Rel.filter (.call .not [.call .eq [.col 0, .lit (i 0)]])
      (.project [.col 0, div (.lit (i 1)) (.col 0)] t)).run w0 .id zeroFive
    d.ok = false ∧ .divByZero ∈ d.errs := by decide

/-- Two windows of one SELECT order ties independently, also with the same ORDER BY. -/
example : ∃ ch : Choice, ((Rel.window [] [(.col 0, ⟨false⟩)] .rowNumber
    (.window [] [(.col 0, ⟨false⟩)] .rowNumber t)).run w0 ch (db [[i 1, i 5], [i 1, i 6]])).rows =
      [[i 1, i 6, i 2, i 1], [i 1, i 5, i 1, i 2]] :=
  ⟨{ Choice.id with order := fun p l => if p = [1] then l.reverse else l
                    perm := fun p l => by split <;> first | exact List.reverse_perm l | exact .refl _ }, by decide⟩

end Cases.Boundary
