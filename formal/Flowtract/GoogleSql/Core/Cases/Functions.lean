import Flowtract.GoogleSql.Core.Lemmas

/-!
# Flowtract.GoogleSql.Core.Cases.Functions — small values that fix the reading of a function

No theorem of the specification says which way DATE_DIFF subtracts: that is the reading of the
documentation. These examples fix, per function, the points at which a slip would go unnoticed:
sign, order of the arguments, first position, NULL, end of the range. The kernel computes
them. They are examples of fidelity, not a guarantee, and their expected values come from the
documentation or from the finite observations recorded under `research/`.
-/

namespace Flowtract.GoogleSql.Core.Cases.Functions

def env : Env := ⟨.ofDay 20809 (by decide), .plain⟩
def w : World := ⟨env, fun _ _ _ => .error .external⟩
def i (n : Int) : Value := .int n
def s (t : String) : Value := .str t
def b (x : Bool) : Value := .bool x
def d (n : Int) : Value := some (.date n)
def nul : Value := none
def arr (xs : List Value) : Value := some (.arr xs)
def fl (x : Float.Model) : Value := some (.float x)
def nan : Float.Model := .div (.ofInt 0) (.ofInt 0)
def negZero : Float.Model := .neg (.ofInt 0)
def app (f : Fn) (vs : List Value) : EDen := .call (f.app env) (vs.map .pure)
def err (e : Err) : EDen := ⟨none, false, [e]⟩

/-! ## Numbers -/

example : app .add [i 7, i (-2)] = .pure (i 5) ∧ app .sub [i 7, i 2] = .pure (i 5) ∧ app .mul [i 7, i (-2)] = .pure (i (-14)) := by decide
example : app .add [i int64Max, i 1] = err .overflow ∧ app .sub [i int64Min, i 1] = err .overflow ∧
    app .mul [i int64Min, i (-1)] = err .overflow ∧ app .add [i 1, nul] = .pure nul := by decide
/-- DIV rounds toward zero. -/
example : app .div [i (-7), i 2] = .pure (i (-3)) ∧ app .div [i 7, i (-2)] = .pure (i (-3)) ∧
    app .div [i (-7), i (-2)] = .pure (i 3) := by decide
example : app .div [i 1, i 0] = err .divByZero ∧ app .div [nul, i 0] = .pure nul ∧
    app .div [i int64Min, i (-1)] = err .overflow := by decide
/-- MOD has the sign of the first argument. -/
example : app .mod [i (-7), i 2] = .pure (i (-1)) ∧ app .mod [i 7, i (-2)] = .pure (i 1) ∧
    app .mod [i 7, i 0] = err .divByZero := by decide
example : app .neg [i 5] = .pure (i (-5)) ∧ app .neg [i int64Min] = err .overflow ∧
    app .abs [i (-5)] = .pure (i 5) ∧ app .abs [i int64Min] = err .overflow ∧ app .abs [nul] = .pure nul := by decide
example : app .fdiv [fl (.ofInt 6), fl (.ofInt 2)] = .pure (fl (.ofInt 3)) ∧
    app .fdiv [fl (.ofInt 1), fl (.ofInt 0)] = err .divByZero ∧ app .toFloat [i 3] = .pure (fl (.ofInt 3)) := by decide

/-! ## Which rows an input table can hold -/

/-- No NULL array and no NULL element, at any depth; a NULL of another type stays possible. -/
example : Row.Stored [arr [i 1, i 2], nul] [.array .int64, .int64] ∧ Row.Stored [arr []] [.array .int64] ∧
    ¬ Row.Stored [nul] [.array .int64] ∧ ¬ Row.Stored [arr [i 1, nul]] [.array .int64] ∧
    ¬ Row.Stored [some (.struct [nul])] [.struct [("xs", .array .int64)]] ∧
    Row.Stored [nul] [.struct [("xs", .array .int64)]] := by decide

/-! ## Comparison and logic -/

example : app .lt [i 1, i 2] = .pure (b true) ∧ app .lt [i 2, i 1] = .pure (b false) ∧ app .lt [i 1, i 1] = .pure (b false) ∧
    app .le [i 1, i 1] = .pure (b true) ∧ app .le [i 2, i 1] = .pure (b false) := by decide
/-- Texts by code points; FALSE before TRUE. -/
example : app .lt [s "a", s "B"] = .pure (b false) ∧ app .lt [s "ab", s "abc"] = .pure (b true) ∧
    app .lt [b false, b true] = .pure (b true) := by decide
example : app .le [b false, b true] = .pure (b true) ∧ app .le [b true, b false] = .pure (b false) ∧
    app .le [s "a", s "b"] = .pure (b true) ∧ app .le [s "b", s "a"] = .pure (b false) ∧
    app .le [s "a", s "a"] = .pure (b true) := by decide
/-- The two zeros are equal; `<=` holds of equal numbers. -/
example : app .eq [fl (.ofInt 0), fl negZero] = .pure (b true) ∧ app .le [fl (.ofInt 0), fl negZero] = .pure (b true) ∧
    app .lt [fl negZero, fl (.ofInt 0)] = .pure (b false) ∧ app .le [fl (.ofInt 1), fl (.ofInt 1)] = .pure (b true) ∧
    app .le [fl (.ofInt 2), fl (.ofInt 1)] = .pure (b false) := by decide
/-- NULL equals nothing; NaN equals and precedes nothing. -/
example : app .eq [nul, nul] = .pure nul ∧ app .eq [i 1, i 1] = .pure (b true) ∧ app .eq [fl nan, fl nan] = .pure (b false) ∧
    app .lt [fl nan, fl (.ofInt 0)] = .pure (b false) := by decide
example : app .not [b true] = .pure (b false) ∧ app .not [nul] = .pure nul ∧ app .isNull [nul] = .pure (b true) ∧
    app .isNull [i 0] = .pure (b false) := by decide
example : app (.is true) [nul] = .pure (b false) ∧ app (.is true) [b true] = .pure (b true) ∧
    app (.is false) [b false] = .pure (b true) ∧ app (.is false) [nul] = .pure (b false) := by decide

/-! ## Texts, dates, arrays, structs -/

example : app .concat [s "a", s "b"] = .pure (s "ab") ∧ app .concat [s "a", nul] = .pure nul ∧
    app .length [s "日本"] = .pure (i 2) := by decide
/-- 20809 is 2026-12-22. -/
example : app (.extract .year) [d 20809] = .pure (i 2026) ∧ app (.extract .month) [d 20809] = .pure (i 12) ∧
    app (.extract .day) [d 20809] = .pure (i 22) := by decide
/-- `DATE_DIFF(a, b, DAY)` is `a - b`. -/
example : app .dateDiff [d 10, d 3] = .pure (i 7) ∧ app .dateAdd [d 10, i 3] = .pure (d 13) ∧
    app .dateAdd [d dateMax, i 1] = err .overflow ∧ app .dateTruncMonth [d 20809] = .pure (d 20788) ∧
    app .currentDate [] = .pure (d 20809) := by decide
/-- OFFSET counts from 0. -/
example : app .offset [arr [i 5, i 6], i 0] = .pure (i 5) ∧ app .offset [arr [i 5, i 6], i 1] = .pure (i 6) ∧
    app .offset [arr [i 5, i 6], i 2] = err .outOfRange ∧ app .offset [arr [i 5], i (-1)] = err .outOfRange := by decide
example : app .arrayLength [arr [i 5, nul]] = .pure (i 2) ∧ app .arrayLength [arr []] = .pure (i 0) ∧
    app .arrayLength [nul] = .pure nul ∧ app (.field 1) [some (.struct [i 5, i 6])] = .pure (i 6) := by decide

/-! ## Expressions -/

def ev (e : Expr) : EDen := e.eval env [] []
def lit (v : Value) : Expr := .lit .int64 v
def boom : Expr := .call .div [lit (i 1), lit (i 0)]
example : ev (.ite (lit nul) (lit (i 1)) (lit (i 2))) = .pure (i 2) ∧ ev (.ite (lit (b true)) (lit (i 1)) boom) = .pure (i 1) := by decide
example : ev (.ifNull (lit nul) (lit (i 2))) = .pure (i 2) ∧ ev (.ifNull (lit (i 1)) boom) = .pure (i 1) := by decide
/-- `SAFE.` hides the error of the function, not one of its arguments. -/
example : ev (.safe .div [lit (i 1), lit (i 0)]) = .pure nul ∧ (ev (.safe .abs [boom])).errs = [.divByZero] := by decide
example : (ev (.conn false [lit (b true), lit nul])).val = nul ∧ (ev (.conn false [lit nul, lit (b false)])).val = b false ∧
    (ev (.conn true [lit (b false), lit nul])).val = nul ∧ (ev (.conn true [lit nul, lit (b true)])).val = b true := by decide

/-! ## Order -/

/-- NULL, then NaN, then the numbers; descending is the reverse. -/
example : nul.le (i int64Min) = true ∧ (i int64Min).le nul = false ∧ nul.le (fl nan) = true ∧
    (fl nan).le (fl (.ofInt (-5))) = true ∧ (fl (.ofInt (-5))).le (fl nan) = false ∧
    (fl (.ofInt (-5))).le (fl (.ofInt 3)) = true ∧ (fl (.ofInt 3)).le (fl (.ofInt (-5))) = false ∧
    (b false).le (b true) = true ∧ (b true).le (b false) = false ∧ (s "a").le (s "b") = true ∧ (s "b").le (s "a") = false ∧
    (d 1).le (d 2) = true ∧ (d 2).le (d 1) = false := by decide
example : keyLe { desc := true } (i 1) nul = true ∧ keyLe { desc := true } nul (i 1) = false ∧ keyLe { desc := true } (i 2) (i 1) = true := by decide

/-! ## Aggregates, windows and rows, on the plain choice of the engine -/

def rows (t : Table) (q : Rel) : Table := (q.run w (fun n => if n = "t" then some t else none) .plain).rows
def t : Rel := .scan "t"
def agg (f : AggFn) : Rel := .agg [] [⟨f, [.col 0]⟩] t
def win (f : WinFn) (desc : Bool) : Rel := .project [.col 0, .col 1] (.window [] [(.col 0, ⟨desc, false⟩)] f [.col 0] t)
def some3 : Table := [[i 2], [nul], [i 1]]

/-- Aggregates skip NULL, COUNT(*) and ARRAY_AGG do not. -/
example : rows some3 (agg .min) = [[i 1]] ∧ rows some3 (agg .max) = [[i 2]] ∧ rows some3 (agg .sum) = [[i 3]] ∧
    rows some3 (agg .count) = [[i 2]] ∧ rows some3 (.agg [] [⟨.countStar, []⟩] t) = [[i 3]] ∧
    rows some3 (agg .arrayAgg) = [[arr [i 2, nul, i 1]]] ∧ rows [[nul], [i 4]] (agg .anyValue) = [[i 4]] ∧
    rows [[i 1], [i 1], [nul]] (agg .countDistinct) = [[i 1]] := by decide
/-- Over no row: NULL, or 0 for a count. -/
example : rows [] (agg .min) = [[nul]] ∧ rows [] (agg .sum) = [[nul]] ∧ rows [] (agg .count) = [[i 0]] ∧
    rows [] (agg .arrayAgg) = [[nul]] ∧ rows [] (.agg [.col 0] [⟨.countStar, []⟩] t) = [] := by decide
/-- NULL first ascending, last descending; ROW_NUMBER from 1; LAG and LEAD by one row. -/
example : rows some3 (win .rowNumber false) = [[nul, i 1], [i 1, i 2], [i 2, i 3]] ∧
    rows some3 (win .rowNumber true) = [[i 2, i 1], [i 1, i 2], [nul, i 3]] ∧
    rows some3 (win .lag false) = [[nul, nul], [i 1, nul], [i 2, i 1]] ∧
    rows some3 (win .lead false) = [[nul, i 1], [i 1, i 2], [i 2, nul]] ∧
    rows some3 (win .sumRows false) = [[nul, nul], [i 1, i 1], [i 2, i 3]] := by decide
example : rows some3 (.limit [(.col 0, ⟨true, false⟩)] 2 t) = [[i 2], [i 1]] ∧ rows some3 (.limit [(.col 0, ⟨false, false⟩)] 2 t) = [[nul], [i 1]] ∧
    rows [[i 1], [nul], [i 1], [nul]] (.distinct t) = [[i 1], [nul]] ∧ rows [[i 1]] (.union t t) = [[i 1], [i 1]] := by decide
/-- UNNEST gives element and position from 0; a LEFT JOIN keeps the row of an empty array. -/
example : rows [[arr [i 5, i 6]], [arr []]] (.project [.col 1, .col 2] (.unnest (.col 0) false t)) = [[i 5, i 0], [i 6, i 1]] ∧
    rows [[arr []], [nul]] (.project [.col 1, .col 2] (.unnest (.col 0) true t)) = [[nul, nul], [nul, nul]] := by decide
/-- NULL keys form one group, and join with nothing. -/
example : rows [[nul], [i 1], [nul]] (.agg [.col 0] [⟨.countStar, []⟩] t) = [[nul, i 2], [i 1, i 1]] ∧
    rows [[nul], [i 1]] (.join .inner 1 1 (.call .eq [.col 0, .col 1]) t t) = [[i 1, i 1]] ∧
    rows [[nul]] (.join .left 1 1 (.call .eq [.col 0, .col 1]) t t) = [[nul, nul]] ∧
    rows [[nul]] (.join .full 1 1 (.call .eq [.col 0, .col 1]) t t) = [[nul, nul], [nul, nul]] := by decide
/-- EXISTS is TRUE if the subquery has a row, whatever is in it. A scalar subquery without a
row is NULL. -/
example : rows [[nul]] (.apply .exists 1 t t) = [[nul, b true]] ∧
    rows [[i 1]] (.apply .exists 1 (.filter (.call .lt [.outer 0, .col 0]) t) t) = [[i 1, b false]] ∧
    rows [[i 1]] (.apply .scalar 1 (.filter (.call .lt [.outer 0, .col 0]) t) t) = [[i 1, nul]] ∧
    rows [[i 1]] (.apply .scalar 1 t t) = [[i 1, i 1]] := by decide
/-- STRING_AGG and ARRAY_AGG in an order. -/
example : rows [[s "b"], [nul], [s "a"]] (.agg [] [⟨.stringAgg "," none [{ desc := false }], [.col 0, .col 0]⟩] t) = [[s "a,b"]] ∧
    rows [[i 1], [i 3], [i 2]] (.agg [] [⟨.arrayAggBy (some 2) [{ desc := true }], [.col 0, .col 0]⟩] t) = [[arr [i 3, i 2]]] := by decide
/-- LIMIT counts the values STRING_AGG joins, without the NULLs; ARRAY_AGG counts the NULLs too. -/
example : rows [[nul, i 1], [s "a", i 2], [s "b", i 3], [s "c", i 4]]
      (.agg [] [⟨.stringAgg "," (some 2) [{ desc := false }], [.col 0, .col 1]⟩, ⟨.arrayAggBy (some 2) [{ desc := false }], [.col 0, .col 1]⟩] t) =
    [[s "a,b", arr [nul, s "a"]]] := by decide
/-- The two zeros are one value in an order: the next key decides. -/
example : rows [[fl (.ofInt 0), i 2], [fl negZero, i 1]]
      (.agg [] [⟨.arrayAggBy none [{ desc := false }, { desc := false }], [.col 1, .col 0, .col 1]⟩] t) = [[arr [i 1, i 2]]] ∧
    rows [[fl negZero, i 2], [fl (.ofInt 0), i 1]]
      (.agg [] [⟨.arrayAggBy none [{ desc := false }, { desc := false }], [.col 1, .col 0, .col 1]⟩] t) = [[arr [i 1, i 2]]] := by decide

end Flowtract.GoogleSql.Core.Cases.Functions
