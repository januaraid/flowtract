import Shop.Snap.Plan
import Flowtract.GoogleSql.Core.Merge.Forms

/-! The MERGE of the snapshot, as `Merge.Shape` reads it, and its rules. -/

namespace Shop.Snap.ProofAux
open Flowtract Flowtract.GoogleSql.Core Flowtract.Verify

section
abbrev is' (i : Nat) (s : String) : Expr := .call .eq [.col i, lit s]
abbrev n' (i : Int) : Expr := .lit .int64 (some (.int i))
abbrev pick (i j : Nat) (t : SqlType) : Expr := .ite (.call .eq [.col 19, n' 1]) (.col i) (.ite (.call .eq [.col 19, n' 2]) (.col j) (.lit t none))
abbrev actE : Expr := .ite (.col 8)
    (.ite (.col 18) (.ite (.conn false [nul (.col 6), .conn true [is' 9 "update", is' 9 "delete"]]) (n' 1) (n' 0)) (n' 0))
    (.ite (is' 9 "insert") (n' 2) (n' 0))
/-- WHEN MATCHED AND the record is open AND the change is `update` or `delete`: set its end. WHEN NOT MATCHED AND it is `insert`: insert it. -/
abbrev shape : Merge.Shape :=
  { n := 7, m := 9, on := .call .eq [.col 17, .col 3], act := actE
    vals := [pick 0 10 .int64, pick 1 11 .int64, pick 2 12 .timestamp, pick 3 17 .string, pick 4 14 .timestamp, pick 5 15 .timestamp, pick 16 16 .timestamp]
    ws := [1, 2] }

theorem closed_act {env : Env} {r : Row} {v k : _} (h8 : r[8]? = some (some (.bool true))) (h18 : r[18]? = some (some (.bool true)))
    (h6 : r[6]? = some (at' v)) (h9 : r[9]? = some (str k)) : actE.eval env [] r.full = .pure (int 0) := by
  have e : ∀ s, Fn.app env .eq [str k, str s] = .ok (some (.bool (decide (k = s)))) := fun s => by simp [Fn.app, cmp, strict2, eqD]
  simp only [Expr.eval, Expr.evalList, cellAt_full h8, cellAt_full h18, cellAt_full h6, cellAt_full h9, EDen.pure, EDen.call, EDen.ofRes,
    List.all_cons, List.all_nil, Bool.and_self, ↓reduceIte, List.map_cons, List.map_nil, e]
  by_cases h1 : k = "update" <;> by_cases h2 : k = "delete" <;> simp only [h1, h2, decide_true, decide_false] <;> rfl

theorem str_eq {env : Env} (k s : String) : Fn.app env .eq [str k, str s] = .ok (some (.bool (decide (k = s)))) := by
  simp [Fn.app, cmp, strict2, eqD]

theorem closed_cell {env : Env} {n m s i u f c1 c2 c3 c4 c5 c6 c7 j : Value} {t : Int} {k : String} :
    ((shape.rules env).both [n, m, s, i, u, f, at' t] [str k, c1, c2, c3, c4, c5, c6, c7, j]).1 = 0 := by
  have := closed_act (env := env) (r := [n, m, s, i, u, f, at' t, none, some (.bool true), str k, c1, c2, c3, c4, c5, c6, c7, j, some (.bool true)])
    rfl rfl rfl rfl
  exact congrArg (fun d => Merge.intOf d.val) this

set_option maxHeartbeats 4000000 in
theorem rule {env : Env} : Rule (shape.rules env) where
  ends := by rintro n m s i u f k c1 c2 c3 c4 c5 c6 t j (rfl | rfl) <;> rfl
  closed := by intros; exact closed_cell
  keeps := by intro n m s i u f v; rcases v with _ | v <;> intros <;> rfl
  target := by intros; rfl
  born := by intros; rfl
  skip := by rintro k c1 c2 c3 c4 c5 c6 c7 j (rfl | rfl) <;> rfl
  writes := ⟨rfl, rfl, rfl⟩
end
end Shop.Snap.ProofAux
