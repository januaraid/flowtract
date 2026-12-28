import Flowtract.GoogleSql.Tree.Script.VariablesScript

/-!
# Flowtract.GoogleSql.Tree.Script.HeldCol — the value of a variable, recognised

What the reader writes for the value of an array variable is `heldValue`: the array in a STRUCT, and for a NULL array either a NULL STRUCT or an empty array. The checks of the
statements that Flowtract wrote itself (`Stmt.collects`, `copyList?`) have to recognise this form. They compare with `heldValue` itself and keep no pattern of their own, so that a
change of `heldValue` changes the check with it; `heldCol_reads` and `heldCol_ev` are proved about what `heldValue` is, and fail to compile when it no longer is what they say.
-/

namespace Flowtract.GoogleSql.Tree

open Core (Value Err)
open Build

/-- 意味: 式が、列 `a` の配列を、配列の変数に入れる値にしたもの（`heldValue`）なら、その列。ほかの式では「なし」。 -/
def Expr.heldCol? : Expr → Option Col
  | .call f t [.call g u [.col a false], n, .makeStruct (.struct [("value", .array e)]) as] =>
    if Expr.same 8 (.call f t [.call g u [.col a false], n, .makeStruct (.struct [("value", .array e)]) as]) (heldValue (.array e) (.col a false)) then some a else none
  | _ => none

/-- 題名: 読み手が、配列の変数に列の値を入れるために書く式は、どの列でも、どの要素の型でも、その形として見分けられる

変数:
* `e` — 配列の要素の型
* `a` — 列 -/
theorem heldCol_reads (e : Ty) (a : Col) : (heldValue (.array e) (.col a false)).heldCol? = some a := by
  simp [heldValue, ifE, heldIn, Expr.heldCol?, Expr.same, sameAll, Lit.same, Lit.sameAll, toss]

theorem heldCol_eq {x : Expr} {a : Col} (h : x.heldCol? = some a) : ∃ e, x = heldValue (.array e) (.col a false) := by
  unfold Expr.heldCol? at h
  split at h
  · split at h
    · rename_i hs
      cases h
      exact ⟨_, Expr.same_eq _ _ _ hs⟩
    · cases h
  · cases h

/-- 題名: 見分けた式の値は、列の配列が NULL でなければそれを 1 つの項目に持つ STRUCT で、NULL なら、NULL の STRUCT か、空の配列を持つ STRUCT である

変数:
* `M` — 関数の意味
* `e` — 配列の要素の型
* `a` — 列
* `u` — 列の配列
* `v` — 式の値 -/
theorem heldCol_ev {M : Meaning} {x : Ctx} {o r : Asn} {e : Ty} {a : Col} {u v : Value} (hu : r a.id = some u)
    (hn : ∀ w, Expr.Ev M x o r (.call (fn "GoogleSQL:$is_null") boolT [.col a false]) (.ok w) → w = some (.bool u.isNone))
    (h : Expr.Ev M x o r (heldValue (.array e) (.col a false)) (.ok v)) : v = some (.struct [u]) ∧ u ≠ none ∨ u = none ∧ (v = none ∨ v = some (.struct [some (.arr [])])) := by
  have branch : ∀ {t : Ty} {c p q : Expr} {w : Value}, Expr.Ev M x o r (ifE t c p q) (.ok w) →
      (Expr.Ev M x o r c (.ok (some (.bool true))) ∧ Expr.Ev M x o r p (.ok w)) ∨ ∃ z, Expr.Ev M x o r c (.ok z) ∧ z ≠ some (.bool true) ∧ Expr.Ev M x o r q (.ok w) := fun h => by
    rcases if_iff.1 h with h | h | ⟨_, -, h⟩ | ⟨_, -, -, h⟩ | h
    · exact .inl h
    · exact .inr h
    · cases h
    · cases h
    · obtain ⟨_, _, _, _, _, _, e⟩ := h; cases e
  have only : ∀ {t : Ty} {y : Expr} {w z : Value}, (∀ z, Expr.Ev M x o r y (.ok z) → z = w) → Expr.Ev M x o r (.makeStruct t [y]) (.ok z) → z = some (.struct [w]) := fun hy h => by
    cases h with | makeStruct h =>
    obtain ⟨_, rfl, h'⟩ := exprs_one.1 h
    rw [hy _ h']
  rcases branch h with ⟨h1, h2⟩ | ⟨z, h1, h2, h3⟩
  · have hz : u = none := by have := hn _ h1; cases u <;> first | rfl | cases this
    refine .inr ⟨hz, ?_⟩
    rcases branch h2 with ⟨-, h2⟩ | ⟨_, -, -, h2⟩
    · exact .inl ((is_lit rfl _).1 h2 |> Except.ok.inj)
    · exact .inr (only (fun _ h => (is_lit rfl _).1 h |> Except.ok.inj) h2)
  · refine .inl ⟨only (fun _ h => by cases h with | col h => exact Option.some.inj (h.symm.trans hu)) h3, fun hz => ?_⟩
    subst hz
    exact h2 (hn _ h1)

end Flowtract.GoogleSql.Tree
