import Flowtract.Sql.Lowering
import Flowtract.Assumption

/-!
# Flowtract.Sql.Examples — consequences of the semantics a reviewer can check by eye

* `conn_absorbs_error` (general): `FALSE AND <error>` and `TRUE OR <error>` may succeed or
  fail — the evaluation order of AND / OR is not fixed.
* `add_overflow`: INT64 overflow of `+` is an error, never wrap-around.
* `unknown_function_rejected` (general): a call without a registry entry does not lower.
* `badLower_unsound`: the translation obligation `LoweringSound` is refutable — the
  typical NULL bug (`x IS NULL` translated to `x = NULL`) is **not** sound.

`SAFE.ABS` is in `Flowtract.Sql.CoreFns` (`safe_abs_min`).
-/

namespace Flowtract.Sql.Examples

open Flowtract Flowtract.Sql Flowtract.Sql.IR

/-- The operand that decides alone and an operand that fails: both the decided value and
the error are permitted results. -/
theorem conn_absorbs_error (env : Env) (r : Row) (c : Conn) (a b : Expr) (e : SqlError)
    (ha : a.Sem env r (.ok (Value.bool c.absorbing))) (hb : b.Sem env r (.error e)) :
    (Expr.conn c a b).Sem env r (.ok (Value.bool c.absorbing)) ∧
    (Expr.conn c a b).Sem env r (.error e) := by
  simp only [Expr.Sem]
  exact ⟨⟨_, _, ha, hb, Or.inr (Or.inl ⟨Or.inl rfl, rfl⟩)⟩,
    ⟨_, _, ha, hb, Or.inl ⟨e, Or.inr rfl, rfl⟩⟩⟩

/-- `9223372036854775807 + 1` has exactly one permitted result: the overflow error. -/
theorem add_overflow (c : Ctx) (res : Res) :
    Registry.core.Apply c ⟨"$add", false⟩ [Value.int int64Max, Value.int 1] res ↔
      res = .error .overflow := Iff.rfl

/-- A call of a function that is not in the registry is rejected by lowering. -/
theorem unknown_function_rejected (g : Registry) (f : FnRef) (args : List Expr)
    (h : g.find f.id = none) : lowerE g (.call f args) = none := by
  simp [lowerE, h]

/-! ### A NULL-incorrect lowering is refuted -/

def env₀ : Env := ⟨Registry.core, ⟨0, "UTC", "", fun _ => none⟩⟩

/-- `x = NULL` on column 0. -/
def eqNull : IExpr := .app "$equal" false [.ref 0, .const none]

/-- `SELECT c0 FROM t WHERE c0 IS NULL`. -/
def qIsNull : Query := { source := "t", select := [.col 0], filter := Expr.isNull (.col 0) }

/-- Common bug: translating `c0 IS NULL` into `c0 = NULL`; otherwise the proved lowering. -/
def badLowerQ (q : Query) : Option Plan :=
  (lowerQ Registry.core q).map fun p =>
    if q.filter = Expr.isNull (.col 0) then { p with pred := eqNull } else p

def dbNull : Database := fun t => if t = "t" then some [[none]] else none

theorem eqNull_null (res : Res) (h : IEval env₀ [none] eqNull res) : res = .ok none := by
  cases h with
  | app hargs hap =>
    cases hargs with
    | cons h1 hrest =>
      cases hrest with
      | cons h2 hnil =>
        cases hnil
        cases h2
        cases h1 with
        | ref hv =>
          cases hv
          exact hap
  | appArgError he =>
    cases he with
    | here h1 =>
      cases h1 with
      | refMissing hv => cases hv
    | there h2 =>
      cases h2 with
      | here h3 => cases h3
      | there h4 => cases h4

theorem badLower_unsound : ¬ LoweringSound badLowerQ (srcSem env₀) (irSem env₀) := by
  intro h
  have hl : badLowerQ qIsNull = some ⟨"t", eqNull, [.ref 0]⟩ := rfl
  have hsrc : srcSem env₀ qIsNull dbNull (.success [[none]]) := by
    simp only [srcSem, show qIsNull.OrderFree from ⟨rfl, rfl⟩, ↓reduceIte]
    refine Or.inl ⟨[[none]], [some [none]], _, rfl, .cons ?_ .nil, rfl, List.Perm.refl _⟩
    refine ⟨Value.bool true, (isNull_col_sem core_includesCore 0 [none] _).2 rfl,
      Or.inl ⟨rfl, [none], ?_, rfl⟩⟩
    simp [qIsNull, Expr.SemList, Expr.Sem]
  have hir := (h _ _ hl dbNull _).1 hsrc
  simp only [irSem, dbNull, ↓reduceIte, reduceCtorEq, false_and, or_false] at hir
  obtain ⟨xs, t, hp, ht, hperm⟩ := hir
  cases ht
  cases hp with
  | cons hrow hnil =>
    cases hnil
    cases hrow with
    | keep hpred _ => cases eqNull_null _ hpred
    | dropFalse hpred => cases eqNull_null _ hpred
    | dropNull _ => exact absurd hperm.length_eq (by decide)

end Flowtract.Sql.Examples
