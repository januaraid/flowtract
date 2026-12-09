import Flowtract.Sql.Source
import Flowtract.Sql.CoreFns

/-!
# Flowtract.Assumption — data assumptions and generated check queries (REQ-09, REQ-10, D03)

An assumption is a named predicate on the input database. For checkable assumptions a
check query is *generated in the source SQL language* and its meaning is proved against
the source semantics, for every registry that includes the core entries:

* `check_sound`    : if the engine may return an empty successful result, the assumption
                     holds on that database (no false "pass");
* `check_complete` : if the assumption holds, an empty successful result is permitted;
* `check_result_empty` : if the assumption holds, the empty result is the only
                     successful result.

Binding the check to the *same snapshot* as the verified run is part of the gate
(`Flowtract.Gate`) and of the trust boundary (`SnapshotBinding`).

Covered: `notNull`. Further assumption forms (uniqueness, referential integrity, ranges,
freshness) are listed as next work.
-/

namespace Flowtract.Sql

/-- `e IS NULL`. -/
def Expr.isNull (e : Expr) : Expr := .fn "$is_null" [e]

/-- Meaning of `IS NULL` on a column, in every registry that includes the core. -/
theorem isNull_col_sem {env : Env} (h : env.reg.IncludesCore) (c : Nat) (r : Row) (res : Res) :
    (Expr.isNull (.col c)).Sem env r res ↔
      res = (match r[c]? with
        | some v => .ok (Value.bool v.isNone)
        | none => .error .unknownColumn) := by
  have hf : env.reg.find "$is_null" = some isNullSpec :=
    h isNullSpec (by simp [Registry.core])
  have hap : ∀ vs res, env.reg.Apply env.ctx ⟨"$is_null", false⟩ vs res ↔ res = isNullFn vs := by
    intro vs res
    rw [Registry.apply_usable hf rfl]
    rfl
  simp only [Expr.isNull, Expr.fn, Expr.Sem, Expr.SemList, Expr.ErrList, hap, or_false]
  cases hv : r[c]? with
  | none => simp
  | some v => simp [isNullFn]

end Flowtract.Sql

namespace Flowtract.Assumption

open Flowtract Flowtract.Sql

inductive Assumption where
  /-- Table exists and column `col` exists and is non-NULL in every row. -/
  | notNull (table : String) (col : Nat)
  deriving DecidableEq, Repr

def Assumption.Holds (db : Database) : Assumption → Prop
  | .notNull t c => ∃ rows, db t = some rows ∧ ∀ r ∈ rows, ∃ x, r[c]? = some (some x)

/-- Generated violation query: returns the violating rows
(`SELECT c FROM t WHERE c IS NULL`). -/
def Assumption.checkQuery : Assumption → Query
  | .notNull t c => { source := t, select := [.col c], filter := Expr.isNull (.col c) }

/-- The check passes when the engine returns a successful, empty result (0 violations). -/
def CheckPasses (env : Env) (a : Assumption) (db : Database) : Prop :=
  srcSem env a.checkQuery db (.success [])

section
variable {env : Env} (hreg : env.reg.IncludesCore)
include hreg

/-- A row the violation query drops has a non-NULL value in the column. -/
theorem dropped_nonNull (t : String) (c : Nat) (r : Row)
    (h : (Assumption.notNull t c).checkQuery.RowSem env r none) : ∃ x, r[c]? = some (some x) := by
  obtain ⟨v, hv, hcase⟩ := h
  rw [show (Assumption.notNull t c).checkQuery.filter = Expr.isNull (.col c) from rfl,
    isNull_col_sem hreg] at hv
  cases hc : r[c]? with
  | none => simp [hc] at hv
  | some w =>
    cases w with
    | some x => exact ⟨x, rfl⟩
    | none =>
      simp only [hc, Option.isNone_none, Except.ok.injEq] at hv
      subst hv
      rcases hcase with ⟨_, _, _, hx⟩ | ⟨b, hb, hne, _⟩
      · cases hx
      · cases hb
        exact absurd rfl hne

/-- A row with a non-NULL value is dropped, and nothing else may happen to it. -/
theorem nonNull_dropped (t : String) (c : Nat) (r : Row) (x : Datum) (hx : r[c]? = some (some x))
    (y : Option Row) : (Assumption.notNull t c).checkQuery.RowSem env r y ↔ y = none := by
  simp only [Query.RowSem]
  rw [show (Assumption.notNull t c).checkQuery.filter = Expr.isNull (.col c) from rfl]
  simp only [isNull_col_sem hreg, hx, Option.isNone_some, Except.ok.injEq]
  constructor
  · rintro ⟨v, rfl, ⟨ht, _⟩ | ⟨_, _, _, rfl⟩⟩
    · cases ht
    · rfl
  · rintro rfl
    exact ⟨_, rfl, Or.inr ⟨some false, rfl, by simp, rfl⟩⟩

theorem check_sound (a : Assumption) (db : Database) (h : CheckPasses env a db) :
    a.Holds db := by
  cases a with
  | notNull t c =>
    simp only [CheckPasses, srcSem, show (Assumption.notNull t c).checkQuery.OrderFree from
      ⟨rfl, rfl⟩, ↓reduceIte] at h
    rcases h with ⟨rows, xs, t', hdb, hp, ho, hperm⟩ | ⟨ho, _⟩
    · cases ho
      have hnil : xs.filterMap id = [] := List.perm_nil.1 hperm
      refine ⟨rows, hdb, fun r hr => ?_⟩
      obtain ⟨y, hy, hrow⟩ := hp.left r hr
      have : y = none := by
        cases y with
        | none => rfl
        | some out => simpa using List.filterMap_eq_nil_iff.1 hnil (some out) hy
      exact dropped_nonNull hreg t c r (this ▸ hrow)
    · cases ho

/-- If the assumption holds, **every** successful result the source semantics permits for
its check query is empty. -/
theorem check_result_empty (a : Assumption) (db : Database) (h : a.Holds db) (t : Table)
    (hr : srcSem env a.checkQuery db (.success t)) : t = [] := by
  cases a with
  | notNull tb c =>
    obtain ⟨rows, hdb, hall⟩ := h
    simp only [srcSem, show (Assumption.notNull tb c).checkQuery.OrderFree from ⟨rfl, rfl⟩,
      ↓reduceIte] at hr
    rcases hr with ⟨rows', xs, t', hdb', hp, ho, hperm⟩ | ⟨ho, _⟩
    · cases ho
      rw [show (Assumption.notNull tb c).checkQuery.source = tb from rfl, hdb] at hdb'
      cases hdb'
      have hnil : xs.filterMap id = [] := by
        refine List.filterMap_eq_nil_iff.2 fun y hy => ?_
        obtain ⟨r, hr', hrow⟩ := hp.right y hy
        obtain ⟨x, hx⟩ := hall r hr'
        exact (nonNull_dropped hreg tb c r x hx y).1 hrow
      rw [hnil] at hperm
      exact List.perm_nil.1 hperm.symm
    · cases ho

theorem check_complete (a : Assumption) (db : Database) (h : a.Holds db) :
    CheckPasses env a db := by
  cases a with
  | notNull t c =>
    obtain ⟨rows, hdb, hall⟩ := h
    simp only [CheckPasses, srcSem, show (Assumption.notNull t c).checkQuery.OrderFree from
      ⟨rfl, rfl⟩, ↓reduceIte]
    refine Or.inl ⟨rows, rows.map (fun _ => none), [], hdb, ?_, rfl, ?_⟩
    · refine Pointwise.of_map _ rows fun r hr => ?_
      obtain ⟨x, hx⟩ := hall r hr
      exact (nonNull_dropped hreg t c r x hx none).2 rfl
    · rw [List.filterMap_eq_nil_iff.2 (by simp)]

/-- Assumption set as contract admissibility. -/
def AllHold (as : List Assumption) (db : Database) : Prop := ∀ a ∈ as, a.Holds db

/-- All checks passing on a database establishes admissibility of that database and,
as a by-product, a satisfiability witness (REQ-25). The witness may be trivial (e.g.
empty tables); it does not establish business adequacy. -/
theorem checks_establish (as : List Assumption) (db : Database)
    (h : ∀ a ∈ as, CheckPasses env a db) : AllHold as db ∧ ∃ d, AllHold as d :=
  ⟨fun a ha => check_sound hreg a db (h a ha), db, fun a ha => check_sound hreg a db (h a ha)⟩

end

end Flowtract.Assumption
