import Flowtract.Sql.Source

/-!
# Flowtract.Assumption — data assumptions and generated check queries (REQ-09, REQ-10, D03)

An assumption is a named predicate on the input database. For checkable assumptions a
check query is *generated in the source SQL fragment* and its meaning is proved against
the source semantics:

* `check_sound`    : if the engine may return an empty successful result, the assumption
                     holds on that database (no false "pass");
* `check_complete` : if the assumption holds, an empty successful result is permitted.

Binding the check to the *same snapshot* as the verified run is part of the gate
(`Flowtract.Gate`) and of the trust boundary (`SnapshotBinding`).

Covered: `notNull`. Further assumption forms (uniqueness, referential integrity, ranges,
freshness) are listed as next work.
-/

namespace Flowtract.Assumption

open Flowtract Flowtract.Sql

inductive Assumption where
  /-- Table exists and column `col` exists and is non-NULL in every row. -/
  | notNull (table : String) (col : Nat)
  deriving DecidableEq, Repr

def Assumption.Holds (db : Database) : Assumption → Prop
  | .notNull t c => ∃ rows, db t = some rows ∧ ∀ r ∈ rows, ∃ x, r[c]? = some (some x)

/-- Generated violation query: returns the violating rows. -/
def Assumption.checkQuery : Assumption → Query
  | .notNull t c => { source := t, select := [.col c], filter := .isNull (.col c) }

/-- The check passes when the engine returns a successful, empty result (0 violations). -/
def CheckPasses (fnSem : FnSem) (a : Assumption) (db : Database) : Prop :=
  srcSem fnSem a.checkQuery db (.success [])

theorem runRows_eq_nil {ce : Row → Except SqlError Truth} {se : Row → Except SqlError Row} :
    ∀ rows, runRows ce se rows = .ok [] → ∀ r ∈ rows, ∃ t, ce r = .ok t ∧ t ≠ .T
  | [], _, r, hr => absurd hr (List.not_mem_nil)
  | r :: rs, h, r', hr' => by
    simp only [runRows] at h
    cases hc : ce r with
    | error e => simp [hc, bind, Except.bind] at h
    | ok t =>
      cases hrest : runRows ce se rs with
      | error e => simp [hc, hrest, bind, Except.bind] at h
      | ok rest =>
        by_cases ht : t = .T
        · subst ht
          cases hs : se r <;>
            simp [hc, hrest, hs, bind, Except.bind, pure, Except.pure] at h
        · simp [hc, hrest, ht, bind, Except.bind, pure, Except.pure] at h
          rcases List.mem_cons.1 hr' with heq | hm
          · subst heq
            exact ⟨t, hc, ht⟩
          · subst h
            exact runRows_eq_nil rs hrest r' hm

theorem runRows_all_drop {ce : Row → Except SqlError Truth} {se : Row → Except SqlError Row} :
    ∀ rows, (∀ r ∈ rows, ce r = .ok .F) → runRows ce se rows = .ok []
  | [], _ => rfl
  | r :: rs, h => by
    have ih := runRows_all_drop (se := se) rs (fun r' hm => h r' (List.mem_cons_of_mem _ hm))
    simp [runRows, h r (List.mem_cons_self), ih, bind, Except.bind, pure, Except.pure]

theorem isNull_leaf (fnSem : FnSem) (c : Nat) (r : Row) (t : Truth)
    (h : (Cond.isNull (.col c)).evalStrict fnSem r = .ok t) (ht : t ≠ .T) :
    ∃ x, r[c]? = some (some x) := by
  simp only [Cond.evalStrict, Expr.eval] at h
  cases hv : r[c]? with
  | none => simp [hv, bind, Except.bind] at h
  | some v =>
    cases v with
    | none =>
      simp [hv, bind, Except.bind, pure, Except.pure] at h
      exact absurd h.symm ht
    | some x => exact ⟨x, rfl⟩

theorem check_sound (fnSem : FnSem) (a : Assumption) (db : Database)
    (h : CheckPasses fnSem a db) : a.Holds db := by
  cases a with
  | notNull t c =>
    rcases h with ⟨t₀, t', ho, hr, hp⟩ | ⟨ho, _⟩
    · cases ho
      have h0 : t₀ = [] := List.perm_nil.1 hp
      subst h0
      simp only [Assumption.checkQuery, Query.runStrict, Query.runLenient] at hr
      cases hdb : db t with
      | none => simp [hdb] at hr
      | some rows =>
        refine ⟨rows, hdb, fun r hr' => ?_⟩
        simp only [hdb] at hr
        rcases hr with hr | hr
        · obtain ⟨tv, hc, ht⟩ := runRows_eq_nil rows hr r hr'
          exact isNull_leaf fnSem c r tv hc ht
        · obtain ⟨tv, hc, ht⟩ := runRows_eq_nil rows hr r hr'
          exact isNull_leaf fnSem c r tv hc ht
    · cases ho

theorem check_complete (fnSem : FnSem) (a : Assumption) (db : Database)
    (h : a.Holds db) : CheckPasses fnSem a db := by
  cases a with
  | notNull t c =>
    obtain ⟨rows, hdb, hall⟩ := h
    refine Or.inl ⟨[], [], rfl, Or.inl ?_, List.Perm.refl _⟩
    simp only [Assumption.checkQuery, Query.runStrict, hdb]
    apply runRows_all_drop
    intro r hr
    obtain ⟨x, hx⟩ := hall r hr
    simp [Cond.evalStrict, Expr.eval, hx, bind, Except.bind, pure, Except.pure]

/-- Assumption set as contract admissibility. -/
def AllHold (as : List Assumption) (db : Database) : Prop := ∀ a ∈ as, a.Holds db

/-- All checks passing on a database establishes admissibility of that database and,
as a by-product, a satisfiability witness (REQ-25). The witness may be trivial (e.g.
empty tables); it does not establish business adequacy. -/
theorem checks_establish (fnSem : FnSem) (as : List Assumption) (db : Database)
    (h : ∀ a ∈ as, CheckPasses fnSem a db) : AllHold as db ∧ ∃ d, AllHold as d :=
  ⟨fun a ha => check_sound fnSem a db (h a ha), db, fun a ha => check_sound fnSem a db (h a ha)⟩

end Flowtract.Assumption
