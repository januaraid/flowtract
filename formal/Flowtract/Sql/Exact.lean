import Flowtract.Sql.Source
import Flowtract.Delta

/-!
# Flowtract.Sql.Exact — minimal exact fragment for equivalence (N-03, RV-05, Q-04)

The source semantics over-approximates only through run-time errors (evaluation order,
overflow, missing columns) and through ORDER BY / LIMIT (I-04). The **exact fragment**
excludes all of them:

* `SELECT` list and `WHERE` leaves are column references below the table arity or
  literals (no arithmetic, no opaque functions);
* comparisons `=`, `<`, `IS NULL`, Kleene `AND / OR / NOT`, constants;
* no ORDER BY, no LIMIT;
* the input table exists and every row has at least the arity (`Shaped`).

`exact_deterministic`: on such inputs the model has exactly one outcome up to bag
equality — no failure outcome, strict and lenient evaluation agree. Hence, for the
bag observation `bagObs`, observational exactness follows from conformance and liveness
(`Delta.obsExact_of_conformance`), and model-level preservation transfers to the real
engine (`sql_preservation_transfer`) without an additional exactness assumption.

Extension plan (formal-review §5, N-03): (1) checked addition under approved range
assumptions that exclude overflow; (2) CASE; (3) UNION ALL; (4) INNER JOIN on
null-rejecting keys; (5) COUNT / integer SUM with overflow excluded by assumptions.
Each extension must re-establish `exact_deterministic`. Constructs with intrinsic
nondeterminism (FLOAT64 aggregation order, ANY_VALUE, LIMIT without ORDER BY, RAND,
CURRENT_TIMESTAMP) stay outside and remain UNSUPPORTED for equivalence.
-/

namespace Flowtract.Sql

open Flowtract

def Expr.okIn (n : Nat) : Expr → Bool
  | .col i => decide (i < n)
  | .lit _ => true
  | _ => false

def Cond.okIn (n : Nat) : Cond → Bool
  | .const _ => true
  | .eq a b => a.okIn n && b.okIn n
  | .lt a b => a.okIn n && b.okIn n
  | .isNull a => a.okIn n
  | .and p q => p.okIn n && q.okIn n
  | .or p q => p.okIn n && q.okIn n
  | .not p => p.okIn n

def Query.ExactIn (q : Query) (n : Nat) : Prop :=
  q.OrderFree ∧ q.filter.okIn n = true ∧ ∀ e ∈ q.select, e.okIn n = true

def Shaped (db : Database) (q : Query) (n : Nat) : Prop :=
  ∃ rows, db q.source = some rows ∧ ∀ r ∈ rows, n ≤ r.length

section
variable (fnSem : FnSem)

theorem expr_ok {n : Nat} {e : Expr} {r : Row} (h : e.okIn n = true) (hl : n ≤ r.length) :
    ∃ v, e.eval fnSem r = .ok v := by
  cases e with
  | col i =>
    simp only [Expr.okIn, decide_eq_true_eq] at h
    refine ⟨r[i]'(by omega), ?_⟩
    simp [Expr.eval, List.getElem?_eq_getElem (show i < r.length by omega)]
  | lit v => exact ⟨v, rfl⟩
  | add _ _ => simp [Expr.okIn] at h
  | fn _ _ => simp [Expr.okIn] at h

theorem expr_fails_false {n : Nat} {e : Expr} {r : Row} (h : e.okIn n = true) (hl : n ≤ r.length) :
    e.fails fnSem r = false := by
  obtain ⟨v, hv⟩ := expr_ok fnSem h hl
  simp [Expr.fails, hv]

theorem cond_ok {n : Nat} {r : Row} (hl : n ≤ r.length) :
    ∀ c : Cond, c.okIn n = true →
      ∃ t, c.evalStrict fnSem r = .ok t ∧ c.evalLenient fnSem r = .ok t ∧ c.anyErr fnSem r = false
  | .const t, _ => ⟨t, rfl, rfl, rfl⟩
  | .eq a b, h => by
    simp only [Cond.okIn, Bool.and_eq_true] at h
    obtain ⟨x, hx⟩ := expr_ok fnSem h.1 hl
    obtain ⟨y, hy⟩ := expr_ok fnSem h.2 hl
    refine ⟨cmpValue (fun u v => decide (u = v)) x y, ?_, ?_, ?_⟩
    · simp [Cond.evalStrict, hx, hy, bind, Except.bind, pure, Except.pure]
    · simp [Cond.evalLenient, Cond.evalStrict, hx, hy, bind, Except.bind, pure, Except.pure]
    · simp [Cond.anyErr, expr_fails_false fnSem h.1 hl, expr_fails_false fnSem h.2 hl]
  | .lt a b, h => by
    simp only [Cond.okIn, Bool.and_eq_true] at h
    obtain ⟨x, hx⟩ := expr_ok fnSem h.1 hl
    obtain ⟨y, hy⟩ := expr_ok fnSem h.2 hl
    refine ⟨cmpValue (fun u v => decide (u < v)) x y, ?_, ?_, ?_⟩
    · simp [Cond.evalStrict, hx, hy, bind, Except.bind, pure, Except.pure]
    · simp [Cond.evalLenient, Cond.evalStrict, hx, hy, bind, Except.bind, pure, Except.pure]
    · simp [Cond.anyErr, expr_fails_false fnSem h.1 hl, expr_fails_false fnSem h.2 hl]
  | .isNull a, h => by
    simp only [Cond.okIn] at h
    obtain ⟨x, hx⟩ := expr_ok fnSem h hl
    refine ⟨if x.isNone then .T else .F, ?_, ?_, ?_⟩
    · simp [Cond.evalStrict, hx, bind, Except.bind, pure, Except.pure]
    · simp [Cond.evalLenient, Cond.evalStrict, hx, bind, Except.bind, pure, Except.pure]
    · simp [Cond.anyErr, expr_fails_false fnSem h hl]
  | .and p q, h => by
    simp only [Cond.okIn, Bool.and_eq_true] at h
    obtain ⟨x, hs₁, hl₁, he₁⟩ := cond_ok hl p h.1
    obtain ⟨y, hs₂, hl₂, he₂⟩ := cond_ok hl q h.2
    refine ⟨Truth.and x y, ?_, ?_, ?_⟩
    · simp [Cond.evalStrict, hs₁, hs₂, bind, Except.bind, pure, Except.pure]
    · simp only [Cond.evalLenient, hl₁, hl₂]
      cases x <;> cases y <;> rfl
    · simp [Cond.anyErr, he₁, he₂]
  | .or p q, h => by
    simp only [Cond.okIn, Bool.and_eq_true] at h
    obtain ⟨x, hs₁, hl₁, he₁⟩ := cond_ok hl p h.1
    obtain ⟨y, hs₂, hl₂, he₂⟩ := cond_ok hl q h.2
    refine ⟨Truth.or x y, ?_, ?_, ?_⟩
    · simp [Cond.evalStrict, hs₁, hs₂, bind, Except.bind, pure, Except.pure]
    · simp only [Cond.evalLenient, hl₁, hl₂]
      cases x <;> cases y <;> rfl
    · simp [Cond.anyErr, he₁, he₂]
  | .not p, h => by
    simp only [Cond.okIn] at h
    obtain ⟨x, hs₁, hl₁, he₁⟩ := cond_ok hl p h
    refine ⟨Truth.not x, ?_, ?_, ?_⟩
    · simp [Cond.evalStrict, hs₁, bind, Except.bind, pure, Except.pure]
    · simp [Cond.evalLenient, hl₁, bind, Except.bind, pure, Except.pure]
    · simp [Cond.anyErr, he₁]

theorem select_ok {n : Nat} {r : Row} (hl : n ≤ r.length) :
    ∀ es : List Expr, (∀ e ∈ es, e.okIn n = true) → ∃ out, evalSelect fnSem r es = .ok out
  | [], _ => ⟨[], rfl⟩
  | e :: es, h => by
    obtain ⟨v, hv⟩ := expr_ok fnSem (h e (List.mem_cons_self)) hl
    obtain ⟨vs, hvs⟩ := select_ok hl es (fun e' he' => h e' (List.mem_cons_of_mem _ he'))
    exact ⟨v :: vs, by simp [evalSelect, hv, hvs, bind, Except.bind, pure, Except.pure]⟩

end

theorem runRows_ok {ce : Row → Except SqlError Truth} {se : Row → Except SqlError Row} :
    ∀ rows, (∀ r ∈ rows, ∃ t, ce r = .ok t) → (∀ r ∈ rows, ∃ out, se r = .ok out) →
      ∃ res, runRows ce se rows = .ok res
  | [], _, _ => ⟨[], rfl⟩
  | r :: rs, hc, hs => by
    obtain ⟨t, ht⟩ := hc r List.mem_cons_self
    obtain ⟨out, hout⟩ := hs r List.mem_cons_self
    obtain ⟨rest, hrest⟩ := runRows_ok rs (fun r' h => hc r' (List.mem_cons_of_mem _ h))
      (fun r' h => hs r' (List.mem_cons_of_mem _ h))
    by_cases htT : t = .T
    · exact ⟨out :: rest, by simp [runRows, ht, hrest, hout, htT, bind, Except.bind, pure, Except.pure]⟩
    · exact ⟨rest, by simp [runRows, ht, hrest, htT, bind, Except.bind, pure, Except.pure]⟩

theorem runRows_congr {ce₁ ce₂ : Row → Except SqlError Truth} {se : Row → Except SqlError Row} :
    ∀ rows, (∀ r ∈ rows, ce₁ r = ce₂ r) → runRows ce₁ se rows = runRows ce₂ se rows
  | [], _ => rfl
  | r :: rs, h => by
    simp only [runRows, h r List.mem_cons_self,
      runRows_congr rs (fun r' hr => h r' (List.mem_cons_of_mem _ hr))]

/-- N-03: on the exact fragment the model is deterministic up to bag equality and has
no failure outcome. -/
theorem exact_deterministic (fnSem : FnSem) (q : Query) (n : Nat) (hq : q.ExactIn n)
    (db : Database) (hdb : Shaped db q n) :
    ∃ t₀, ∀ o, srcSem fnSem q db o ↔ ∃ t, o = .success t ∧ List.Perm t₀ t := by
  obtain ⟨hof, hfil, hsel⟩ := hq
  obtain ⟨rows, hrows, hlen⟩ := hdb
  have hc : ∀ r ∈ rows, ∃ t, q.filter.evalStrict fnSem r = .ok t ∧
      q.filter.evalLenient fnSem r = .ok t ∧ q.filter.anyErr fnSem r = false :=
    fun r hr => cond_ok fnSem (hlen r hr) q.filter hfil
  obtain ⟨t₀, ht₀⟩ := runRows_ok (ce := q.filter.evalStrict fnSem)
    (se := fun r => evalSelect fnSem r q.select) rows
    (fun r hr => let ⟨t, h, _⟩ := hc r hr; ⟨t, h⟩)
    (fun r hr => select_ok fnSem (hlen r hr) q.select hsel)
  have hlen' : runRows (q.filter.evalLenient fnSem) (fun r => evalSelect fnSem r q.select) rows =
      .ok t₀ := by
    rw [← ht₀]
    exact runRows_congr rows (fun r hr => by
      obtain ⟨t, h1, h2, _⟩ := hc r hr
      rw [h1, h2])
  have hstrict : q.runStrict fnSem db = .ok t₀ := by simp [Query.runStrict, hrows, ht₀]
  have hlenient : q.runLenient fnSem db = .ok t₀ := by simp [Query.runLenient, hrows, hlen']
  have hnoerr : ¬ q.mayError fnSem db := by
    simp only [Query.mayError, hrows]
    rintro ⟨r, hr, hcond | ⟨e, he, hfe⟩⟩
    · obtain ⟨_, _, _, h3⟩ := hc r hr
      rw [h3] at hcond
      cases hcond
    · rw [expr_fails_false fnSem (hsel e he) (hlen r hr)] at hfe
      cases hfe
  refine ⟨t₀, fun o => ?_⟩
  simp only [srcSem, hof, ↓reduceIte, srcCore]
  constructor
  · rintro (⟨t₁, t, ho, hr, hp⟩ | ⟨_, hme⟩)
    · rcases hr with hr | hr
      · rw [hstrict] at hr
        cases hr
        exact ⟨t, ho, hp⟩
      · rw [hlenient] at hr
        cases hr
        exact ⟨t, ho, hp⟩
    · exact absurd hme hnoerr
  · rintro ⟨t, ho, hp⟩
    exact Or.inl ⟨t₀, t, ho, Or.inl hstrict, hp⟩

/-- Bag observation: multiplicity of every row. -/
def bagObs (t : Table) : Row → Nat := fun r => t.count r

theorem exact_obs_deterministic (fnSem : FnSem) (q : Query) (n : Nat) (hq : q.ExactIn n)
    (db : Database) (hdb : Shaped db q n) (o o' : Outcome Table)
    (h : srcSem fnSem q db o) (h' : srcSem fnSem q db o') : o.map bagObs = o'.map bagObs := by
  obtain ⟨t₀, ht₀⟩ := exact_deterministic fnSem q n hq db hdb
  obtain ⟨t, rfl, hp⟩ := (ht₀ o).1 h
  obtain ⟨t', rfl, hp'⟩ := (ht₀ o').1 h'
  simp only [Outcome.map, Outcome.success.injEq]
  funext r
  simp only [bagObs]
  rw [← hp.count_eq, ← hp'.count_eq]

/-- N-03 / RV-05: for exact-fragment queries, model preservation under the bag
observation transfers to conforming, live engines — exactness is derived, not assumed. -/
theorem sql_preservation_transfer (fnSem : FnSem) (qOld qNew : Query) (n m : Nat)
    (hOld : qOld.ExactIn n) (hNew : qNew.ExactIn m) (adm : Database → Prop)
    (hshape : ∀ db, adm db → Shaped db qOld n ∧ Shaped db qNew m)
    (rOld rNew : Semantics Database Table)
    (cOld : ∀ i o, rOld i o → srcSem fnSem qOld i o) (cNew : ∀ i o, rNew i o → srcSem fnSem qNew i o)
    (lOld : ∀ i, adm i → ∃ o, rOld i o) (lNew : ∀ i, adm i → ∃ o, rNew i o)
    (hpres : Preserves adm (srcSem fnSem qOld) bagObs (srcSem fnSem qNew) bagObs) :
    Preserves adm rOld bagObs rNew bagObs :=
  preserves_real_of_obsExact hpres
    (obsExact_of_conformance cOld lOld fun db ha o o' h h' =>
      exact_obs_deterministic fnSem qOld n hOld db (hshape db ha).1 o o' h h')
    (obsExact_of_conformance cNew lNew fun db ha o o' h h' =>
      exact_obs_deterministic fnSem qNew m hNew db (hshape db ha).2 o o' h h')

/-! ### Row-wise characterisation and permutation invariance (RV-14) -/

/-- What an exact query does to one input row. -/
def rowResult (fnSem : FnSem) (q : Query) (r : Row) : Option Row :=
  match q.filter.evalStrict fnSem r, evalSelect fnSem r q.select with
  | .ok .T, .ok x => some x
  | _, _ => none

theorem runRows_eq_filterMap {ce : Row → Except SqlError Truth} {se : Row → Except SqlError Row} :
    ∀ rows, (∀ r ∈ rows, ∃ t, ce r = .ok t) → (∀ r ∈ rows, ∃ x, se r = .ok x) →
      runRows ce se rows = .ok (rows.filterMap fun r =>
        match ce r, se r with
        | .ok .T, .ok x => some x
        | _, _ => none)
  | [], _, _ => rfl
  | r :: rs, hc, hs => by
    obtain ⟨t, ht⟩ := hc r List.mem_cons_self
    obtain ⟨x, hx⟩ := hs r List.mem_cons_self
    have ih := runRows_eq_filterMap rs (fun r' h => hc r' (List.mem_cons_of_mem _ h))
      (fun r' h => hs r' (List.mem_cons_of_mem _ h))
    cases t <;> simp [runRows, ht, hx, ih, bind, Except.bind, pure, Except.pure]

theorem evalSelect_length (fnSem : FnSem) (r : Row) :
    ∀ (es : List Expr) (x : Row), evalSelect fnSem r es = .ok x → x.length = es.length
  | [], x, h => by simp [evalSelect] at h; subst h; rfl
  | e :: es, x, h => by
    simp only [evalSelect] at h
    cases he : e.eval fnSem r with
    | error _ => simp [he, bind, Except.bind] at h
    | ok v =>
      cases hes : evalSelect fnSem r es with
      | error _ => simp [he, hes, bind, Except.bind] at h
      | ok vs =>
        simp [he, hes, bind, Except.bind, pure, Except.pure] at h
        subst h
        simp [evalSelect_length fnSem r es vs hes]

theorem rowResult_length (fnSem : FnSem) (q : Query) (r x : Row)
    (h : rowResult fnSem q r = some x) : x.length = q.select.length := by
  unfold rowResult at h
  split at h
  · rename_i hsel
    cases h
    exact evalSelect_length fnSem r q.select _ hsel
  · cases h

/-- Exact semantics with the canonical result `rows.filterMap (rowResult q)`. -/
theorem exact_sem (fnSem : FnSem) (q : Query) (n : Nat) (hq : q.ExactIn n) (db : Database)
    (rows : Table) (hrows : db q.source = some rows) (hlen : ∀ r ∈ rows, n ≤ r.length) :
    ∀ o, srcSem fnSem q db o ↔ ∃ t, o = .success t ∧ List.Perm (rows.filterMap (rowResult fnSem q)) t := by
  obtain ⟨t₀, ht₀⟩ := exact_deterministic fnSem q n hq db ⟨rows, hrows, hlen⟩
  have hstrict : q.runStrict fnSem db = .ok (rows.filterMap (rowResult fnSem q)) := by
    simp only [Query.runStrict, hrows]
    exact runRows_eq_filterMap rows
      (fun r hr => let ⟨t, h, _⟩ := cond_ok fnSem (hlen r hr) q.filter hq.2.1; ⟨t, h⟩)
      (fun r hr => select_ok fnSem (hlen r hr) q.select hq.2.2)
  have h0 : srcSem fnSem q db (.success (rows.filterMap (rowResult fnSem q))) := by
    simp only [srcSem, hq.1, ↓reduceIte, srcCore]
    exact Or.inl ⟨_, _, rfl, Or.inl hstrict, List.Perm.refl _⟩
  obtain ⟨t', ht', hp'⟩ := (ht₀ _).1 h0
  cases ht'
  intro o
  rw [ht₀ o]
  constructor
  · rintro ⟨t, rfl, hp⟩
    exact ⟨t, rfl, hp'.symm.trans hp⟩
  · rintro ⟨t, rfl, hp⟩
    exact ⟨t, rfl, hp'.trans hp⟩

def Query.exactB (q : Query) (n : Nat) : Bool :=
  decide q.OrderFree && q.filter.okIn n && q.select.all (·.okIn n)

theorem Query.exactB_iff (q : Query) (n : Nat) : q.exactB n = true ↔ q.ExactIn n := by
  simp [Query.exactB, Query.ExactIn, List.all_eq_true, and_assoc]

/-- The over-approximating constructs are outside the fragment. -/
example : (Expr.add (.col 0) (.lit (some 1))).okIn 1 = false := rfl
example : ¬ ({ source := "t", select := [.col 0], filter := .const .T, limit := some 1 } : Query).ExactIn 1 := by
  intro h
  exact absurd h.1.2 (by decide)

end Flowtract.Sql
