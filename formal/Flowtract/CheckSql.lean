import Flowtract.Assumption
import Flowtract.Gate

/-!
# Flowtract.CheckSql — generated check queries justify the gate's data checks (F1 / G-4)
(REQ-10, D03)

`Flowtract.Assumption` proves that the generated check query of an assumption is sound and
complete against the source semantics (`check_sound`, `check_complete`). The release gate,
however, only knew the data-check result through the external obligations
`CheckersSound.dataPass` / `dataFail`. This module connects the two: for assumptions whose
check is the **generated query**, those two obligations are *derived* from

* `Model.Conformant` — engine conformance on the snapshot (BigQuery ⊆ source semantics for
  the database the snapshot denotes; this includes `SnapshotBinding`: `dbOf` is the data the
  verified run reads), and
* `Faithful` — the data-check program reports `pass` only for an empty successful result
  of the generated query on that snapshot, and `fail` only for a non-empty successful
  result (a failed or missing run is neither).

What remains external is therefore engine conformance and the faithfulness of the check
runner, no longer the meaning of the check itself. Nothing in `Flowtract.Gate` is changed.

Covered assumption forms: those of `Flowtract.Assumption` (`notNull`). They do not depend
on the execution context.
-/

namespace Flowtract.CheckSql

open Flowtract Flowtract.Sql Flowtract.Assumption

/-- If the assumption holds, **every** successful result the source semantics permits for
its check query is empty (strict and lenient evaluation agree on the generated query). -/
theorem check_result_empty (fnSem : FnSem) (a : Assumption) (db : Database) (h : a.Holds db)
    (t : Table) (hr : srcSem fnSem a.checkQuery db (.success t)) : t = [] := by
  cases a with
  | notNull tb c =>
    obtain ⟨rows, hdb, hall⟩ := h
    have hF : ∀ r ∈ rows, Cond.evalStrict fnSem r (.isNull (.col c)) = .ok .F := by
      intro r hr'
      obtain ⟨x, hx⟩ := hall r hr'
      simp [Cond.evalStrict, Expr.eval, hx, bind, Except.bind, pure, Except.pure]
    have hs : (Assumption.notNull tb c).checkQuery.runStrict fnSem db = .ok [] := by
      simp only [Assumption.checkQuery, Query.runStrict, hdb]
      exact runRows_all_drop rows hF
    have hl : (Assumption.notNull tb c).checkQuery.runLenient fnSem db = .ok [] := by
      simp only [Assumption.checkQuery, Query.runLenient, hdb]
      exact runRows_all_drop rows (fun r hr' => by simpa [Cond.evalLenient] using hF r hr')
    rcases hr with ⟨t₀, t', ho, hrun, hp⟩ | ⟨ho, _⟩
    · cases ho
      rcases hrun with h1 | h1
      · rw [hs] at h1
        cases h1
        exact List.perm_nil.1 hp.symm
      · rw [hl] at h1
        cases h1
        exact List.perm_nil.1 hp.symm
    · cases ho

/-- Real-world side of the generated data checks. -/
structure Model where
  fnSem : FnSem
  /-- The database a snapshot denotes: the data the verified run reads (`SnapshotBinding`). -/
  dbOf : Snapshot → Database
  /-- Which generated assumption an approved assumption reference denotes. -/
  decode : (String × Digest) → Option Assumption
  /-- Outcomes the real engine produced for a query on a snapshot. -/
  engine : Snapshot → Query → Outcome Table → Prop

/-- Truth of an approved assumption on a snapshot (independent of the context). -/
def Model.holdsOn (m : Model) (s : Snapshot) (a : String × Digest) (_ctx : Digest) : Prop :=
  ∃ A, m.decode a = some A ∧ A.Holds (m.dbOf s)

/-- External obligation: engine conformance on the data of the snapshot. -/
def Model.Conformant (m : Model) : Prop :=
  ∀ s q o, m.engine s q o → srcSem m.fnSem q (m.dbOf s) o

/-- External obligation: the data-check program runs the generated query and reports
`pass` exactly for an empty successful result, `fail` only for a non-empty one. -/
structure Faithful (m : Model)
    (dataCheck : Snapshot → (String × Digest) → Digest → Digest → Option Bool) : Prop where
  pass : ∀ s a ctx d, dataCheck s a ctx d = some true →
    ∃ A, m.decode a = some A ∧ m.engine s A.checkQuery (.success [])
  fail : ∀ s a ctx d, dataCheck s a ctx d = some false →
    ∃ A t, m.decode a = some A ∧ t ≠ [] ∧ m.engine s A.checkQuery (.success t)

/-- G-4: `dataPass` derived from `check_sound`. -/
theorem dataPass (m : Model) (hconf : m.Conformant)
    (dataCheck : Snapshot → (String × Digest) → Digest → Digest → Option Bool)
    (hf : Faithful m dataCheck) (s : Snapshot) (a : String × Digest) (ctx d : Digest)
    (h : dataCheck s a ctx d = some true) : m.holdsOn s a ctx := by
  obtain ⟨A, hA, hrun⟩ := hf.pass s a ctx d h
  exact ⟨A, hA, check_sound m.fnSem A (m.dbOf s) (hconf s _ _ hrun)⟩

/-- G-4: `dataFail` derived from the completeness side (a holding assumption permits only
the empty result). -/
theorem dataFail (m : Model) (hconf : m.Conformant)
    (dataCheck : Snapshot → (String × Digest) → Digest → Digest → Option Bool)
    (hf : Faithful m dataCheck) (s : Snapshot) (a : String × Digest) (ctx d : Digest)
    (h : dataCheck s a ctx d = some false) : ¬ m.holdsOn s a ctx := by
  rintro ⟨A', hA', hholds⟩
  obtain ⟨A, t, hA, hne, hrun⟩ := hf.fail s a ctx d h
  have hEq : A' = A := Option.some.inj (hA'.symm.trans hA)
  rw [hEq] at hholds
  exact hne (check_result_empty m.fnSem A (m.dbOf s) hholds t (hconf s _ _ hrun))

/-- The two data-check fields of `CheckersSound`, for an interpretation whose assumption
truth is the model's. -/
theorem checkers_data_sound (σ : Interp) (c : Checkers) (m : Model) (hσ : σ.holdsOn = m.holdsOn)
    (hconf : m.Conformant) (hf : Faithful m c.dataCheck) :
    (∀ s a ctx d, c.dataCheck s a ctx d = some true → σ.holdsOn s a ctx) ∧
    (∀ s a ctx d, c.dataCheck s a ctx d = some false → ¬ σ.holdsOn s a ctx) := by
  rw [hσ]
  exact ⟨dataPass m hconf c.dataCheck hf, dataFail m hconf c.dataCheck hf⟩

/-- The approved library gives the decoded assumptions their generated meaning. -/
def LibAgrees (E : Elab) (m : Model) : Prop :=
  ∀ a A, m.decode a = some A → ∃ d, E.lib.assume a = some d ∧ ∀ db, A.Holds db → d.pred db

/-- Confirmed assumptions make the snapshot's database admissible. -/
theorem asDenote_of_holds (E : Elab) (m : Model) (hlib : LibAgrees E m) (as : AssumptionSet)
    (s : Snapshot) (h : ∀ a ∈ as, ∃ ctx, m.holdsOn s a ctx) : asDenote E as (m.dbOf s) := by
  intro a ha
  obtain ⟨_, A, hA, hH⟩ := h a ha
  obtain ⟨d, hd, hp⟩ := hlib a A hA
  exact ⟨d, hd, hp _ hH⟩

/-- I-01 / REQ-10 end of the chain: after a passing release gate with sound checkers whose
data checks are the generated queries, every required postcondition holds for **every**
successful output the pipeline semantics permits on the snapshot's database. With engine
conformance of the pipeline run (`TrustBoundary.EngineConformance`) this is the statement
about the real run. -/
theorem release_post_on_snapshot (σ : Interp) (c : Checkers) (hc : CheckersSound σ c)
    (g : ReleaseRequest → Bool) (hg : ReleaseSound c g) (rr : ReleaseRequest) (h : g rr = true)
    (m : Model) (hσ : σ.holdsOn = m.holdsOn) (hlib : LibAgrees σ.E m)
    (p : PropSpec) (hp : p ∈ rr.proof.spec.propositions) (hk : p.kind = .post) :
    ∃ rd sem, σ.E.lib.req p.statement = some rd ∧
      versionSem σ.E rr.proof.impl.version rr.proof.spec.target = some sem ∧
      ∀ t, sem (m.dbOf rr.snapshot) (.success t) → rd.post (m.dbOf rr.snapshot) t := by
  obtain ⟨hden, hhold, _⟩ := releaseGate_semantic_sound σ c hc g hg rr h
  have hden := hden p hp
  simp only [Goal.denote, genGoal, hk, ObligationKind.goalKind] at hden
  obtain ⟨rd, sem, hrd, _, hsem, hpc⟩ := hden
  refine ⟨rd, sem, hrd, hsem, fun t ht => hpc _ t ?_ ht⟩
  apply asDenote_of_holds σ.E m hlib
  intro a ha
  have hall : a ∈ rr.proof.spec.allAssumptions := by
    simp only [SpecIdentity.approvedFor, List.mem_append] at ha
    simp only [SpecIdentity.allAssumptions, List.mem_append, List.mem_flatMap]
    rcases ha with ha | ha
    · exact Or.inl (Or.inl ha)
    · exact Or.inl (Or.inr ⟨p, hp, ha⟩)
  obtain ⟨ctx, hctx, _⟩ := hhold a hall
  exact ⟨ctx, hσ ▸ hctx⟩

end Flowtract.CheckSql
