import Flowtract.Sql.Lowering
import Flowtract.Assumption
import Flowtract.Gate
import Flowtract.Delta

/-!
# Flowtract.TrustBoundary — external obligations and the conditional end-to-end chain
(REQ-07, REQ-22, REQ-26, REQ-30, REQ-34, 信頼境界)

Nothing here is assumed as an axiom. External obligations are explicit *hypotheses*;
the end-to-end theorem states exactly which of them a real-world guarantee depends on.

External obligations (not established by Lean):
* `EngineConformance`   : every outcome BigQuery can produce for the compiled SQL is
                           permitted by the source semantics (BigQuery ⊆ model).
* `EngineLiveness`      : the real engine yields some outcome (availability, quotas,
                           IAM — residual operational checks).
* `SnapshotBinding`     : the database checked by assumption queries is the database the
                           verified run reads.
* `EngineExact` (Delta) : engine outcomes coincide with the model; required only to
                           transfer *equivalence / preservation* (RV-05, Q-04). Requirement
                           proofs need conformance only.
* `CheckersSound` (Gate): soundness of every trusted checker the gates re-run (RV-02),
  including authenticity of release attestations and issuer authorization (RV-11).
* Reader faithfulness: `Checkers.graph` reads the official CLI compiled artifact named by
  `ImplIdentity.compiledArtifact` (RV-09); `Checkers.reqStore` / `reqLog` read the
  requirement repository at the named commits (RV-10); `Checkers.policy` reads the
  organizational release-policy registry (RV-11); `Pipeline.Resolver` resolves compiled
  SQL faithfully (N-02).
* Compiler artifact faithfulness, GoogleSQL resolver faithfulness, digest collision
  resistance, approver authenticity, Lean kernel and toolchain correctness, Rust→Lean
  (Aeneas) translation fidelity: recorded in docs/formal-review.md §信頼境界.
-/

namespace Flowtract

variable {I S : Type}

def EngineConformance (real model : Semantics I S) : Prop := ∀ i o, real i o → model i o

def EngineLiveness (real : Semantics I S) (adm : I → Prop) : Prop :=
  ∀ i, adm i → ∃ o, real i o

/-- Partial correctness transfers from the IR to the real engine through the proved
lowering theorem and the external conformance obligation. -/
theorem endToEnd_partial {A B : Type} (lower : A → Option B)
    (src : A → Semantics I S) (ir : B → Semantics I S) (hl : LoweringSound lower src ir)
    (a : A) (b : B) (hab : lower a = some b) (real : Semantics I S)
    (hconf : EngineConformance real (src a)) (c : Contract I S)
    (hproof : PartialCorrect (ir b) c) : PartialCorrect real c := by
  intro i s ha hr
  exact hproof i s ha ((hl a b hab i _).1 (hconf i _ hr))

theorem endToEnd_total {A B : Type} (lower : A → Option B)
    (src : A → Semantics I S) (ir : B → Semantics I S) (hl : LoweringSound lower src ir)
    (a : A) (b : B) (hab : lower a = some b) (real : Semantics I S)
    (hconf : EngineConformance real (src a)) (c : Contract I S)
    (hlive : EngineLiveness real c.admissible)
    (hproof : TotalSuccess (ir b) c) : TotalSuccess real c := by
  intro i ha
  have toIr : ∀ o, real i o → ir b i o := fun o ho => (hl a b hab i o).1 (hconf i o ho)
  obtain ⟨o, ho⟩ := hlive i ha
  obtain ⟨s, rfl⟩ := (hproof i ha).2 o (toIr o ho)
  exact ⟨⟨s, ho⟩, fun o' ho' => (hproof i ha).2 o' (toIr o' ho')⟩

/-- Concrete chain for the SQL fragment (semantic justification of the release gate,
I-01): if the generated assumption checks pass on the
snapshot that the run reads (`SnapshotBinding` as the hypothesis `hsnap`), then every
successful real output on that snapshot satisfies the approved postcondition. -/
theorem endToEnd_sql (fnSem : Sql.FnSem) (q : Sql.Query) (p : Sql.IR.Plan)
    (hab : Sql.lowerQ q = some p) (real : Semantics Sql.Database Sql.Table)
    (hconf : EngineConformance real (Sql.srcSem fnSem q))
    (as : List Assumption.Assumption) (post : Sql.Database → Sql.Table → Prop) (b : Bool)
    (hproof : PartialCorrect (Sql.IR.irSem p) ⟨Assumption.AllHold as, post, b⟩)
    (checked actual : Sql.Database)
    (hchecks : ∀ a ∈ as, Assumption.CheckPasses fnSem a checked)
    (hsnap : checked = actual)
    (t : Sql.Table) (hrun : real actual (.success t)) : post actual t := by
  subst hsnap
  have hadm := (Assumption.checks_establish fnSem as checked hchecks).1
  exact endToEnd_partial Sql.lowerQ (Sql.srcSem fnSem) Sql.IR.irSem (Sql.lowerQ_sound fnSem)
    q p hab real hconf ⟨_, post, b⟩ hproof checked t hadm hrun

/-- RV-02: a concrete `Interp` from the core contract semantics. Assumptions are
predicates on inputs, an assumption set denotes their conjunction; `weaken` and
`presWeaken` are then theorems, not assumptions. (`Pipeline.pipelineInterp` instantiates
the same idea with the pipeline semantics of an implementation identity, N-02.) -/
def coreInterp {I S O : Type} (run : ImplIdentity → Semantics I S)
    (baseline : Digest → Semantics I S) (obs : Digest → S → O)
    (assumption : String × Digest → I → Prop) (post : Digest → I → S → Prop)
    (requireSuccess : Digest → Bool) (exact : ImplIdentity → Digest → Prop)
    (holdsOn : Digest → (String × Digest) → Prop) (attested : Attestation → Prop) : Interp where
  holds i st as := Correct (run i) ⟨fun x => ∀ a ∈ as, assumption a x, post st, requireSuccess st⟩
  sat _ as := ∃ x, ∀ a ∈ as, assumption a x
  weaken := by
    intro i st a b hab h
    exact correct_of_stronger_assumptions
      (c := ⟨fun x => ∀ y ∈ a, assumption y x, post st, requireSuccess st⟩)
      (fun x hx y hy => hx y (hab y hy)) rfl rfl h
  preservedModel i b sc _ as :=
    Preserves (fun x => ∀ a ∈ as, assumption a x) (baseline b) (obs sc) (run i) (obs sc)
  presWeaken := by
    intro i b sc st a a' hab hp
    exact fun x hx => hp x (fun y hy => hx y (hab y hy))
  exact := exact
  holdsOn := holdsOn
  attested := attested

end Flowtract
