/-!
# Flowtract.Regression.V04 — frozen v0.4 definitions (review target a3ba0f7e2b15b86023303b44fac0cc96d4a67079)

Verbatim copy (imports, module docstrings and `open Flowtract` removed; namespaces moved
under `Flowtract.V04`) of the definitions examined by the second independent review.
Used only by `Flowtract.Regression.RV2` to show the defects RV-08..RV-11 *before* the
fix. Not part of the specification.
-/

-- ===== frozen copy of formal/Flowtract/Verdict.lean at a3ba0f7e2b15b86023303b44fac0cc96d4a67079 =====

namespace Flowtract.V04

abbrev Digest := String

/-- Assumption references: id and digest of the approved definition. -/
abbrev AssumptionSet := List (String × Digest)

inductive Verdict where
  | proved
  | conditional
  | refuted
  | unknown
  | unsupported
  | invalidAssumptions
  | error
  deriving DecidableEq, Repr

/-- Q-07: postcondition (partial correctness) and success guarantee are judged apart. -/
inductive ObligationKind where
  | post
  | success
  deriving DecidableEq, Repr

/-- Result of a satisfiability checker on a stored witness / refutation artifact. -/
inductive SatResult where
  | witnessed
  | contradictory
  | unchecked
  deriving DecidableEq, Repr

/-- What the trusted checkers established about one attempt. -/
inductive Observation where
  | proof (statementMatches : Bool) (kernelAndAuditOk : Bool) (withinApproved : Bool)
      (approvedSat : SatResult) (usedSat : SatResult)
  | counterexample (valid : Bool)
  | timeout
  | exhausted
  | unsupported
  | toolFailure
  deriving DecidableEq, Repr

/-- Every assumption used by the proof is an approved one (same id and digest). -/
def withinApproved (approved used : AssumptionSet) : Bool := used.all approved.contains

def classify : Observation → Verdict
  | .toolFailure => .error
  | .unsupported => .unsupported
  | .timeout => .unknown
  | .exhausted => .unknown
  | .counterexample v => if v then .refuted else .error
  | .proof sm ok w aS uS =>
    if sm = false then .error
    else if ok = false then .error
    else if aS = .contradictory ∨ uS = .contradictory then .invalidAssumptions
    else if w = true then (if aS = .witnessed then .proved else .unknown)
    else if aS = .witnessed ∧ uS = .witnessed then .conditional
    else .unknown

/-- Recorded separately from the verdict (Q-10). -/
def kernelChecked : Observation → Bool
  | .proof sm ok _ _ _ => sm && ok
  | _ => false

theorem classify_proved_iff (o : Observation) :
    classify o = .proved ↔
      ∃ uS, o = .proof true true true .witnessed uS ∧ uS ≠ .contradictory := by
  cases o with
  | proof sm ok w aS uS =>
    cases sm <;> cases ok <;> cases w <;> cases aS <;> cases uS <;> simp [classify]
  | counterexample v => cases v <;> simp [classify]
  | timeout | exhausted | unsupported | toolFailure => simp [classify]

theorem classify_conditional_iff (o : Observation) :
    classify o = .conditional ↔ o = .proof true true false .witnessed .witnessed := by
  cases o with
  | proof sm ok w aS uS =>
    cases sm <;> cases ok <;> cases w <;> cases aS <;> cases uS <;> simp [classify]
  | counterexample v => cases v <;> simp [classify]
  | timeout | exhausted | unsupported | toolFailure => simp [classify]

theorem classify_refuted_iff (o : Observation) :
    classify o = .refuted ↔ o = .counterexample true := by
  cases o with
  | proof sm ok w aS uS =>
    cases sm <;> cases ok <;> cases w <;> cases aS <;> cases uS <;> simp [classify]
  | counterexample v => cases v <;> simp [classify]
  | timeout | exhausted | unsupported | toolFailure => simp [classify]

/-- Q-03 / RV-03: a contradiction in the approved set or in the used set is reported as
INVALID_ASSUMPTIONS whenever the proof itself checks. -/
theorem contradiction_invalid (w : Bool) (aS uS : SatResult)
    (h : aS = .contradictory ∨ uS = .contradictory) :
    classify (.proof true true w aS uS) = .invalidAssumptions := by
  cases w <;> cases aS <;> cases uS <;> simp_all [classify]

/-- RV-03: without a satisfiability witness for the *approved* set, never PROVED or
CONDITIONAL, even if the used set is witnessed. -/
theorem approved_unwitnessed_not_accepted (sm ok w : Bool) (aS uS : SatResult)
    (h : aS ≠ .witnessed) :
    classify (.proof sm ok w aS uS) ≠ .proved ∧ classify (.proof sm ok w aS uS) ≠ .conditional := by
  cases sm <;> cases ok <;> cases w <;> cases aS <;> cases uS <;> simp_all [classify]

/-- Q-10: missing satisfiability evidence yields UNKNOWN, while the kernel check is
still recorded. -/
example : classify (.proof true true true .unchecked .witnessed) = .unknown ∧
    kernelChecked (.proof true true true .unchecked .witnessed) = true := by decide

/-- Q-02 / REQ-28. -/
theorem search_failure_unknown : classify .timeout = .unknown ∧ classify .exhausted = .unknown :=
  ⟨rfl, rfl⟩

example : classify (.counterexample false) = .error := rfl

/-- REQ-29 / Q-01. -/
theorem mismatch_or_audit_failure_error (ok w : Bool) (aS uS : SatResult) :
    classify (.proof false ok w aS uS) = .error ∧ classify (.proof true false w aS uS) = .error := by
  constructor <;> simp [classify]

/-- REQ-09: an unapproved assumption never yields PROVED. -/
theorem unapproved_assumption_not_proved (sm ok : Bool) (aS uS : SatResult) :
    classify (.proof sm ok false aS uS) ≠ .proved := by
  intro h
  obtain ⟨_, he, _⟩ := (classify_proved_iff _).1 h
  cases he

end Flowtract.V04

-- ===== frozen copy of formal/Flowtract/Identity.lean at a3ba0f7e2b15b86023303b44fac0cc96d4a67079 =====

/-!
# Flowtract.Identity — identity, approval binding, evidence artifacts and reuse
(REQ-04, REQ-14, REQ-15, REQ-29, REQ-36, REQ-39, REQ-42, REQ-44; Q-05, Q-07, RV-02, RV-06)

Digests are opaque strings computed outside the formal model. Their collision
resistance and the authenticity of approvers are external obligations (Q-08: concrete
mechanisms are chosen in architecture design; the required guarantee is that equal
digests denote equal content and that an `Approval` was issued by the named owner).

Evidence records carry **artifacts** (proof terms, witnesses, counterexamples by digest),
not claims such as "audit passed": all verdict-relevant facts are recomputed by the
trusted checkers in `Flowtract.Gate` (RV-02).
-/

namespace Flowtract.V04

inductive Mode where
  | full
  | delta
  | equivalence
  deriving DecidableEq, Repr

/-- One approved required obligation (Q-07: `kind` separates postcondition and success
guarantee; Q-05: proposition-specific assumptions). -/
structure PropSpec where
  id : String
  kind : ObligationKind
  statement : Digest
  localAssumptions : AssumptionSet
  deriving DecidableEq, Repr

def PropSpec.key (p : PropSpec) : String × ObligationKind := (p.id, p.kind)

/-- What the requirement owner approves (per final table). -/
structure SpecIdentity where
  target : String
  /-- Commit of the requirement repository (may differ from the implementation repo). -/
  reqCommit : Digest
  mode : Mode
  /-- Active required obligations (for `delta`: the added/changed ones only, REQ-37). -/
  propositions : List PropSpec
  /-- Table-wide approved assumptions (Q-05). -/
  commonAssumptions : AssumptionSet
  /-- Approved observation projection for delta/equivalence (REQ-39). -/
  observationScope : Option Digest
  /-- Approved preservation statement for delta/equivalence (RV-01, Q-06). -/
  preservationStatement : Option Digest
  deriving DecidableEq, Repr

/-- Approved assumptions of one obligation: table-wide ∪ proposition-specific (Q-05). -/
def SpecIdentity.approvedFor (s : SpecIdentity) (p : PropSpec) : AssumptionSet :=
  s.commonAssumptions ++ p.localAssumptions

def SpecIdentity.allAssumptions (s : SpecIdentity) : AssumptionSet :=
  s.commonAssumptions ++ s.propositions.flatMap (·.localAssumptions)

/-- RV-06: obligation keys are unique and an assumption id never denotes two different
definitions. -/
def SpecIdentity.WellFormed (s : SpecIdentity) : Prop :=
  (s.propositions.map PropSpec.key).Nodup ∧
  ∀ a ∈ s.allAssumptions, ∀ b ∈ s.allAssumptions, a.1 = b.1 → a.2 = b.2

instance (s : SpecIdentity) : Decidable s.WellFormed := by
  unfold SpecIdentity.WellFormed; infer_instance

/-- What the evidence was produced against. -/
structure ImplIdentity where
  implCommit : Digest
  /-- Baseline commit for delta / equivalence (REQ-36). -/
  baselineCommit : Option Digest
  /-- Every node of the verified dependency closure with its compiled-SQL digest. -/
  closure : List (String × Digest)
  /-- Compilation settings, materialization, execution context. -/
  configuration : Digest
  semanticsVersion : String
  toolVersions : List (String × String)
  deriving DecidableEq, Repr

structure Approval where
  /-- Authenticity of the approver identity is an external obligation (Q-08). -/
  approver : String
  spec : SpecIdentity
  deriving DecidableEq, Repr

def Approval.ValidFor (a : Approval) (s : SpecIdentity) : Prop := a.spec = s

/-- REQ-04: any change of the approved identity invalidates the approval. -/
theorem approval_invalid_of_change (a : Approval) (s : SpecIdentity) (h : a.spec ≠ s) :
    ¬ a.ValidFor s := h

/-- Stored satisfiability artifact for an assumption set. -/
inductive SatArtifact where
  | witness (d : Digest)
  | contradiction (d : Digest)
  | none
  deriving DecidableEq, Repr

/-- Stored result of one attempt. -/
inductive Artifact where
  /-- Proof term (by digest) and the assumptions it depends on. -/
  | proof (proofDigest : Digest) (used : AssumptionSet)
  | counterexample (witness : Digest)
  | timeout
  | exhausted
  | unsupported
  | toolFailure
  deriving DecidableEq, Repr

/-- Evidence for one obligation. -/
structure ProofEvidence where
  key : String × ObligationKind
  statement : Digest
  impl : ImplIdentity
  artifact : Artifact
  /-- Satisfiability artifact for the obligation's *approved* assumption set (RV-03). -/
  approvedSat : SatArtifact
  /-- Satisfiability artifact for the set the proof *uses* (RV-03). -/
  usedSat : SatArtifact
  deriving DecidableEq, Repr

/-- Evidence for the preservation obligation of delta / equivalence mode (RV-01). -/
structure PreservationEvidence where
  impl : ImplIdentity
  baseline : Digest
  scope : Digest
  statement : Digest
  artifact : Artifact
  deriving DecidableEq, Repr

/-- Conservative reuse criterion (REQ-15, REQ-42): same obligation, statement and
*entire* implementation identity (including the transitive closure). Reused evidence is
still re-checked by the gate under the current approved assumptions. -/
def reusable (ev : ProofEvidence) (key : String × ObligationKind) (statement : Digest)
    (impl : ImplIdentity) : Bool :=
  ev.key == key && ev.statement == statement && ev.impl == impl

theorem reusable_sound (ev : ProofEvidence) (key : String × ObligationKind)
    (statement : Digest) (impl : ImplIdentity) (h : reusable ev key statement impl = true) :
    ev.key = key ∧ ev.statement = statement ∧ ev.impl = impl := by
  simpa [reusable, and_assoc] using h

theorem closure_change_blocks_reuse (ev : ProofEvidence) (key : String × ObligationKind)
    (statement : Digest) (impl : ImplIdentity) (h : ev.impl.closure ≠ impl.closure) :
    reusable ev key statement impl = false := by
  cases hr : reusable ev key statement impl
  · rfl
  · exact absurd (congrArg ImplIdentity.closure (reusable_sound _ _ _ _ hr).2.2) h

theorem semantics_change_blocks_reuse (ev : ProofEvidence) (key : String × ObligationKind)
    (statement : Digest) (impl : ImplIdentity)
    (h : ev.impl.semanticsVersion ≠ impl.semanticsVersion) :
    reusable ev key statement impl = false := by
  cases hr : reusable ev key statement impl
  · rfl
  · exact absurd (congrArg ImplIdentity.semanticsVersion (reusable_sound _ _ _ _ hr).2.2) h

end Flowtract.V04

-- ===== frozen copy of formal/Flowtract/Gate.lean at a3ba0f7e2b15b86023303b44fac0cc96d4a67079 =====

/-!
# Flowtract.Gate — checkers, proof gate, release gate
(REQ-17, REQ-24, REQ-27, D02, D06, I-01, I-05, Q-05, Q-06; RV-01, RV-02, RV-03, RV-07)

## Connection of checkers, propositions, identities, approvals, evidence and gates (RV-02)

* `Interp` is the *meaning* fixed by the trusted elaboration of the approved Lean files:
  which mathematical proposition a statement digest denotes for an implementation
  identity under an assumption set (`holds`), satisfiability of assumption sets, model
  preservation, engine exactness, and assumption truth on a data snapshot.
* `Checkers` are the trusted programs the gate **re-runs on stored artifacts** (kernel
  re-check, axiom audit, counterexample evaluator, satisfiability witness / refutation
  checkers, preservation checker, exactness table, data-check result reader).
* `CheckersSound σ c` states, per checker, the implication from its `true` result to the
  mathematical fact. These are the **external trust obligations** (kernel correctness,
  evaluator correctness, engine conformance tables, snapshot binding). They are
  hypotheses of the theorems below, never axioms, and nothing is "guaranteed" without
  them. A Boolean copied from a report is never consulted: `observe` recomputes every
  verdict-relevant fact from artifacts.

`gate_semantic_sound` / `releaseGate_semantic_sound` then derive, from a passing gate
and sound checkers, the mathematical propositions for the *current* implementation
identity under the *approved* assumptions.
-/

namespace Flowtract.V04

/-! ## Meaning and checkers -/

structure Interp where
  /-- The approved statement holds for the implementation under the assumption set. -/
  holds : ImplIdentity → Digest → AssumptionSet → Prop
  /-- The assumption set is satisfiable (has an admissible input). -/
  sat : ImplIdentity → AssumptionSet → Prop
  /-- Adding assumptions preserves truth (`Core.Outcome.correct_of_stronger_assumptions`
  discharges this for the core contract semantics). -/
  weaken : ∀ i st (a b : AssumptionSet), (∀ x ∈ a, x ∈ b) → holds i st a → holds i st b
  /-- Model-level preservation (impl, baseline, scope, statement). -/
  preservedModel : ImplIdentity → Digest → Digest → Digest → Prop
  /-- Engine semantics is exact (not only over-approximating) for both versions (RV-05). -/
  exact : ImplIdentity → Digest → Prop
  /-- Assumption holds on the data snapshot. -/
  holdsOn : Digest → (String × Digest) → Prop

structure Checkers where
  kernel : ImplIdentity → Digest → AssumptionSet → Digest → Bool
  audit : Digest → Bool
  counterexample : ImplIdentity → Digest → AssumptionSet → Digest → Bool
  satWitness : ImplIdentity → AssumptionSet → Digest → Bool
  satRefutation : ImplIdentity → AssumptionSet → Digest → Bool
  preservation : ImplIdentity → Digest → Digest → Digest → Digest → Bool
  preservationCex : ImplIdentity → Digest → Digest → Digest → Digest → Bool
  exact : ImplIdentity → Digest → Bool
  dataCheck : Digest → (String × Digest) → Digest → Option Bool

/-- External trust obligations, one per checker. -/
structure CheckersSound (σ : Interp) (c : Checkers) : Prop where
  kernel : ∀ i st as prf, c.kernel i st as prf = true → c.audit prf = true → σ.holds i st as
  counterexample : ∀ i st as w, c.counterexample i st as w = true → ¬ σ.holds i st as
  satWitness : ∀ i as d, c.satWitness i as d = true → σ.sat i as
  satRefutation : ∀ i as d, c.satRefutation i as d = true → ¬ σ.sat i as
  preservation : ∀ i b sc st prf, c.preservation i b sc st prf = true → c.audit prf = true →
    σ.preservedModel i b sc st
  preservationCex : ∀ i b sc st w, c.preservationCex i b sc st w = true →
    ¬ σ.preservedModel i b sc st
  exact : ∀ i b, c.exact i b = true → σ.exact i b
  dataPass : ∀ s a d, c.dataCheck s a d = some true → σ.holdsOn s a
  dataFail : ∀ s a d, c.dataCheck s a d = some false → ¬ σ.holdsOn s a

def satResult (c : Checkers) (i : ImplIdentity) (as : AssumptionSet) : SatArtifact → SatResult
  | .witness d => if c.satWitness i as d then .witnessed else .unchecked
  | .contradiction d => if c.satRefutation i as d then .contradictory else .unchecked
  | .none => .unchecked

/-- Observation recomputed from artifacts by the trusted checkers (RV-02). -/
def observe (c : Checkers) (i : ImplIdentity) (s : SpecIdentity) (p : PropSpec)
    (e : ProofEvidence) : Observation :=
  match e.artifact with
  | .proof prf used =>
    .proof (e.statement == p.statement) (c.kernel i p.statement used prf && c.audit prf)
      (withinApproved (s.approvedFor p) used) (satResult c i (s.approvedFor p) e.approvedSat)
      (satResult c i used e.usedSat)
  | .counterexample w => .counterexample (c.counterexample i p.statement (s.approvedFor p) w)
  | .timeout => .timeout
  | .exhausted => .exhausted
  | .unsupported => .unsupported
  | .toolFailure => .toolFailure

def evidenceVerdict (c : Checkers) (i : ImplIdentity) (s : SpecIdentity) (p : PropSpec)
    (e : ProofEvidence) : Verdict :=
  classify (observe c i s p e)

theorem satResult_witnessed {c : Checkers} {i : ImplIdentity} {as : AssumptionSet}
    {a : SatArtifact} (h : satResult c i as a = .witnessed) :
    ∃ d, a = .witness d ∧ c.satWitness i as d = true := by
  cases a with
  | witness d =>
    refine ⟨d, rfl, ?_⟩
    cases hw : c.satWitness i as d <;> simp_all [satResult]
  | contradiction d =>
    cases hr : c.satRefutation i as d <;> simp_all [satResult]
  | none => simp [satResult] at h

theorem observe_proved {c : Checkers} {i : ImplIdentity} {s : SpecIdentity} {p : PropSpec}
    {e : ProofEvidence} (h : evidenceVerdict c i s p e = .proved) :
    ∃ prf used, e.artifact = .proof prf used ∧ e.statement = p.statement ∧
      c.kernel i p.statement used prf = true ∧ c.audit prf = true ∧
      withinApproved (s.approvedFor p) used = true ∧
      ∃ d, e.approvedSat = .witness d ∧ c.satWitness i (s.approvedFor p) d = true := by
  unfold evidenceVerdict at h
  obtain ⟨uS, heq, _⟩ := (classify_proved_iff _).1 h
  cases ha : e.artifact with
  | proof prf used =>
    simp only [observe, ha, Observation.proof.injEq, Bool.and_eq_true, beq_iff_eq] at heq
    obtain ⟨hst, ⟨hk, hau⟩, hw, hsat, _⟩ := heq
    exact ⟨prf, used, rfl, hst, hk, hau, hw, satResult_witnessed hsat⟩
  | counterexample w => simp [observe, ha] at heq
  | timeout | exhausted | unsupported | toolFailure => simp [observe, ha] at heq

theorem withinApproved_sub {approved used : AssumptionSet}
    (h : withinApproved approved used = true) : ∀ x ∈ used, x ∈ approved := by
  intro x hx
  have := List.all_eq_true.1 h x hx
  simpa using this

/-- RV-02 core lemma: PROVED, recomputed by sound checkers, entails the mathematical
statement under the approved assumptions, and their satisfiability (RV-03). -/
theorem proved_semantics (σ : Interp) (c : Checkers) (hc : CheckersSound σ c)
    {i : ImplIdentity} {s : SpecIdentity} {p : PropSpec} {e : ProofEvidence}
    (h : evidenceVerdict c i s p e = .proved) :
    σ.holds i p.statement (s.approvedFor p) ∧ σ.sat i (s.approvedFor p) := by
  obtain ⟨prf, used, _, _, hk, hau, hw, d, _, hsat⟩ := observe_proved h
  exact ⟨σ.weaken _ _ _ _ (withinApproved_sub hw) (hc.kernel _ _ _ _ hk hau),
    hc.satWitness _ _ _ hsat⟩

/-- RV-07 consistency: under sound checkers, PROVED and REFUTED cannot both arise for the
same obligation and identity. Conflicting evidence therefore signals a broken checker or
tampered artifacts, and the gate rejects it regardless (`noConflict`). -/
theorem conflict_implies_unsound (σ : Interp) (c : Checkers) {i : ImplIdentity}
    {s : SpecIdentity} {p : PropSpec} {e₁ e₂ : ProofEvidence}
    (h₁ : evidenceVerdict c i s p e₁ = .proved) (h₂ : evidenceVerdict c i s p e₂ = .refuted) :
    ¬ CheckersSound σ c := by
  intro hc
  have hholds := (proved_semantics σ c hc h₁).1
  unfold evidenceVerdict at h₂
  have heq := (classify_refuted_iff _).1 h₂
  cases ha : e₂.artifact with
  | counterexample w =>
    simp only [observe, ha, Observation.counterexample.injEq] at heq
    exact hc.counterexample _ _ _ _ heq hholds
  | proof prf used => simp [observe, ha] at heq
  | timeout | exhausted | unsupported | toolFailure => simp [observe, ha] at heq

/-! ## Proof gate -/

structure Request where
  target : String
  spec : SpecIdentity
  approval : Option Approval
  impl : ImplIdentity
  evidence : List ProofEvidence
  preservation : List PreservationEvidence
  deriving DecidableEq, Repr

def relevant (r : Request) (p : PropSpec) (e : ProofEvidence) : Bool :=
  e.key == p.key && e.impl == r.impl

/-- At least one PROVED evidence and no REFUTED / INVALID_ASSUMPTIONS evidence for the
same obligation and identity (RV-07). -/
def obligationOk (c : Checkers) (r : Request) (p : PropSpec) : Bool :=
  r.evidence.any (fun e => relevant r p e && evidenceVerdict c r.impl r.spec p e == .proved) &&
  r.evidence.all (fun e => !relevant r p e ||
    (evidenceVerdict c r.impl r.spec p e != .refuted &&
     evidenceVerdict c r.impl r.spec p e != .invalidAssumptions))

def presProved (c : Checkers) (r : Request) (b sc st : Digest) (pe : PreservationEvidence) :
    Bool :=
  pe.impl == r.impl && pe.baseline == b && pe.scope == sc && pe.statement == st &&
    match pe.artifact with
    | .proof prf _ => c.preservation r.impl b sc st prf && c.audit prf
    | _ => false

def presNoCex (c : Checkers) (r : Request) (b sc st : Digest) (pe : PreservationEvidence) :
    Bool :=
  !(pe.impl == r.impl && pe.baseline == b && pe.scope == sc) ||
    match pe.artifact with
    | .counterexample w => !c.preservationCex r.impl b sc st w
    | _ => true

/-- RV-01 / Q-06: in delta and equivalence mode, baseline, approved scope, approved
preservation statement, exactness certificate (RV-05) and a checked preservation proof
without conflicting counterexample are all mandatory. -/
def preservationOk (c : Checkers) (r : Request) : Bool :=
  match r.spec.mode with
  | .full => true
  | _ =>
    match r.impl.baselineCommit, r.spec.observationScope, r.spec.preservationStatement with
    | some b, some sc, some st =>
      c.exact r.impl b && r.preservation.any (presProved c r b sc st) &&
        r.preservation.all (presNoCex c r b sc st)
    | _, _, _ => false

def approvalOk (r : Request) : Bool :=
  match r.approval with
  | some a => a.spec == r.spec
  | none => false

/-- Executable reference proof gate. -/
def gate (c : Checkers) (r : Request) : Bool :=
  decide r.spec.WellFormed && r.spec.target == r.target &&
    (!r.spec.propositions.isEmpty || r.spec.mode != .full) && approvalOk r &&
    r.spec.propositions.all (obligationOk c r) && preservationOk c r

/-- Delta / equivalence preservation condition. -/
def PreservationValid (c : Checkers) (r : Request) : Prop :=
  r.spec.mode ≠ .full → ∃ b sc st,
    r.impl.baselineCommit = some b ∧ r.spec.observationScope = some sc ∧
    r.spec.preservationStatement = some st ∧ c.exact r.impl b = true ∧
    (∃ pe ∈ r.preservation, pe.impl = r.impl ∧ pe.baseline = b ∧ pe.scope = sc ∧
      pe.statement = st ∧ ∃ prf u, pe.artifact = .proof prf u ∧
      c.preservation r.impl b sc st prf = true ∧ c.audit prf = true) ∧
    (∀ pe ∈ r.preservation, pe.impl = r.impl → pe.baseline = b → pe.scope = sc →
      ∀ w, pe.artifact = .counterexample w → c.preservationCex r.impl b sc st w = false)

/-- Semantic acceptance condition of the proof gate. -/
structure GateValid (c : Checkers) (r : Request) : Prop where
  wellFormed : r.spec.WellFormed
  target : r.spec.target = r.target
  nonempty : r.spec.propositions ≠ [] ∨ r.spec.mode ≠ .full
  approved : ∃ a, r.approval = some a ∧ a.ValidFor r.spec
  proved : ∀ p ∈ r.spec.propositions, ∃ e ∈ r.evidence,
    e.key = p.key ∧ e.impl = r.impl ∧ evidenceVerdict c r.impl r.spec p e = .proved
  noConflict : ∀ p ∈ r.spec.propositions, ∀ e ∈ r.evidence, e.key = p.key → e.impl = r.impl →
    evidenceVerdict c r.impl r.spec p e ≠ .refuted ∧
    evidenceVerdict c r.impl r.spec p e ≠ .invalidAssumptions
  preservation : PreservationValid c r

theorem approvalOk_iff (r : Request) :
    approvalOk r = true ↔ ∃ a, r.approval = some a ∧ a.ValidFor r.spec := by
  unfold approvalOk Approval.ValidFor
  cases r.approval <;> simp

theorem obligationOk_sound (c : Checkers) (r : Request) (p : PropSpec)
    (h : obligationOk c r p = true) :
    (∃ e ∈ r.evidence, e.key = p.key ∧ e.impl = r.impl ∧
      evidenceVerdict c r.impl r.spec p e = .proved) ∧
    (∀ e ∈ r.evidence, e.key = p.key → e.impl = r.impl →
      evidenceVerdict c r.impl r.spec p e ≠ .refuted ∧
      evidenceVerdict c r.impl r.spec p e ≠ .invalidAssumptions) := by
  simp only [obligationOk, relevant, Bool.and_eq_true, List.any_eq_true, List.all_eq_true,
    beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq] at h
  obtain ⟨⟨e, he, ⟨hk, hi⟩, hv⟩, hall⟩ := h
  refine ⟨⟨e, he, hk, hi, hv⟩, fun e' he' hk' hi' => ?_⟩
  rcases hall e' he' with hn | hok
  · simp [hk', hi'] at hn
  · exact hok

theorem preservation_core (c : Checkers) (r : Request) (b sc st : Digest)
    (hb : r.impl.baselineCommit = some b) (hs : r.spec.observationScope = some sc)
    (hst : r.spec.preservationStatement = some st)
    (hx : (c.exact r.impl b && r.preservation.any (presProved c r b sc st) &&
        r.preservation.all (presNoCex c r b sc st)) = true) :
    PreservationValid c r := by
  intro _
  simp only [Bool.and_eq_true, List.any_eq_true, List.all_eq_true] at hx
  obtain ⟨⟨hex, pe, hpe, hp⟩, hn⟩ := hx
  refine ⟨b, sc, st, hb, hs, hst, hex, ⟨pe, hpe, ?_⟩, ?_⟩
  · unfold presProved at hp
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    obtain ⟨⟨⟨⟨hi, hbb⟩, hsc⟩, hstt⟩, hart⟩ := hp
    refine ⟨hi, hbb, hsc, hstt, ?_⟩
    cases ha : pe.artifact with
    | proof prf u =>
      rw [ha] at hart
      simp only [Bool.and_eq_true] at hart
      exact ⟨prf, u, rfl, hart.1, hart.2⟩
    | _ => rw [ha] at hart; simp at hart
  · intro pe' hpe' hi hbb hsc w hw
    have := hn pe' hpe'
    unfold presNoCex at this
    simpa [hi, hbb, hsc, hw] using this

theorem preservationOk_sound (c : Checkers) (r : Request) (h : preservationOk c r = true) :
    PreservationValid c r := by
  unfold preservationOk at h
  cases hmode : r.spec.mode with
  | full => intro hm; exact absurd hmode hm
  | delta | equivalence =>
    rw [hmode] at h
    cases hb : r.impl.baselineCommit <;> cases hs : r.spec.observationScope <;>
      cases hst : r.spec.preservationStatement <;> simp only [hb, hs, hst] at h <;>
      first
      | exact absurd h (by decide)
      | exact preservation_core c r _ _ _ hb hs hst h

theorem gate_sound (c : Checkers) (r : Request) (h : gate c r = true) : GateValid c r := by
  simp only [gate, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.or_eq_true,
    Bool.not_eq_true', List.isEmpty_eq_false_iff, bne_iff_ne, ne_eq, approvalOk_iff,
    List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hwf, ht⟩, hne⟩, ha⟩, hobl⟩, hpres⟩ := h
  exact
    { wellFormed := hwf, target := ht, nonempty := hne, approved := ha,
      proved := fun p hp => (obligationOk_sound c r p (hobl p hp)).1,
      noConflict := fun p hp => (obligationOk_sound c r p (hobl p hp)).2,
      preservation := preservationOk_sound c r hpres }

/-- Implementation obligation for any product proof gate. -/
def GateSound (c : Checkers) (g : Request → Bool) : Prop := ∀ r, g r = true → GateValid c r

theorem gate_isSound (c : Checkers) : GateSound c (gate c) := gate_sound c

/-- RV-02 main theorem: a passing sound proof gate with sound checkers yields, for the
current implementation identity, every approved obligation under its approved
assumptions, satisfiability of those assumptions, and — in delta / equivalence mode —
model preservation together with engine exactness for both versions. -/
theorem gate_semantic_sound (σ : Interp) (c : Checkers) (hc : CheckersSound σ c)
    (g : Request → Bool) (hg : GateSound c g) (r : Request) (h : g r = true) :
    (∃ a, r.approval = some a ∧ a.ValidFor r.spec) ∧
    (∀ p ∈ r.spec.propositions,
      σ.holds r.impl p.statement (r.spec.approvedFor p) ∧ σ.sat r.impl (r.spec.approvedFor p)) ∧
    (r.spec.mode ≠ .full → ∃ b sc st, r.impl.baselineCommit = some b ∧
      r.spec.observationScope = some sc ∧ r.spec.preservationStatement = some st ∧
      σ.preservedModel r.impl b sc st ∧ σ.exact r.impl b) := by
  have hv := hg r h
  refine ⟨hv.approved, fun p hp => ?_, fun hm => ?_⟩
  · obtain ⟨e, _, _, _, hpr⟩ := hv.proved p hp
    exact proved_semantics σ c hc hpr
  · obtain ⟨b, sc, st, hb, hs, hst, hex, ⟨pe, _, _, _, _, _, prf, u, _, hpc, hau⟩, _⟩ :=
      hv.preservation hm
    exact ⟨b, sc, st, hb, hs, hst, hc.preservation _ _ _ _ _ hpc hau, hc.exact _ _ hex⟩

/-! ### Rejection theorems (hold for every sound gate) -/

/-- REQ-24: nothing required → reject. -/
theorem empty_rejected (c : Checkers) (g : Request → Bool) (hg : GateSound c g) (r : Request)
    (he : r.spec.propositions = []) (hm : r.spec.mode = .full) : g r ≠ true := by
  intro hp
  rcases (hg r hp).nonempty with h | h
  · exact h he
  · exact h hm

/-- RV-01: delta / equivalence without baseline is rejected. -/
theorem missing_baseline_rejected (c : Checkers) (g : Request → Bool) (hg : GateSound c g)
    (r : Request) (hm : r.spec.mode ≠ .full) (hb : r.impl.baselineCommit = none) :
    g r ≠ true := by
  intro hp
  obtain ⟨b, _, _, hb', _⟩ := (hg r hp).preservation hm
  rw [hb] at hb'
  cases hb'

/-- RV-01: delta / equivalence without a checked preservation proof is rejected. -/
theorem missing_preservation_rejected (c : Checkers) (g : Request → Bool) (hg : GateSound c g)
    (r : Request) (hm : r.spec.mode ≠ .full) (hp0 : r.preservation = []) : g r ≠ true := by
  intro hp
  obtain ⟨_, _, _, _, _, _, _, ⟨pe, hpe, _⟩, _⟩ := (hg r hp).preservation hm
  rw [hp0] at hpe
  cases hpe

/-- RV-01: delta / equivalence without an approved preservation statement is rejected. -/
theorem missing_preservation_statement_rejected (c : Checkers) (g : Request → Bool)
    (hg : GateSound c g) (r : Request) (hm : r.spec.mode ≠ .full)
    (hs : r.spec.preservationStatement = none) : g r ≠ true := by
  intro hp
  obtain ⟨_, _, st, _, _, hst, _⟩ := (hg r hp).preservation hm
  rw [hs] at hst
  cases hst

/-- RV-05: without an exactness certificate, delta / equivalence is rejected. -/
theorem inexact_rejected (c : Checkers) (g : Request → Bool) (hg : GateSound c g)
    (r : Request) (hm : r.spec.mode ≠ .full) (hx : ∀ b, c.exact r.impl b = false) :
    g r ≠ true := by
  intro hp
  obtain ⟨b, _, _, _, _, _, hex, _⟩ := (hg r hp).preservation hm
  rw [hx b] at hex
  cases hex

theorem unapproved_rejected (c : Checkers) (g : Request → Bool) (hg : GateSound c g)
    (r : Request) (hn : r.approval = none) : g r ≠ true := by
  intro hp
  obtain ⟨a, ha, _⟩ := (hg r hp).approved
  rw [hn] at ha
  cases ha

theorem altered_spec_rejected (c : Checkers) (g : Request → Bool) (hg : GateSound c g)
    (r : Request) (a : Approval) (ha : r.approval = some a) (hne : a.spec ≠ r.spec) :
    g r ≠ true := by
  intro hp
  obtain ⟨a', ha', hv⟩ := (hg r hp).approved
  rw [ha] at ha'
  cases ha'
  exact hne hv

/-- RV-06: duplicate obligation keys are rejected. -/
theorem duplicate_keys_rejected (c : Checkers) (g : Request → Bool) (hg : GateSound c g)
    (r : Request) (hd : ¬ (r.spec.propositions.map PropSpec.key).Nodup) : g r ≠ true :=
  fun hp => hd (hg r hp).wellFormed.1

/-- RV-07: a validated counterexample (or contradiction) for a required obligation under
the current identity blocks the gate even if a proof is also present. -/
theorem conflicting_evidence_rejected (c : Checkers) (g : Request → Bool) (hg : GateSound c g)
    (r : Request) (p : PropSpec) (hp : p ∈ r.spec.propositions) (e : ProofEvidence)
    (he : e ∈ r.evidence) (hk : e.key = p.key) (hi : e.impl = r.impl)
    (hbad : evidenceVerdict c r.impl r.spec p e = .refuted ∨
      evidenceVerdict c r.impl r.spec p e = .invalidAssumptions) : g r ≠ true := by
  intro hg'
  have := (hg r hg').noConflict p hp e he hk hi
  rcases hbad with h | h
  · exact this.1 h
  · exact this.2 h

/-- Stale evidence (other implementation identity) never counts. -/
theorem stale_rejected (c : Checkers) (g : Request → Bool) (hg : GateSound c g) (r : Request)
    (p : PropSpec) (hp : p ∈ r.spec.propositions)
    (hstale : ∀ e ∈ r.evidence, e.key = p.key → e.impl ≠ r.impl) : g r ≠ true := by
  intro hg'
  obtain ⟨e, he, hk, hi, _⟩ := (hg r hg').proved p hp
  exact hstale e he hk hi

/-! ## Release gate (I-01, D06, REQ-27, RV-07) -/

structure CheckRecord where
  assumption : String × Digest
  snapshot : Digest
  /-- Stored result artifact; read by the trusted `dataCheck`, never a reported flag. -/
  result : Digest
  deriving DecidableEq, Repr

structure ReleaseRequest where
  proof : Request
  /-- Data snapshot read by the run being released. -/
  snapshot : Digest
  checks : List CheckRecord
  residualChecksPassed : Bool
  orgPolicyApproved : Bool
  deriving DecidableEq, Repr

/-- Confirmed: at least one passing check on the released snapshot and every check of
that assumption on that snapshot passes (no failing or unreadable record, RV-07). -/
def assumptionConfirmed (c : Checkers) (rr : ReleaseRequest) (a : String × Digest) : Bool :=
  rr.checks.any (fun k => k.assumption == a && k.snapshot == rr.snapshot &&
    c.dataCheck k.snapshot a k.result == some true) &&
  rr.checks.all (fun k => !(k.assumption == a && k.snapshot == rr.snapshot) ||
    c.dataCheck k.snapshot a k.result == some true)

def releaseGate (c : Checkers) (rr : ReleaseRequest) : Bool :=
  gate c rr.proof && rr.proof.spec.allAssumptions.all (assumptionConfirmed c rr) &&
    rr.residualChecksPassed && rr.orgPolicyApproved

structure ReleaseValid (c : Checkers) (rr : ReleaseRequest) : Prop where
  proofGate : GateValid c rr.proof
  confirmed : ∀ a ∈ rr.proof.spec.allAssumptions,
    (∃ k ∈ rr.checks, k.assumption = a ∧ k.snapshot = rr.snapshot ∧
      c.dataCheck rr.snapshot a k.result = some true) ∧
    (∀ k ∈ rr.checks, k.assumption = a → k.snapshot = rr.snapshot →
      c.dataCheck rr.snapshot a k.result = some true)
  residual : rr.residualChecksPassed = true
  org : rr.orgPolicyApproved = true

theorem assumptionConfirmed_sound (c : Checkers) (rr : ReleaseRequest) (a : String × Digest)
    (h : assumptionConfirmed c rr a = true) :
    (∃ k ∈ rr.checks, k.assumption = a ∧ k.snapshot = rr.snapshot ∧
      c.dataCheck rr.snapshot a k.result = some true) ∧
    (∀ k ∈ rr.checks, k.assumption = a → k.snapshot = rr.snapshot →
      c.dataCheck rr.snapshot a k.result = some true) := by
  simp only [assumptionConfirmed, Bool.and_eq_true, List.any_eq_true, List.all_eq_true,
    beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨k, hk, ⟨ha, hs⟩, hd⟩, hall⟩ := h
  refine ⟨⟨k, hk, ha, hs, hs ▸ hd⟩, fun k' hk' ha' hs' => ?_⟩
  rcases hall k' hk' with hn | hok
  · simp [ha', hs'] at hn
  · exact hs' ▸ hok

theorem releaseGate_sound (c : Checkers) (rr : ReleaseRequest) (h : releaseGate c rr = true) :
    ReleaseValid c rr := by
  simp only [releaseGate, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨hg, hall⟩, hres⟩, horg⟩ := h
  exact ⟨gate_sound c _ hg, fun a ha => assumptionConfirmed_sound c rr a (hall a ha), hres, horg⟩

def ReleaseSound (c : Checkers) (g : ReleaseRequest → Bool) : Prop :=
  ∀ rr, g rr = true → ReleaseValid c rr

/-- Release semantics: proof-gate guarantees plus truth of every approved assumption
(table-wide and proposition-specific, Q-05) on the released snapshot. -/
theorem releaseGate_semantic_sound (σ : Interp) (c : Checkers) (hc : CheckersSound σ c)
    (g : ReleaseRequest → Bool) (hg : ReleaseSound c g) (rr : ReleaseRequest)
    (h : g rr = true) :
    (∀ p ∈ rr.proof.spec.propositions, σ.holds rr.proof.impl p.statement
      (rr.proof.spec.approvedFor p)) ∧
    ∀ a ∈ rr.proof.spec.allAssumptions, σ.holdsOn rr.snapshot a := by
  have hv := hg rr h
  refine ⟨fun p hp => ?_, fun a ha => ?_⟩
  · obtain ⟨e, _, _, _, hpr⟩ := hv.proofGate.proved p hp
    exact (proved_semantics σ c hc hpr).1
  · obtain ⟨⟨k, _, _, _, hd⟩, _⟩ := hv.confirmed a ha
    exact hc.dataPass _ _ _ hd

/-- RV-07: a failing (or unreadable) check record for an approved assumption on the
released snapshot blocks release, even if another record passes. -/
theorem conflicting_check_rejected (c : Checkers) (g : ReleaseRequest → Bool)
    (hg : ReleaseSound c g) (rr : ReleaseRequest) (a : String × Digest)
    (ha : a ∈ rr.proof.spec.allAssumptions) (k : CheckRecord) (hk : k ∈ rr.checks)
    (hka : k.assumption = a) (hks : k.snapshot = rr.snapshot)
    (hbad : c.dataCheck rr.snapshot a k.result ≠ some true) : g rr ≠ true := by
  intro h
  exact hbad (((hg rr h).confirmed a ha).2 k hk hka hks)

theorem unconfirmed_release_rejected (c : Checkers) (g : ReleaseRequest → Bool)
    (hg : ReleaseSound c g) (rr : ReleaseRequest) (a : String × Digest)
    (ha : a ∈ rr.proof.spec.allAssumptions)
    (hnone : ∀ k ∈ rr.checks, k.assumption = a → k.snapshot ≠ rr.snapshot) : g rr ≠ true := by
  intro h
  obtain ⟨⟨k, hk, hka, hks, _⟩, _⟩ := (hg rr h).confirmed a ha
  exact hnone k hk hka hks

/-! ## CI gate selection (I-05) -/

inductive GateSelection where
  | proof
  | release
  deriving DecidableEq, Repr

def ciDecision (c : Checkers) (sel : GateSelection) (rr : ReleaseRequest) : Bool :=
  match sel with
  | .proof => gate c rr.proof
  | .release => releaseGate c rr

theorem ciDecision_sound (c : Checkers) (sel : GateSelection) (rr : ReleaseRequest)
    (h : ciDecision c sel rr = true) :
    (sel = .proof → GateValid c rr.proof) ∧ (sel = .release → ReleaseValid c rr) := by
  cases sel with
  | proof => exact And.intro (fun _ => gate_sound c _ h) (fun h' => nomatch h')
  | release => exact And.intro (fun h' => nomatch h') (fun _ => releaseGate_sound c _ h)

/-- Separate report channels (REQ-16, REQ-27, REQ-41, Q-10, I-05). -/
structure ObligationReport where
  key : String × ObligationKind
  verdict : Verdict
  /-- Recorded independently of the verdict (Q-10). -/
  kernelChecked : Bool
  approvedSat : SatResult
  usedSat : SatResult
  deriving Repr

structure Report where
  mode : Mode
  obligations : List ObligationReport
  preservation : Option Bool
  dataChecks : List CheckRecord
  residualTests : List String
  selection : GateSelection
  proofGate : Bool
  releaseGate : Option Bool
  deriving Repr

end Flowtract.V04

-- ===== frozen copy of formal/Flowtract/Repository.lean at a3ba0f7e2b15b86023303b44fac0cc96d4a67079 =====

/-!
# Flowtract.Repository — persistent requirement sets (REQ-43, REQ-44; RV-04)

Per final table the requirement repository holds the active obligations (id and
statement digest). A transition `old → new` of one table at one base version is valid
only if

* ids are unique in `old`, `new` and the change log (one record per id);
* every change record **applies to this transition** (same table, same base version)
  and its kind matches the actual effect exactly:
  - `add`: id absent from `old`, present in `new` with the recorded digest;
  - `modify`: id present in `old` with the recorded old digest and in `new` with a
    *different* recorded new digest;
  - `retire`: id present in `old` with the recorded old digest and absent from `new`;
* every difference between `old` and `new` is covered by a record.

Consequences (proved): removal needs a `retire` record (`removal_requires_retire`); a
`modify` record can never delete; records of another table / base version or records
without effect are rejected.
-/

namespace Flowtract.V04.Repository


structure Entry where
  id : String
  digest : Digest
  deriving DecidableEq, Repr

inductive ChangeKind where
  | add
  | modify
  | retire
  deriving DecidableEq, Repr

structure Change where
  table : String
  /-- Version (digest) of the requirement set this change was approved against. -/
  baseVersion : Digest
  kind : ChangeKind
  id : String
  oldDigest : Option Digest
  newDigest : Option Digest
  approver : String
  deriving DecidableEq, Repr

structure Transition where
  table : String
  baseVersion : Digest
  old : List Entry
  new : List Entry
  log : List Change
  deriving DecidableEq, Repr

def Effect (t : Transition) (c : Change) : Prop :=
  match c.kind, c.oldDigest, c.newDigest with
  | .add, none, some d => (∀ e ∈ t.old, e.id ≠ c.id) ∧ ⟨c.id, d⟩ ∈ t.new
  | .modify, some d₀, some d₁ => d₀ ≠ d₁ ∧ ⟨c.id, d₀⟩ ∈ t.old ∧ ⟨c.id, d₁⟩ ∈ t.new
  | .retire, some d₀, none => ⟨c.id, d₀⟩ ∈ t.old ∧ ∀ e ∈ t.new, e.id ≠ c.id
  | _, _, _ => False

def Applies (t : Transition) (c : Change) : Prop :=
  c.table = t.table ∧ c.baseVersion = t.baseVersion ∧ Effect t c

structure TransitionValid (t : Transition) : Prop where
  oldIds : (t.old.map (·.id)).Nodup
  newIds : (t.new.map (·.id)).Nodup
  logIds : (t.log.map (·.id)).Nodup
  applies : ∀ c ∈ t.log, Applies t c
  coverOld : ∀ e ∈ t.old, e ∈ t.new ∨ ∃ c ∈ t.log, c.id = e.id
  coverNew : ∀ e ∈ t.new, e ∈ t.old ∨ ∃ c ∈ t.log, c.id = e.id

def effectOk (t : Transition) (c : Change) : Bool :=
  match c.kind, c.oldDigest, c.newDigest with
  | .add, none, some d => t.old.all (·.id != c.id) && t.new.contains ⟨c.id, d⟩
  | .modify, some d₀, some d₁ => d₀ != d₁ && t.old.contains ⟨c.id, d₀⟩ && t.new.contains ⟨c.id, d₁⟩
  | .retire, some d₀, none => t.old.contains ⟨c.id, d₀⟩ && t.new.all (·.id != c.id)
  | _, _, _ => false

def checkTransition (t : Transition) : Bool :=
  decide (t.old.map (·.id)).Nodup && decide (t.new.map (·.id)).Nodup &&
  decide (t.log.map (·.id)).Nodup &&
  t.log.all (fun c => c.table == t.table && c.baseVersion == t.baseVersion && effectOk t c) &&
  t.old.all (fun e => t.new.contains e || t.log.any (·.id == e.id)) &&
  t.new.all (fun e => t.old.contains e || t.log.any (·.id == e.id))

theorem effectOk_sound (t : Transition) (c : Change) (h : effectOk t c = true) : Effect t c := by
  unfold effectOk at h
  unfold Effect
  cases hk : c.kind <;> cases ho : c.oldDigest <;> cases hn : c.newDigest <;>
    simp_all [List.all_eq_true, bne_iff_ne]

theorem checkTransition_sound (t : Transition) (h : checkTransition t = true) :
    TransitionValid t := by
  simp only [checkTransition, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    beq_iff_eq, Bool.or_eq_true, List.contains_iff_mem, List.any_eq_true] at h
  obtain ⟨⟨⟨⟨⟨ho, hn⟩, hl⟩, happ⟩, hco⟩, hcn⟩ := h
  refine ⟨ho, hn, hl, fun c hc => ?_, hco, hcn⟩
  obtain ⟨⟨htab, hbase⟩, heff⟩ := happ c hc
  exact ⟨htab, hbase, effectOk_sound t c heff⟩

/-- RV-04: removing an obligation requires a `retire` record for it; in particular a
`modify` (or `add`) record can never be used to delete. -/
theorem removal_requires_retire (t : Transition) (hv : TransitionValid t) (e : Entry)
    (he : e ∈ t.old) (hgone : ∀ e' ∈ t.new, e'.id ≠ e.id) :
    ∃ c ∈ t.log, c.id = e.id ∧ c.kind = .retire := by
  rcases hv.coverOld e he with hin | ⟨c, hc, hid⟩
  · exact absurd rfl (hgone e hin)
  · refine ⟨c, hc, hid, ?_⟩
    obtain ⟨_, _, heff⟩ := hv.applies c hc
    unfold Effect at heff
    cases hk : c.kind with
    | retire => rfl
    | add =>
      cases ho : c.oldDigest <;> cases hn : c.newDigest <;> simp only [hk, ho, hn] at heff
      exact absurd hid.symm (heff.1 e he)
    | modify =>
      cases ho : c.oldDigest <;> cases hn : c.newDigest <;> simp only [hk, ho, hn] at heff
      exact absurd hid (hgone _ heff.2.2)

/-- RV-04: a record for another table or another base version is rejected. -/
theorem foreign_record_rejected (t : Transition) (c : Change) (hc : c ∈ t.log)
    (hf : c.table ≠ t.table ∨ c.baseVersion ≠ t.baseVersion) : ¬ TransitionValid t := by
  intro hv
  obtain ⟨htab, hbase, _⟩ := hv.applies c hc
  rcases hf with h | h
  · exact h htab
  · exact h hbase

/-- RV-04: a record without the effect of its kind is rejected (no reuse of records
that do not describe this transition). -/
theorem ineffective_record_rejected (t : Transition) (c : Change) (hc : c ∈ t.log)
    (hn : ¬ Effect t c) : ¬ TransitionValid t :=
  fun hv => hn (hv.applies c hc).2.2

/-! ### Examples -/

def p1 : Entry := ⟨"P1", "d1"⟩
def p2 : Entry := ⟨"P2", "d2"⟩

def chg (k : ChangeKind) (id : String) (o n : Option Digest) : Change :=
  { table := "mart.sales", baseVersion := "v1", kind := k, id, oldDigest := o, newDigest := n,
    approver := "owner" }

def tr (old new : List Entry) (log : List Change) : Transition :=
  { table := "mart.sales", baseVersion := "v1", old, new, log }

/-- Silent deletion rejected. -/
example : checkTransition (tr [p1, p2] [p1] []) = false := by decide
/-- Deletion via a `modify` record rejected. -/
example : checkTransition (tr [p1, p2] [p1] [chg .modify "P2" (some "d2") (some "d2'")])
    = false := by decide
/-- Proper retirement accepted. -/
example : checkTransition (tr [p1, p2] [p1] [chg .retire "P2" (some "d2") none]) = true := by
  decide
/-- Proper modification accepted. -/
example : checkTransition (tr [p1] [⟨"P1", "d1'"⟩] [chg .modify "P1" (some "d1") (some "d1'")])
    = true := by decide
/-- Record without effect (unused `add`) rejected. -/
example : checkTransition (tr [p1] [p1] [chg .add "P3" none (some "d3")]) = false := by decide
/-- Record approved against another base version rejected. -/
example : checkTransition (tr [p1, p2] [p1]
    [{ chg .retire "P2" (some "d2") none with baseVersion := "v0" }]) = false := by decide
/-- Record of another table rejected. -/
example : checkTransition (tr [p1, p2] [p1]
    [{ chg .retire "P2" (some "d2") none with table := "mart.other" }]) = false := by decide

end Flowtract.V04.Repository

-- ===== frozen copy of formal/Flowtract/Dependency.lean at a3ba0f7e2b15b86023303b44fac0cc96d4a67079 =====

namespace Flowtract.V04.Dependency

inductive NodeKind where
  | table
  | view
  | incremental
  | operation
  deriving DecidableEq, Repr

structure Node where
  name : String
  kind : NodeKind
  /-- Other names under which SQL may refer to this node (e.g. unqualified names). -/
  aliases : List String
  declaredDeps : List String
  sqlRefs : List String
  deriving DecidableEq, Repr

structure Graph where
  nodes : List Node
  sources : List String
  deriving DecidableEq, Repr

def Graph.find? (g : Graph) (n : String) : Option Node := g.nodes.find? (·.name == n)

/-- Everything a reference string may denote. -/
def Graph.candidates (g : Graph) (ref : String) : List String :=
  (g.nodes.filter fun nd => nd.name == ref || nd.aliases.contains ref).map (·.name) ++
    g.sources.filter (· == ref)

/-- Unique resolution; `none` if unresolved or ambiguous. -/
def Graph.resolve (g : Graph) (ref : String) : Option String :=
  match g.candidates ref with
  | [x] => some x
  | _ => none

/-- DAG dependency edge (state self-references are not edges). -/
def Edge (g : Graph) (a b : String) : Prop :=
  ∃ node, g.find? a = some node ∧ b ∈ node.declaredDeps

inductive Path (g : Graph) : String → String → Prop
  | single {a b : String} : Edge g a b → Path g a b
  | tail {a b c : String} : Path g a b → Edge g b c → Path g a c

inductive Reach (g : Graph) (root : String) : String → Prop
  | refl : Reach g root root
  | step {m d : String} : Reach g root m → Edge g m d → Reach g root d

def nodeOk (g : Graph) (S : List String) (n : String) : Bool :=
  match g.find? n with
  | none => false
  | some node =>
    node.sqlRefs.all (fun r =>
      match g.resolve r with
      | some x => if x == n then node.kind == .incremental else node.declaredDeps.contains x
      | none => false) &&
    node.declaredDeps.all (fun d =>
      (g.sources.contains d || (S.contains d && decide (S.idxOf d < S.idxOf n))) &&
      node.sqlRefs.any (fun r => g.resolve r == some d))

def checkClosure (g : Graph) (root : String) (S : List String) : Bool :=
  decide (g.nodes.map (·.name)).Nodup && decide S.Nodup && S.contains root &&
    g.sources.all (fun s => g.nodes.all (fun nd => nd.name != s)) && S.all (nodeOk g S)

theorem find?_name {g : Graph} {n : String} {node : Node} (h : g.find? n = some node) :
    node.name = n ∧ node ∈ g.nodes := by
  unfold Graph.find? at h
  exact ⟨by simpa using List.find?_some h, List.mem_of_find?_eq_some h⟩

structure Facts (g : Graph) (root : String) (S : List String) : Prop where
  root : root ∈ S
  disjoint : ∀ s ∈ g.sources, ∀ nd ∈ g.nodes, nd.name ≠ s
  inS : ∀ n ∈ S, ∃ node, g.find? n = some node ∧
    (∀ r ∈ node.sqlRefs, ∃ x, g.resolve r = some x ∧
      (x = n → node.kind = .incremental) ∧ (x ≠ n → x ∈ node.declaredDeps)) ∧
    (∀ d ∈ node.declaredDeps, (d ∈ g.sources ∨ (d ∈ S ∧ S.idxOf d < S.idxOf n)) ∧
      ∃ r ∈ node.sqlRefs, g.resolve r = some d)
  namesNodup : (g.nodes.map (·.name)).Nodup
  closureNodup : S.Nodup

theorem checkClosure_facts (g : Graph) (root : String) (S : List String)
    (h : checkClosure g root S = true) : Facts g root S := by
  simp only [checkClosure, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem,
    List.all_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨⟨hnd, hsnd⟩, hroot⟩, hdisj⟩, hall⟩ := h
  refine ⟨hroot, fun s hs nd hnd' => hdisj s hs nd hnd', fun n hn => ?_, hnd, hsnd⟩
  have hc := hall n hn
  cases hf : g.find? n with
  | none => simp [nodeOk, hf] at hc
  | some node =>
    simp only [nodeOk, hf, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
      Bool.or_eq_true, List.contains_iff_mem, decide_eq_true_eq, beq_iff_eq] at hc
    obtain ⟨hrefs, hdeps⟩ := hc
    refine ⟨node, rfl, fun r hr => ?_, fun d hd => hdeps d hd⟩
    have := hrefs r hr
    cases hres : g.resolve r with
    | none => simp [hres] at this
    | some x =>
      rw [hres] at this
      refine ⟨x, rfl, fun hx => ?_, fun hx => ?_⟩
      · simpa [hx] using this
      · simpa [hx] using this

theorem edge_from_S {g : Graph} {root : String} {S : List String} (F : Facts g root S)
    {a b : String} (ha : a ∈ S) (he : Edge g a b) :
    b ∈ g.sources ∨ (b ∈ S ∧ S.idxOf b < S.idxOf a) := by
  obtain ⟨node, hf, hb⟩ := he
  obtain ⟨node', hf', _, hdeps⟩ := F.inS a ha
  rw [hf] at hf'
  cases hf'
  exact (hdeps b hb).1

theorem no_edge_from_source {g : Graph} {root : String} {S : List String} (F : Facts g root S)
    {a b : String} (ha : a ∈ g.sources) (he : Edge g a b) : False := by
  obtain ⟨node, hf, _⟩ := he
  obtain ⟨hname, hmem⟩ := find?_name hf
  exact F.disjoint a ha node hmem hname

/-- Transitive dependency closure is contained in `S` ∪ sources. -/
theorem checkClosure_closed (g : Graph) (root : String) (S : List String)
    (h : checkClosure g root S = true) : ∀ n, Reach g root n → n ∈ S ∨ n ∈ g.sources := by
  have F := checkClosure_facts g root S h
  intro n hr
  induction hr with
  | refl => exact Or.inl F.root
  | step _ he ih =>
    rcases ih with hm | hm
    · rcases edge_from_S F hm he with hs | ⟨hS, _⟩
      · exact Or.inr hs
      · exact Or.inl hS
    · exact (no_edge_from_source F hm he).elim

theorem path_decreases {g : Graph} {root : String} {S : List String} (F : Facts g root S)
    {a b : String} (ha : a ∈ S) (hp : Path g a b) :
    b ∈ g.sources ∨ (b ∈ S ∧ S.idxOf b < S.idxOf a) := by
  induction hp with
  | single he => exact edge_from_S F ha he
  | tail _ he ih =>
    rcases ih with hs | ⟨hS, hlt⟩
    · exact (no_edge_from_source F hs he).elim
    · rcases edge_from_S F hS he with hs' | ⟨hS', hlt'⟩
      · exact Or.inl hs'
      · exact Or.inr ⟨hS', Nat.lt_trans hlt' hlt⟩

/-- RV-06: no node of the closure lies on a dependency cycle. -/
theorem checkClosure_acyclic (g : Graph) (root : String) (S : List String)
    (h : checkClosure g root S = true) : ∀ n, Reach g root n → ¬ Path g n n := by
  have F := checkClosure_facts g root S h
  intro n hr hp
  rcases checkClosure_closed g root S h n hr with hS | hs
  · rcases path_decreases F hS hp with hs | ⟨_, hlt⟩
    · obtain ⟨node, hf, _⟩ := F.inS n hS
      obtain ⟨hname, hmem⟩ := find?_name hf
      exact F.disjoint n hs node hmem hname
    · exact Nat.lt_irrefl _ hlt
  · cases hp with
    | single he => exact no_edge_from_source F hs he
    | tail _ _ =>
      rename_i b hpb heb
      exact (path_first_source F hs hpb)
where
  path_first_source {g : Graph} {root : String} {S : List String} (F : Facts g root S)
      {a b : String} (ha : a ∈ g.sources) (hp : Path g a b) : False := by
    induction hp with
    | single he => exact no_edge_from_source F ha he
    | tail _ _ ih => exact ih

/-- RV-06: every SQL reference resolves to exactly one object; a self-reference is
allowed only as incremental state and is not a dependency. -/
theorem checkClosure_refs (g : Graph) (root : String) (S : List String)
    (h : checkClosure g root S = true) : ∀ n ∈ S, ∃ node, g.find? n = some node ∧
      n ∉ node.declaredDeps ∧
      ∀ r ∈ node.sqlRefs, ∃ x, g.resolve r = some x ∧
        (x = n → node.kind = .incremental) ∧ (x ≠ n → x ∈ node.declaredDeps) := by
  have F := checkClosure_facts g root S h
  intro n hn
  obtain ⟨node, hf, hrefs, hdeps⟩ := F.inS n hn
  refine ⟨node, hf, fun hself => ?_, hrefs⟩
  rcases (hdeps n hself).1 with hs | ⟨_, hlt⟩
  · obtain ⟨hname, hmem⟩ := find?_name hf
    exact F.disjoint n hs node hmem hname
  · exact Nat.lt_irrefl _ hlt

theorem checkClosure_unique_names (g : Graph) (root : String) (S : List String)
    (h : checkClosure g root S = true) : (g.nodes.map (·.name)).Nodup :=
  (checkClosure_facts g root S h).namesNodup

/-! ### Examples -/

def salesNode : Node :=
  { name := "mart.sales", kind := .table, aliases := [], declaredDeps := ["stg.orders"],
    sqlRefs := ["stg.orders"] }

def ordersNode : Node :=
  { name := "stg.orders", kind := .view, aliases := ["orders"], declaredDeps := ["raw.orders"],
    sqlRefs := ["raw.orders"] }

def exGraph : Graph := { nodes := [salesNode, ordersNode], sources := ["raw.orders"] }

/-- Positive: complete closure in topological order. -/
example : checkClosure exGraph "mart.sales" ["stg.orders", "mart.sales"] = true := by decide

/-- Negative: order violates dependencies (certificate is not topological). -/
example : checkClosure exGraph "mart.sales" ["mart.sales", "stg.orders"] = false := by decide

/-- Negative: missing transitive dependency. -/
example : checkClosure exGraph "mart.sales" ["mart.sales"] = false := by decide

/-- Positive: an incremental model that reads its own previous state. -/
def incSales : Node :=
  { salesNode with kind := .incremental, sqlRefs := ["stg.orders", "mart.sales"] }

example : checkClosure { exGraph with nodes := [incSales, ordersNode] } "mart.sales"
    ["stg.orders", "mart.sales"] = true := by decide

/-- Negative: the same self-reference in a non-incremental table. -/
def selfTable : Node := { salesNode with sqlRefs := ["stg.orders", "mart.sales"] }

example : checkClosure { exGraph with nodes := [selfTable, ordersNode] } "mart.sales"
    ["stg.orders", "mart.sales"] = false := by decide

end Flowtract.V04.Dependency
