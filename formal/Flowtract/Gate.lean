import Flowtract.Identity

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

namespace Flowtract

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

end Flowtract
