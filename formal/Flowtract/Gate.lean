import Flowtract.Identity
import Flowtract.Dependency
import Flowtract.Repository

/-!
# Flowtract.Gate — checkers, proof gate, release gate
(REQ-17, REQ-24, REQ-26, REQ-27, REQ-43, D02, D06, I-01, I-05, Q-05, Q-06;
 RV-01, RV-02, RV-03, RV-07, RV-08, RV-09, RV-10, RV-11; N-05)

## Connection of checkers, propositions, identities, approvals, evidence and gates (RV-02)

* `Interp` is the *meaning* fixed by the trusted elaboration of the approved Lean files.
* `Checkers` are the trusted programs the gate **re-runs on stored artifacts**: kernel
  re-check, axiom audit, counterexample evaluator, satisfiability checkers, preservation
  checker, exactness table, data-check result reader, compiled-artifact reader (RV-09),
  requirement-repository reader (RV-10), release-policy registry and attestation verifier
  (RV-11).
* `CheckersSound σ c` lists, per checker, the implication from its result to the
  mathematical / real-world fact. These are the **external trust obligations**; they are
  hypotheses, never axioms.

## Acceptance conditions
* Proof gate (`GateValid`): well-formed approved spec, approval, **checked dependency
  closure bound to `ImplIdentity`** (RV-09), **required set equal to the active
  requirement set of the requirement commit** (full) or to the change-log delta (delta)
  (RV-10), every obligation PROVED without conflicting evidence (RV-07), and in delta /
  equivalence mode a PROVED preservation obligation under approved, satisfiable
  preservation assumptions (RV-01, RV-08) plus exactness (RV-05).
* Release gate (`ReleaseValid`): proof gate, every approved assumption (table-wide,
  proposition-specific, preservation) confirmed on the released snapshot, and every
  residual check and the organizational approval required by the **trusted release
  policy of the target** attested for the current implementation, snapshot and execution
  context by verified attestations (RV-11). No self-declared Boolean is consulted.

Both reference gates are proved sound **and complete** w.r.t. these conditions (N-05).
-/

namespace Flowtract

/-! ## Release attestations and policy (RV-11) -/

inductive AttestKind where
  | residual (name : String)
  | orgApproval
  deriving DecidableEq, Repr

/-- A signed statement by `issuer` about `subject` in a given snapshot and execution
context. Authenticity and issuer authorization are checked by `Checkers.attestation`. -/
structure Attestation where
  kind : AttestKind
  issuer : String
  subject : ImplIdentity
  snapshot : Digest
  context : Digest
  record : Digest
  deriving DecidableEq, Repr

/-- Release policy of a target, read from the trusted organizational policy registry. -/
structure ReleasePolicy where
  residualChecks : List String
  approvers : List String
  deriving DecidableEq, Repr

/-! ## Meaning and checkers -/

structure Interp where
  holds : ImplIdentity → Digest → AssumptionSet → Prop
  sat : ImplIdentity → AssumptionSet → Prop
  weaken : ∀ i st (a b : AssumptionSet), (∀ x ∈ a, x ∈ b) → holds i st a → holds i st b
  /-- Model-level preservation (impl, baseline, scope, statement) under an assumption set. -/
  preservedModel : ImplIdentity → Digest → Digest → Digest → AssumptionSet → Prop
  presWeaken : ∀ i b sc st (a a' : AssumptionSet), (∀ x ∈ a, x ∈ a') →
    preservedModel i b sc st a → preservedModel i b sc st a'
  exact : ImplIdentity → Digest → Prop
  holdsOn : Digest → (String × Digest) → Prop
  /-- The real-world fact stated by an attestation (residual check passed / approval). -/
  attested : Attestation → Prop

structure Checkers where
  kernel : ImplIdentity → Digest → AssumptionSet → Digest → Bool
  audit : Digest → Bool
  counterexample : ImplIdentity → Digest → AssumptionSet → Digest → Bool
  satWitness : ImplIdentity → AssumptionSet → Digest → Bool
  satRefutation : ImplIdentity → AssumptionSet → Digest → Bool
  preservation : ImplIdentity → Digest → Digest → Digest → AssumptionSet → Digest → Bool
  preservationCex : ImplIdentity → Digest → Digest → Digest → AssumptionSet → Digest → Bool
  exact : ImplIdentity → Digest → Bool
  dataCheck : Digest → (String × Digest) → Digest → Option Bool
  /-- Reader of the official compiled artifact (RV-09). -/
  graph : Digest → Option Dependency.Graph
  /-- Reader of the requirement repository: commit, table → version content (RV-10). -/
  reqStore : Digest → String → Option Repository.ReqVersion
  /-- Reader of the approved change log between two requirement commits (RV-10). -/
  reqLog : Digest → Digest → String → Option (List Repository.Change)
  /-- Organizational release-policy registry (RV-11). -/
  policy : String → Option ReleasePolicy
  /-- Attestation verifier: `some true` authentic and positive, `some false` authentic
  and negative, `none` not authentic / unreadable (RV-11). -/
  attestation : Attestation → Option Bool

/-- External trust obligations, one per checker. The readers `graph`, `reqStore`,
`reqLog` and `policy` are trusted for *faithfulness* to their sources (CLI artifact,
requirement repository commit, policy registry); this is stated in `TrustBoundary` and
needs no `Interp` counterpart. -/
structure CheckersSound (σ : Interp) (c : Checkers) : Prop where
  kernel : ∀ i st as prf, c.kernel i st as prf = true → c.audit prf = true → σ.holds i st as
  counterexample : ∀ i st as w, c.counterexample i st as w = true → ¬ σ.holds i st as
  satWitness : ∀ i as d, c.satWitness i as d = true → σ.sat i as
  satRefutation : ∀ i as d, c.satRefutation i as d = true → ¬ σ.sat i as
  preservation : ∀ i b sc st as prf, c.preservation i b sc st as prf = true →
    c.audit prf = true → σ.preservedModel i b sc st as
  preservationCex : ∀ i b sc st as w, c.preservationCex i b sc st as w = true →
    ¬ σ.preservedModel i b sc st as
  exact : ∀ i b, c.exact i b = true → σ.exact i b
  dataPass : ∀ s a d, c.dataCheck s a d = some true → σ.holdsOn s a
  dataFail : ∀ s a d, c.dataCheck s a d = some false → ¬ σ.holdsOn s a
  attPass : ∀ a, c.attestation a = some true → σ.attested a
  attFail : ∀ a, c.attestation a = some false → ¬ σ.attested a

def satResult (c : Checkers) (i : ImplIdentity) (as : AssumptionSet) : SatArtifact → SatResult
  | .witness d => if c.satWitness i as d then .witnessed else .unchecked
  | .contradiction d => if c.satRefutation i as d then .contradictory else .unchecked
  | .none => .unchecked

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

/-- Observation of one attempt, recomputed by the checkers (RV-02). `proofCheck` and
`cexCheck` are the statement-specific checkers; `approved` the approved assumptions. -/
def observeWith (c : Checkers) (i : ImplIdentity) (proofCheck : AssumptionSet → Digest → Bool)
    (cexCheck : Digest → Bool) (stmtOk : Bool) (approved : AssumptionSet)
    (a : Artifact) (aSat uSat : SatArtifact) : Observation :=
  match a with
  | .proof prf used =>
    .proof stmtOk (proofCheck used prf && c.audit prf) (withinApproved approved used)
      (satResult c i approved aSat) (satResult c i used uSat)
  | .counterexample w => .counterexample (cexCheck w)
  | .timeout => .timeout
  | .exhausted => .exhausted
  | .unsupported => .unsupported
  | .toolFailure => .toolFailure

theorem observeWith_proved {c : Checkers} {i : ImplIdentity}
    {pc : AssumptionSet → Digest → Bool} {cc : Digest → Bool} {sm : Bool} {ap : AssumptionSet}
    {a : Artifact} {aS uS : SatArtifact}
    (h : classify (observeWith c i pc cc sm ap a aS uS) = .proved) :
    ∃ prf used, a = .proof prf used ∧ sm = true ∧ pc used prf = true ∧ c.audit prf = true ∧
      withinApproved ap used = true ∧ ∃ d, aS = .witness d ∧ c.satWitness i ap d = true := by
  obtain ⟨uS', heq, _⟩ := (classify_proved_iff _).1 h
  cases a with
  | proof prf used =>
    simp only [observeWith, Observation.proof.injEq, Bool.and_eq_true] at heq
    obtain ⟨hst, ⟨hk, hau⟩, hw, hsat, _⟩ := heq
    exact ⟨prf, used, rfl, hst, hk, hau, hw, satResult_witnessed hsat⟩
  | counterexample w => simp [observeWith] at heq
  | timeout | exhausted | unsupported | toolFailure => simp [observeWith] at heq

theorem observeWith_refuted {c : Checkers} {i : ImplIdentity}
    {pc : AssumptionSet → Digest → Bool} {cc : Digest → Bool} {sm : Bool} {ap : AssumptionSet}
    {a : Artifact} {aS uS : SatArtifact}
    (h : classify (observeWith c i pc cc sm ap a aS uS) = .refuted) :
    ∃ w, a = .counterexample w ∧ cc w = true := by
  have heq := (classify_refuted_iff _).1 h
  cases a with
  | counterexample w =>
    simp only [observeWith, Observation.counterexample.injEq] at heq
    exact ⟨w, rfl, heq⟩
  | proof prf used => simp [observeWith] at heq
  | timeout | exhausted | unsupported | toolFailure => simp [observeWith] at heq

def evidenceVerdict (c : Checkers) (i : ImplIdentity) (s : SpecIdentity) (p : PropSpec)
    (e : ProofEvidence) : Verdict :=
  classify (observeWith c i (fun used prf => c.kernel i p.statement used prf)
    (fun w => c.counterexample i p.statement (s.approvedFor p) w) (e.statement == p.statement)
    (s.approvedFor p) e.artifact e.approvedSat e.usedSat)

theorem withinApproved_sub {approved used : AssumptionSet}
    (h : withinApproved approved used = true) : ∀ x ∈ used, x ∈ approved := by
  intro x hx
  have := List.all_eq_true.1 h x hx
  simpa using this

/-- RV-02 core lemma. -/
theorem proved_semantics (σ : Interp) (c : Checkers) (hc : CheckersSound σ c)
    {i : ImplIdentity} {s : SpecIdentity} {p : PropSpec} {e : ProofEvidence}
    (h : evidenceVerdict c i s p e = .proved) :
    σ.holds i p.statement (s.approvedFor p) ∧ σ.sat i (s.approvedFor p) := by
  obtain ⟨prf, used, _, _, hk, hau, hw, d, _, hsat⟩ := observeWith_proved h
  exact ⟨σ.weaken _ _ _ _ (withinApproved_sub hw) (hc.kernel _ _ _ _ hk hau),
    hc.satWitness _ _ _ hsat⟩

/-- RV-07 consistency: under sound checkers PROVED and REFUTED cannot coexist. -/
theorem conflict_implies_unsound (σ : Interp) (c : Checkers) {i : ImplIdentity}
    {s : SpecIdentity} {p : PropSpec} {e₁ e₂ : ProofEvidence}
    (h₁ : evidenceVerdict c i s p e₁ = .proved) (h₂ : evidenceVerdict c i s p e₂ = .refuted) :
    ¬ CheckersSound σ c := by
  intro hc
  obtain ⟨w, _, hw⟩ := observeWith_refuted h₂
  exact hc.counterexample _ _ _ _ hw (proved_semantics σ c hc h₁).1

/-! ## Generic acceptance patterns -/

/-- Some relevant item is PROVED and no relevant item is REFUTED / INVALID (RV-07). -/
def provedNoConflict {α : Type} (xs : List α) (rel : α → Bool) (v : α → Verdict) : Bool :=
  xs.any (fun x => rel x && v x == .proved) &&
  xs.all (fun x => !rel x || (v x != .refuted && v x != .invalidAssumptions))

def ProvedNoConflict {α : Type} (xs : List α) (rel : α → Bool) (v : α → Verdict) : Prop :=
  (∃ x ∈ xs, rel x = true ∧ v x = .proved) ∧
  (∀ x ∈ xs, rel x = true → v x ≠ .refuted ∧ v x ≠ .invalidAssumptions)

theorem provedNoConflict_iff {α : Type} (xs : List α) (rel : α → Bool) (v : α → Verdict) :
    provedNoConflict xs rel v = true ↔ ProvedNoConflict xs rel v := by
  unfold provedNoConflict ProvedNoConflict
  simp only [Bool.and_eq_true, List.any_eq_true, List.all_eq_true, beq_iff_eq, Bool.or_eq_true,
    Bool.not_eq_true', bne_iff_ne, ne_eq]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun x hx hr => ?_⟩
    rcases h2 x hx with h | h
    · simp [hr] at h
    · exact h
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun x hx => ?_⟩
    by_cases hr : rel x = true
    · exact Or.inr (h2 x hx hr)
    · exact Or.inl (by simpa using hr)

/-- Some relevant item is positively confirmed and every relevant item is (RV-07). -/
def confirmedBy {α : Type} (xs : List α) (rel ok : α → Bool) : Bool :=
  xs.any (fun x => rel x && ok x) && xs.all (fun x => !rel x || ok x)

def ConfirmedBy {α : Type} (xs : List α) (rel ok : α → Bool) : Prop :=
  (∃ x ∈ xs, rel x = true ∧ ok x = true) ∧ (∀ x ∈ xs, rel x = true → ok x = true)

theorem confirmedBy_iff {α : Type} (xs : List α) (rel ok : α → Bool) :
    confirmedBy xs rel ok = true ↔ ConfirmedBy xs rel ok := by
  unfold confirmedBy ConfirmedBy
  simp only [Bool.and_eq_true, List.any_eq_true, List.all_eq_true, Bool.or_eq_true,
    Bool.not_eq_true']
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun x hx hr => ?_⟩
    rcases h2 x hx with h | h
    · simp [hr] at h
    · exact h
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun x hx => ?_⟩
    by_cases hr : rel x = true
    · exact Or.inr (h2 x hx hr)
    · exact Or.inl (by simpa using hr)

def sameSet {α : Type} [DecidableEq α] (a b : List α) : Bool := a.all b.contains && b.all a.contains

def SameSet {α : Type} (a b : List α) : Prop := (∀ x ∈ a, x ∈ b) ∧ (∀ x ∈ b, x ∈ a)

theorem sameSet_iff {α : Type} [DecidableEq α] (a b : List α) :
    sameSet a b = true ↔ SameSet a b := by
  simp [sameSet, SameSet, List.all_eq_true]

/-! ## Proof gate -/

structure Request where
  target : String
  spec : SpecIdentity
  approval : Option Approval
  impl : ImplIdentity
  /-- Topological-order certificate for the dependency closure (untrusted, checked). -/
  closureOrder : List String
  evidence : List ProofEvidence
  preservation : List PreservationEvidence
  deriving DecidableEq, Repr

def relevant (r : Request) (p : PropSpec) (e : ProofEvidence) : Bool :=
  e.key == p.key && e.impl == r.impl

def approvalOk (r : Request) : Bool :=
  match r.approval with
  | some a => a.spec == r.spec
  | none => false

theorem approvalOk_iff (r : Request) :
    approvalOk r = true ↔ ∃ a, r.approval = some a ∧ a.ValidFor r.spec := by
  unfold approvalOk Approval.ValidFor
  cases r.approval <;> simp

/-! ### RV-09: dependency closure bound to the implementation identity -/

def closureOk (c : Checkers) (r : Request) : Bool :=
  match c.graph r.impl.compiledArtifact with
  | some g => Dependency.checkClosure g r.spec.target r.closureOrder &&
      Dependency.closureIdentity g r.closureOrder == some r.impl.closure
  | none => false

def ClosureValid (c : Checkers) (r : Request) : Prop :=
  ∃ g, c.graph r.impl.compiledArtifact = some g ∧
    Dependency.checkClosure g r.spec.target r.closureOrder = true ∧
    Dependency.closureIdentity g r.closureOrder = some r.impl.closure

theorem closureOk_iff (c : Checkers) (r : Request) : closureOk c r = true ↔ ClosureValid c r := by
  unfold closureOk ClosureValid
  cases c.graph r.impl.compiledArtifact <;> simp

/-! ### RV-10: required set = active requirement set / derived delta -/

def modeReqOk (c : Checkers) (r : Request) (head : Repository.ReqVersion) : Bool :=
  match r.spec.mode with
  | .full => sameSet r.spec.propositions head.entries
  | .delta =>
    match r.spec.baseReqCommit with
    | none => false
    | some b =>
      match c.reqStore b r.spec.target, c.reqLog b r.spec.reqCommit r.spec.target with
      | some base, some log =>
        base.commonAssumptions == head.commonAssumptions &&
        Repository.checkTransition ⟨r.spec.target, b, base.entries, head.entries, log⟩ &&
        sameSet r.spec.propositions (Repository.deltaEntries log)
      | _, _ => false
  | .equivalence =>
    match r.spec.baseReqCommit with
    | none => false
    | some b =>
      match c.reqStore b r.spec.target with
      | some base => base == head && r.spec.propositions.isEmpty
      | none => false

def ModeReq (c : Checkers) (r : Request) (head : Repository.ReqVersion) : Prop :=
  (r.spec.mode = .full → SameSet r.spec.propositions head.entries) ∧
  (r.spec.mode = .delta → ∃ b base log, r.spec.baseReqCommit = some b ∧
    c.reqStore b r.spec.target = some base ∧ c.reqLog b r.spec.reqCommit r.spec.target = some log ∧
    base.commonAssumptions = head.commonAssumptions ∧
    Repository.TransitionValid ⟨r.spec.target, b, base.entries, head.entries, log⟩ ∧
    SameSet r.spec.propositions (Repository.deltaEntries log)) ∧
  (r.spec.mode = .equivalence → ∃ b, r.spec.baseReqCommit = some b ∧
    c.reqStore b r.spec.target = some head ∧ r.spec.propositions = [])

theorem modeReqOk_iff (c : Checkers) (r : Request) (head : Repository.ReqVersion) :
    modeReqOk c r head = true ↔ ModeReq c r head := by
  unfold modeReqOk ModeReq
  cases hm : r.spec.mode with
  | full => simp [sameSet_iff]
  | delta =>
    cases hb : r.spec.baseReqCommit with
    | none => simp
    | some b =>
      cases hs : c.reqStore b r.spec.target <;>
        cases hl : c.reqLog b r.spec.reqCommit r.spec.target <;>
        simp [hs, hl, sameSet_iff, Repository.checkTransition_iff, and_assoc]
  | equivalence =>
    cases hb : r.spec.baseReqCommit with
    | none => simp
    | some b =>
      cases hs : c.reqStore b r.spec.target <;> simp [hs]

def requirementsOk (c : Checkers) (r : Request) : Bool :=
  match c.reqStore r.spec.reqCommit r.spec.target with
  | none => false
  | some head => head.commonAssumptions == r.spec.commonAssumptions && modeReqOk c r head

def RequirementsValid (c : Checkers) (r : Request) : Prop :=
  ∃ head, c.reqStore r.spec.reqCommit r.spec.target = some head ∧
    head.commonAssumptions = r.spec.commonAssumptions ∧ ModeReq c r head

theorem requirementsOk_iff (c : Checkers) (r : Request) :
    requirementsOk c r = true ↔ RequirementsValid c r := by
  unfold requirementsOk RequirementsValid
  cases c.reqStore r.spec.reqCommit r.spec.target <;> simp [modeReqOk_iff]

/-! ### RV-01 / RV-05 / RV-08: preservation obligation -/

def presMatch (r : Request) (b sc : Digest) (pe : PreservationEvidence) : Bool :=
  pe.impl == r.impl && pe.baseline == b && pe.scope == sc

/-- Verdict of preservation evidence under the approved preservation assumptions (RV-08):
the same classification as ordinary obligations, so approved-set satisfiability is
required and contradictory assumptions yield INVALID_ASSUMPTIONS. -/
def presVerdict (c : Checkers) (r : Request) (b sc st : Digest) (pe : PreservationEvidence) :
    Verdict :=
  classify (observeWith c r.impl (fun used prf => c.preservation r.impl b sc st used prf)
    (fun w => c.preservationCex r.impl b sc st r.spec.preservationAssumptions w)
    (pe.statement == st) r.spec.preservationAssumptions pe.artifact pe.approvedSat pe.usedSat)

def preservationOk (c : Checkers) (r : Request) : Bool :=
  match r.spec.mode with
  | .full => true
  | _ =>
    match r.impl.baselineCommit, r.spec.observationScope, r.spec.preservationStatement with
    | some b, some sc, some st =>
      c.exact r.impl b && provedNoConflict r.preservation (presMatch r b sc) (presVerdict c r b sc st)
    | _, _, _ => false

def PreservationValid (c : Checkers) (r : Request) : Prop :=
  r.spec.mode ≠ .full → ∃ b sc st,
    r.impl.baselineCommit = some b ∧ r.spec.observationScope = some sc ∧
    r.spec.preservationStatement = some st ∧ c.exact r.impl b = true ∧
    ProvedNoConflict r.preservation (presMatch r b sc) (presVerdict c r b sc st)

theorem preservationOk_iff (c : Checkers) (r : Request) :
    preservationOk c r = true ↔ PreservationValid c r := by
  unfold preservationOk PreservationValid
  cases hm : r.spec.mode with
  | full => simp
  | delta | equivalence =>
    cases hb : r.impl.baselineCommit <;> cases hs : r.spec.observationScope <;>
      cases hst : r.spec.preservationStatement <;> simp [provedNoConflict_iff]

/-! ### The proof gate -/

def obligationsOk (c : Checkers) (r : Request) : Bool :=
  r.spec.propositions.all fun p =>
    provedNoConflict r.evidence (relevant r p) (evidenceVerdict c r.impl r.spec p)

/-- Executable reference proof gate. -/
def gate (c : Checkers) (r : Request) : Bool :=
  decide r.spec.WellFormed && r.spec.target == r.target &&
    (!r.spec.propositions.isEmpty || r.spec.mode != .full) && approvalOk r &&
    closureOk c r && requirementsOk c r && obligationsOk c r && preservationOk c r

/-- Semantic acceptance condition of the proof gate. -/
structure GateValid (c : Checkers) (r : Request) : Prop where
  wellFormed : r.spec.WellFormed
  target : r.spec.target = r.target
  nonempty : r.spec.propositions ≠ [] ∨ r.spec.mode ≠ .full
  approved : ∃ a, r.approval = some a ∧ a.ValidFor r.spec
  closure : ClosureValid c r
  requirements : RequirementsValid c r
  obligations : ∀ p ∈ r.spec.propositions,
    ProvedNoConflict r.evidence (relevant r p) (evidenceVerdict c r.impl r.spec p)
  preservation : PreservationValid c r

/-- N-05: the reference proof gate is sound **and complete** for `GateValid`. -/
theorem gate_iff (c : Checkers) (r : Request) : gate c r = true ↔ GateValid c r := by
  simp only [gate, obligationsOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    Bool.or_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, bne_iff_ne, ne_eq,
    approvalOk_iff, closureOk_iff, requirementsOk_iff, preservationOk_iff, List.all_eq_true,
    provedNoConflict_iff]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨hwf, ht⟩, hne⟩, ha⟩, hcl⟩, hrq⟩, hob⟩, hpr⟩
    exact ⟨hwf, ht, hne, ha, hcl, hrq, hob, hpr⟩
  · intro hv
    exact ⟨⟨⟨⟨⟨⟨⟨hv.wellFormed, hv.target⟩, hv.nonempty⟩, hv.approved⟩, hv.closure⟩,
      hv.requirements⟩, hv.obligations⟩, hv.preservation⟩

theorem gate_sound (c : Checkers) (r : Request) (h : gate c r = true) : GateValid c r :=
  (gate_iff c r).1 h

theorem gate_complete (c : Checkers) (r : Request) (h : GateValid c r) : gate c r = true :=
  (gate_iff c r).2 h

/-- Implementation obligation for any product proof gate. -/
def GateSound (c : Checkers) (g : Request → Bool) : Prop := ∀ r, g r = true → GateValid c r

theorem gate_isSound (c : Checkers) : GateSound c (gate c) := gate_sound c

/-! ### Semantic consequences -/

/-- RV-02 / RV-08: obligations, their approved assumptions' satisfiability, and in
delta / equivalence mode preservation under the approved, satisfiable preservation
assumptions together with exactness. -/
theorem gate_semantic_sound (σ : Interp) (c : Checkers) (hc : CheckersSound σ c)
    (g : Request → Bool) (hg : GateSound c g) (r : Request) (h : g r = true) :
    (∃ a, r.approval = some a ∧ a.ValidFor r.spec) ∧
    (∀ p ∈ r.spec.propositions,
      σ.holds r.impl p.statement (r.spec.approvedFor p) ∧ σ.sat r.impl (r.spec.approvedFor p)) ∧
    (r.spec.mode ≠ .full → ∃ b sc st, r.impl.baselineCommit = some b ∧
      r.spec.observationScope = some sc ∧ r.spec.preservationStatement = some st ∧
      σ.preservedModel r.impl b sc st r.spec.preservationAssumptions ∧
      σ.sat r.impl r.spec.preservationAssumptions ∧ σ.exact r.impl b) := by
  have hv := hg r h
  refine ⟨hv.approved, fun p hp => ?_, fun hm => ?_⟩
  · obtain ⟨⟨e, _, _, hpr⟩, _⟩ := hv.obligations p hp
    exact proved_semantics σ c hc hpr
  · obtain ⟨b, sc, st, hb, hs, hst, hex, ⟨pe, _, _, hpv⟩, _⟩ := hv.preservation hm
    obtain ⟨prf, used, _, _, hpc, hau, hw, d, _, hsat⟩ := observeWith_proved hpv
    exact ⟨b, sc, st, hb, hs, hst,
      σ.presWeaken _ _ _ _ _ _ (withinApproved_sub hw) (hc.preservation _ _ _ _ _ _ hpc hau),
      hc.satWitness _ _ _ hsat, hc.exact _ _ hex⟩

/-- RV-09: a passing gate has read the compiled graph of *its* implementation identity,
checked its closure (closed, acyclic, references unique) and bound it to
`ImplIdentity.closure`. -/
theorem gate_closure_sound (c : Checkers) (g : Request → Bool) (hg : GateSound c g)
    (r : Request) (h : g r = true) :
    ∃ gr, c.graph r.impl.compiledArtifact = some gr ∧
      Dependency.closureIdentity gr r.closureOrder = some r.impl.closure ∧
      (∀ n, Dependency.Reach gr r.spec.target n → n ∈ r.closureOrder ∨ n ∈ gr.sources) ∧
      (∀ n, Dependency.Reach gr r.spec.target n → ¬ Dependency.Path gr n n) := by
  obtain ⟨gr, hgr, hck, hid⟩ := (hg r h).closure
  exact ⟨gr, hgr, hid, Dependency.checkClosure_closed gr _ _ hck,
    Dependency.checkClosure_acyclic gr _ _ hck⟩

/-- RV-10 (full): every active requirement of the requirement commit is verified. -/
theorem gate_full_complete (c : Checkers) (g : Request → Bool) (hg : GateSound c g)
    (r : Request) (h : g r = true) (hm : r.spec.mode = .full) :
    ∃ head, c.reqStore r.spec.reqCommit r.spec.target = some head ∧
      ∀ e ∈ head.entries, e ∈ r.spec.propositions := by
  obtain ⟨head, hh, _, hfull, _, _⟩ := (hg r h).requirements
  exact ⟨head, hh, (hfull hm).2⟩

/-- RV-10 (delta): every requirement added or changed since the baseline requirement
commit is verified. -/
theorem gate_delta_complete (c : Checkers) (g : Request → Bool) (hg : GateSound c g)
    (r : Request) (h : g r = true) (hm : r.spec.mode = .delta) :
    ∃ b head base, r.spec.baseReqCommit = some b ∧
      c.reqStore r.spec.reqCommit r.spec.target = some head ∧
      c.reqStore b r.spec.target = some base ∧
      ∀ e ∈ head.entries, e ∉ base.entries → e ∈ r.spec.propositions := by
  obtain ⟨head, hh, _, _, hdelta, _⟩ := (hg r h).requirements
  obtain ⟨b, base, log, hb, hbs, _, _, htv, hsame⟩ := hdelta hm
  exact ⟨b, head, base, hb, hh, hbs, fun e he hne =>
    hsame.2 e (Repository.changed_in_delta _ htv e he hne)⟩

/-! ### Rejection theorems (hold for every sound gate) -/

theorem empty_rejected (c : Checkers) (g : Request → Bool) (hg : GateSound c g) (r : Request)
    (he : r.spec.propositions = []) (hm : r.spec.mode = .full) : g r ≠ true := by
  intro hp
  rcases (hg r hp).nonempty with h | h
  · exact h he
  · exact h hm

theorem missing_baseline_rejected (c : Checkers) (g : Request → Bool) (hg : GateSound c g)
    (r : Request) (hm : r.spec.mode ≠ .full) (hb : r.impl.baselineCommit = none) :
    g r ≠ true := by
  intro hp
  obtain ⟨b, _, _, hb', _⟩ := (hg r hp).preservation hm
  rw [hb] at hb'
  cases hb'

theorem missing_preservation_rejected (c : Checkers) (g : Request → Bool) (hg : GateSound c g)
    (r : Request) (hm : r.spec.mode ≠ .full) (hp0 : r.preservation = []) : g r ≠ true := by
  intro hp
  obtain ⟨_, _, _, _, _, _, _, ⟨pe, hpe, _⟩, _⟩ := (hg r hp).preservation hm
  rw [hp0] at hpe
  cases hpe

theorem missing_preservation_statement_rejected (c : Checkers) (g : Request → Bool)
    (hg : GateSound c g) (r : Request) (hm : r.spec.mode ≠ .full)
    (hs : r.spec.preservationStatement = none) : g r ≠ true := by
  intro hp
  obtain ⟨_, _, st, _, _, hst, _⟩ := (hg r hp).preservation hm
  rw [hs] at hst
  cases hst

theorem inexact_rejected (c : Checkers) (g : Request → Bool) (hg : GateSound c g)
    (r : Request) (hm : r.spec.mode ≠ .full) (hx : ∀ b, c.exact r.impl b = false) :
    g r ≠ true := by
  intro hp
  obtain ⟨b, _, _, _, _, _, hex, _⟩ := (hg r hp).preservation hm
  rw [hx b] at hex
  cases hex

/-- RV-08: relevant preservation evidence that is INVALID_ASSUMPTIONS (contradictory
approved or used preservation assumptions) blocks the gate, even next to a proof. -/
theorem invalid_preservation_rejected (c : Checkers) (g : Request → Bool) (hg : GateSound c g)
    (r : Request) (hm : r.spec.mode ≠ .full) (b sc st : Digest)
    (hb : r.impl.baselineCommit = some b) (hs : r.spec.observationScope = some sc)
    (hst : r.spec.preservationStatement = some st) (pe : PreservationEvidence)
    (hpe : pe ∈ r.preservation) (hmatch : presMatch r b sc pe = true)
    (hbad : presVerdict c r b sc st pe = .invalidAssumptions) : g r ≠ true := by
  intro hp
  obtain ⟨b', sc', st', hb', hs', hst', _, _, hno⟩ := (hg r hp).preservation hm
  rw [hb] at hb'
  rw [hs] at hs'
  rw [hst] at hst'
  cases hb'
  cases hs'
  cases hst'
  exact (hno pe hpe hmatch).2 hbad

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

theorem duplicate_keys_rejected (c : Checkers) (g : Request → Bool) (hg : GateSound c g)
    (r : Request) (hd : ¬ (r.spec.propositions.map PropSpec.key).Nodup) : g r ≠ true :=
  fun hp => hd (hg r hp).wellFormed.1

theorem conflicting_evidence_rejected (c : Checkers) (g : Request → Bool) (hg : GateSound c g)
    (r : Request) (p : PropSpec) (hp : p ∈ r.spec.propositions) (e : ProofEvidence)
    (he : e ∈ r.evidence) (hrel : relevant r p e = true)
    (hbad : evidenceVerdict c r.impl r.spec p e = .refuted ∨
      evidenceVerdict c r.impl r.spec p e = .invalidAssumptions) : g r ≠ true := by
  intro hg'
  have := ((hg r hg').obligations p hp).2 e he hrel
  rcases hbad with h | h
  · exact this.1 h
  · exact this.2 h

theorem stale_rejected (c : Checkers) (g : Request → Bool) (hg : GateSound c g) (r : Request)
    (p : PropSpec) (hp : p ∈ r.spec.propositions)
    (hstale : ∀ e ∈ r.evidence, e.impl ≠ r.impl) : g r ≠ true := by
  intro hg'
  obtain ⟨⟨e, he, hrel, _⟩, _⟩ := (hg r hg').obligations p hp
  simp only [relevant, Bool.and_eq_true, beq_iff_eq] at hrel
  exact hstale e he hrel.2

/-- RV-09: without a readable compiled artifact the gate rejects. -/
theorem missing_graph_rejected (c : Checkers) (g : Request → Bool) (hg : GateSound c g)
    (r : Request) (hn : c.graph r.impl.compiledArtifact = none) : g r ≠ true := by
  intro hp
  obtain ⟨gr, hgr, _⟩ := (hg r hp).closure
  rw [hn] at hgr
  cases hgr

/-- RV-09: a closure that does not match `ImplIdentity.closure` is rejected. -/
theorem closure_mismatch_rejected (c : Checkers) (g : Request → Bool) (hg : GateSound c g)
    (r : Request)
    (hmis : ∀ gr, c.graph r.impl.compiledArtifact = some gr →
      Dependency.closureIdentity gr r.closureOrder ≠ some r.impl.closure) : g r ≠ true := by
  intro hp
  obtain ⟨gr, hgr, _, hid⟩ := (hg r hp).closure
  exact hmis gr hgr hid

/-- RV-10: in full mode, omitting an active requirement is rejected. -/
theorem exclusion_rejected (c : Checkers) (g : Request → Bool) (hg : GateSound c g)
    (r : Request) (hm : r.spec.mode = .full) (head : Repository.ReqVersion)
    (hh : c.reqStore r.spec.reqCommit r.spec.target = some head) (e : PropSpec)
    (he : e ∈ head.entries) (hout : e ∉ r.spec.propositions) : g r ≠ true := by
  intro hp
  obtain ⟨head', hh', he'⟩ := gate_full_complete c g hg r hp hm
  rw [hh] at hh'
  cases hh'
  exact hout (he' e he)

/-! ## Release gate (I-01, D06, REQ-27, RV-07, RV-11) -/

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
  /-- Execution context of that run (environment, run id). -/
  context : Digest
  checks : List CheckRecord
  attestations : List Attestation
  deriving DecidableEq, Repr

def checkRel (rr : ReleaseRequest) (a : String × Digest) (k : CheckRecord) : Bool :=
  k.assumption == a && k.snapshot == rr.snapshot

def checkPass (c : Checkers) (a : String × Digest) (k : CheckRecord) : Bool :=
  c.dataCheck k.snapshot a k.result == some true

/-- Attestation bound to the current implementation, snapshot and execution context. -/
def attBound (rr : ReleaseRequest) (a : Attestation) : Bool :=
  a.subject == rr.proof.impl && a.snapshot == rr.snapshot && a.context == rr.context

def residualRel (rr : ReleaseRequest) (name : String) (a : Attestation) : Bool :=
  a.kind == .residual name && attBound rr a

def orgRel (rr : ReleaseRequest) (pol : ReleasePolicy) (a : Attestation) : Bool :=
  a.kind == .orgApproval && pol.approvers.contains a.issuer && attBound rr a

def attPass (c : Checkers) (a : Attestation) : Bool := c.attestation a == some true

def policyOk (c : Checkers) (rr : ReleaseRequest) : Bool :=
  match c.policy rr.proof.spec.target with
  | some pol =>
    pol.residualChecks.all (fun n => confirmedBy rr.attestations (residualRel rr n) (attPass c)) &&
    confirmedBy rr.attestations (orgRel rr pol) (attPass c)
  | none => false

def PolicyValid (c : Checkers) (rr : ReleaseRequest) : Prop :=
  ∃ pol, c.policy rr.proof.spec.target = some pol ∧
    (∀ n ∈ pol.residualChecks, ConfirmedBy rr.attestations (residualRel rr n) (attPass c)) ∧
    ConfirmedBy rr.attestations (orgRel rr pol) (attPass c)

theorem policyOk_iff (c : Checkers) (rr : ReleaseRequest) : policyOk c rr = true ↔ PolicyValid c rr := by
  unfold policyOk PolicyValid
  cases c.policy rr.proof.spec.target <;> simp [List.all_eq_true, confirmedBy_iff]

def releaseGate (c : Checkers) (rr : ReleaseRequest) : Bool :=
  gate c rr.proof &&
    rr.proof.spec.allAssumptions.all (fun a => confirmedBy rr.checks (checkRel rr a) (checkPass c a)) &&
    policyOk c rr

structure ReleaseValid (c : Checkers) (rr : ReleaseRequest) : Prop where
  proofGate : GateValid c rr.proof
  confirmed : ∀ a ∈ rr.proof.spec.allAssumptions,
    ConfirmedBy rr.checks (checkRel rr a) (checkPass c a)
  policy : PolicyValid c rr

/-- N-05: the reference release gate is sound and complete for `ReleaseValid`. -/
theorem releaseGate_iff (c : Checkers) (rr : ReleaseRequest) :
    releaseGate c rr = true ↔ ReleaseValid c rr := by
  simp only [releaseGate, Bool.and_eq_true, List.all_eq_true, gate_iff, confirmedBy_iff,
    policyOk_iff]
  constructor
  · rintro ⟨⟨hg, hc⟩, hp⟩
    exact ⟨hg, hc, hp⟩
  · intro hv
    exact ⟨⟨hv.proofGate, hv.confirmed⟩, hv.policy⟩

theorem releaseGate_sound (c : Checkers) (rr : ReleaseRequest) (h : releaseGate c rr = true) :
    ReleaseValid c rr := (releaseGate_iff c rr).1 h

def ReleaseSound (c : Checkers) (g : ReleaseRequest → Bool) : Prop :=
  ∀ rr, g rr = true → ReleaseValid c rr

/-- Release semantics (RV-08, RV-11): obligations; every approved assumption including
preservation assumptions holds on the released snapshot; every residual check required
by the trusted policy and an authorized organizational approval are attested — as
real-world facts — for the current implementation, snapshot and execution context. -/
theorem releaseGate_semantic_sound (σ : Interp) (c : Checkers) (hc : CheckersSound σ c)
    (g : ReleaseRequest → Bool) (hg : ReleaseSound c g) (rr : ReleaseRequest)
    (h : g rr = true) :
    (∀ p ∈ rr.proof.spec.propositions, σ.holds rr.proof.impl p.statement
      (rr.proof.spec.approvedFor p)) ∧
    (∀ a ∈ rr.proof.spec.allAssumptions, σ.holdsOn rr.snapshot a) ∧
    ∃ pol, c.policy rr.proof.spec.target = some pol ∧
      (∀ n ∈ pol.residualChecks, ∃ att ∈ rr.attestations, att.kind = .residual n ∧
        att.subject = rr.proof.impl ∧ att.snapshot = rr.snapshot ∧ att.context = rr.context ∧
        σ.attested att) ∧
      (∃ att ∈ rr.attestations, att.kind = .orgApproval ∧ att.issuer ∈ pol.approvers ∧
        att.subject = rr.proof.impl ∧ att.snapshot = rr.snapshot ∧ att.context = rr.context ∧
        σ.attested att) := by
  have hv := hg rr h
  refine ⟨fun p hp => ?_, fun a ha => ?_, ?_⟩
  · obtain ⟨⟨e, _, _, hpr⟩, _⟩ := hv.proofGate.obligations p hp
    exact (proved_semantics σ c hc hpr).1
  · obtain ⟨⟨k, _, hrel, hok⟩, _⟩ := hv.confirmed a ha
    simp only [checkRel, checkPass, Bool.and_eq_true, beq_iff_eq] at hrel hok
    rw [← hrel.2]
    exact hc.dataPass _ _ _ hok
  · obtain ⟨pol, hpol, hres, horg⟩ := hv.policy
    refine ⟨pol, hpol, fun n hn => ?_, ?_⟩
    · obtain ⟨⟨att, hatt, hrel, hok⟩, _⟩ := hres n hn
      simp only [residualRel, attBound, attPass, Bool.and_eq_true, beq_iff_eq] at hrel hok
      exact ⟨att, hatt, hrel.1, hrel.2.1.1, hrel.2.1.2, hrel.2.2, hc.attPass _ hok⟩
    · obtain ⟨⟨att, hatt, hrel, hok⟩, _⟩ := horg
      simp only [orgRel, attBound, attPass, Bool.and_eq_true, beq_iff_eq,
        List.contains_iff_mem] at hrel hok
      exact ⟨att, hatt, hrel.1.1, hrel.1.2, hrel.2.1.1, hrel.2.1.2, hrel.2.2, hc.attPass _ hok⟩

/-- RV-07: a failing or unreadable data-check record blocks release. -/
theorem conflicting_check_rejected (c : Checkers) (g : ReleaseRequest → Bool)
    (hg : ReleaseSound c g) (rr : ReleaseRequest) (a : String × Digest)
    (ha : a ∈ rr.proof.spec.allAssumptions) (k : CheckRecord) (hk : k ∈ rr.checks)
    (hrel : checkRel rr a k = true) (hbad : checkPass c a k = false) : g rr ≠ true := by
  intro h
  have := ((hg rr h).confirmed a ha).2 k hk hrel
  rw [hbad] at this
  cases this

/-- RV-08: preservation assumptions must be confirmed on the released snapshot. -/
theorem preservation_assumption_unchecked_rejected (c : Checkers) (g : ReleaseRequest → Bool)
    (hg : ReleaseSound c g) (rr : ReleaseRequest) (a : String × Digest)
    (ha : a ∈ rr.proof.spec.preservationAssumptions)
    (hnone : ∀ k ∈ rr.checks, checkRel rr a k = false) : g rr ≠ true := by
  intro h
  have hmem : a ∈ rr.proof.spec.allAssumptions := by
    simp [SpecIdentity.allAssumptions, ha]
  obtain ⟨⟨k, hk, hrel, _⟩, _⟩ := (hg rr h).confirmed a hmem
  rw [hnone k hk] at hrel
  cases hrel

/-- RV-11: a required residual check without a verified attestation bound to the current
implementation, snapshot and context blocks release. -/
theorem unattested_residual_rejected (c : Checkers) (g : ReleaseRequest → Bool)
    (hg : ReleaseSound c g) (rr : ReleaseRequest) (pol : ReleasePolicy)
    (hpol : c.policy rr.proof.spec.target = some pol) (n : String) (hn : n ∈ pol.residualChecks)
    (hnone : ∀ att ∈ rr.attestations, residualRel rr n att = true → attPass c att = false) :
    g rr ≠ true := by
  intro h
  obtain ⟨pol', hpol', hres, _⟩ := (hg rr h).policy
  rw [hpol] at hpol'
  cases hpol'
  obtain ⟨⟨att, hatt, hrel, hok⟩, _⟩ := hres n hn
  rw [hnone att hatt hrel] at hok
  cases hok

/-- RV-11: without a release policy for the target, release is rejected. -/
theorem missing_policy_rejected (c : Checkers) (g : ReleaseRequest → Bool)
    (hg : ReleaseSound c g) (rr : ReleaseRequest) (hn : c.policy rr.proof.spec.target = none) :
    g rr ≠ true := by
  intro h
  obtain ⟨pol, hpol, _⟩ := (hg rr h).policy
  rw [hn] at hpol
  cases hpol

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
  kernelChecked : Bool
  approvedSat : SatResult
  usedSat : SatResult
  deriving Repr

structure Report where
  mode : Mode
  obligations : List ObligationReport
  preservation : Option Verdict
  dataChecks : List CheckRecord
  attestations : List Attestation
  selection : GateSelection
  proofGate : Bool
  releaseGate : Option Bool
  deriving Repr

end Flowtract
