import Flowtract.Obligation
import Flowtract.Authoring
import Flowtract.Dependency
import Flowtract.Repository
import Flowtract.Lifecycle

/-!
# Flowtract.Gate — checkers, proof gate, release gate
(REQ-17, REQ-24, REQ-26, REQ-27, REQ-35, REQ-43, D02, D06, I-01, I-05;
 RV-01..RV-16, N-05, N-16)

* `Interp` = trusted elaboration `E` (SQL resolution, approved requirement library) plus
  the real-world facts the release gate relies on (assumption truth on a snapshot in a
  context, attested residual checks / approvals). Proof obligations have **no free
  meaning**: a goal means `Goal.denote E` (fixed template, RV-12).
* `Checkers` are the trusted programs re-run by the gate on stored artifacts, plus
  trusted readers (compiled artifact graph, catalog, execution configuration, requirement
  repository, baseline registry, release policy).
* `CheckersSound σ c` — the external trust obligations: kernel/audit soundness w.r.t.
  `Goal.denote`, counterexample and satisfiability checkers, reader equality with the
  elaboration (`resolve`, `lib`), scope-factoring certificates, data checks, attestations.

## Proof gate (`GateValid`)
well-formed approved spec; **approval**: the requirement artifact's history shows a human
approval of exactly the current pair of specification and formalization record, with
no later edit (REQ-04, D07); the **formalization record** is accepted and is the stored
one — every clause of the source text is formalized or explicitly excluded, every
proposition and assumption has a source clause, every example checks, no question is
undecided (REQ-01, REQ-02; `Flowtract.Authoring`); every evidence item carries the **provenance** of the run it is
presented in (REQ-14, REQ-44); **current version** closure checked and bound,
execution mode supported (RV-09, RV-15); required set = active requirement set / delta
(RV-10); **types**: every proposition's library definition has the spec's target and the
target's columns with their types, every approved assumption is defined (RV-12); every obligation
PROVED for its **generated goal** without conflicting evidence (RV-02, RV-07, RV-12); in
delta / equivalence mode: baseline paired with the baseline requirement revision and itself
checked (RV-13), preservation statement defined for the target and scope (RV-12), both DAGs
in the exact fragment (RV-14), preservation PROVED for its generated goal (RV-01, RV-08),
and approved preservation assumptions certified to imply conformance of the input to both
catalogs (N-20).

## Release gate (`ReleaseValid`)
proof gate; snapshot identifies every source table of the closure (N-16); every approved
assumption confirmed on that snapshot (and in the release context if context-dependent,
N-16); trusted policy satisfied by verified attestations bound to implementation,
snapshot and context (RV-11).

Both reference gates are sound **and complete** (N-05).
-/

namespace Flowtract

open Flowtract.Sql Flowtract.Pipeline Flowtract.Authoring

/-- Data snapshot: version digest of every table read (N-16). -/
abbrev Snapshot := List (String × Digest)

inductive AttestKind where
  | residual (name : String)
  | orgApproval
  deriving DecidableEq, Repr

structure Attestation where
  kind : AttestKind
  issuer : String
  subject : ImplIdentity
  snapshot : Snapshot
  context : Digest
  record : Digest
  deriving DecidableEq, Repr

structure ReleasePolicy where
  residualChecks : List String
  approvers : List String
  deriving DecidableEq, Repr

/-- Execution configuration read from `VersionIdentity.configuration` (RV-15). -/
structure ExecConfig where
  semanticsVersion : String
  /-- Every node write is atomic (no partially written table is observable). -/
  atomicWrites : Bool
  deriving DecidableEq, Repr

/-- The semantics formalized here: full-refresh `table` / `view` nodes, atomic writes. -/
def supportedSemantics : String := "flowtract-sem-0.6"

/-! ## Meaning and checkers -/

structure Interp where
  E : Elab
  holdsOn : Snapshot → (String × Digest) → Digest → Prop
  attested : Attestation → Prop
  /-- Meaning of an existing test: the property its passing establishes (REQ-27). -/
  test : Digest → Option (Database → Table → Prop)

structure Checkers where
  kernel : Goal → Digest → Bool
  audit : Digest → Bool
  counterexample : Goal → Digest → Bool
  satWitness : AssumptionSet → Digest → Bool
  satRefutation : AssumptionSet → Digest → Bool
  resolve : Digest → Option Query
  lib : ReqLib
  /-- The function registry the checks (exact fragment) are made against. -/
  registry : Registry
  catalog : Digest → Catalog
  graph : Digest → Option Dependency.Graph
  config : Digest → Option ExecConfig
  reqStore : Digest → String → Option Repository.ReqVersion
  reqLog : Digest → Digest → String → Option (List Repository.Change)
  /-- Registry: implementation version released against a requirement revision (RV-13). -/
  baselineOf : Digest → String → Option VersionIdentity
  /-- Certificate that a requirement's post depends only on a preservation scope (RV-16). -/
  factors : Digest → Digest → Bool
  dataCheck : Snapshot → (String × Digest) → Digest → Digest → Option Bool
  policy : String → Option ReleasePolicy
  attestation : Attestation → Option Bool
  /-- Digest of the approval subject: the specification and its formalization record —
  source clauses, links, exclusions, examples, questions (D07, REQ-01). -/
  subject : SpecIdentity → Formalization → Digest
  /-- Formalization record stored in the requirement repository with the specification
  (D07). -/
  recordStore : Digest → String → Option Formalization
  /-- Trusted reader of the elaborated requirement library: the definitions a statement
  depends on, transitively (REQ-03). -/
  dependencies : Digest → Option (List Digest)
  /-- Checker of an example: assumptions, statement, kind, stored data, proof artifact
  (REQ-01). -/
  exampleCheck : AssumptionSet → Digest → ExampleKind → Digest → Digest → Bool
  /-- Certificate that an approved assumption implies conformance of the input to the
  catalog of a compiled artifact (N-20). -/
  conformance : (String × Digest) → Digest → Bool
  /-- Registry of existing tests: target table and whether the test also fails when the
  run fails (REQ-27). -/
  testDef : Digest → Option (String × Bool)
  /-- Certificate that, under the given assumptions, a requirement statement implies a
  test property (REQ-27). -/
  impliesTest : AssumptionSet → Digest → Digest → Bool

structure CheckersSound (σ : Interp) (c : Checkers) : Prop where
  kernel : ∀ g prf, c.kernel g prf = true → c.audit prf = true → g.denote σ.E
  counterexample : ∀ g w, c.counterexample g w = true → ¬ g.denote σ.E
  satWitness : ∀ as d, c.satWitness as d = true → satDenote σ.E as
  satRefutation : ∀ as d, c.satRefutation as d = true → ¬ satDenote σ.E as
  resolve : c.resolve = σ.E.resolve
  lib : c.lib = σ.E.lib
  registry : c.registry = σ.E.env.reg
  factors : ∀ st ps, c.factors st ps = true → ∀ rd pd, σ.E.lib.req st = some rd →
    σ.E.lib.pres ps = some pd → Factors rd pd
  dataPass : ∀ s a ctx d, c.dataCheck s a ctx d = some true → σ.holdsOn s a ctx
  dataFail : ∀ s a ctx d, c.dataCheck s a ctx d = some false → ¬ σ.holdsOn s a ctx
  attPass : ∀ a, c.attestation a = some true → σ.attested a
  attFail : ∀ a, c.attestation a = some false → ¬ σ.attested a
  conformance : ∀ a art, c.conformance a art = true → ∀ d, σ.E.lib.assume a = some d →
    ∀ db, d.pred db → Conforms (c.catalog art) db
  /-- A registered test has a meaning. -/
  testDef : ∀ td m, c.testDef td = some m → ∃ T, σ.test td = some T
  impliesTest : ∀ as st td, c.impliesTest as st td = true → ∀ rd T,
    σ.E.lib.req st = some rd → σ.test td = some T →
    ∀ db t, asDenote σ.E as db → rd.post db t → T db t
  /-- An accepted, audited example proof establishes what the example claims. -/
  exampleCheck : ∀ as st k d prf, c.exampleCheck as st k d prf = true → c.audit prf = true →
    ExampleDenote σ.E as st k d

def satResult (c : Checkers) (as : AssumptionSet) : SatArtifact → SatResult
  | .witness d => if c.satWitness as d then .witnessed else .unchecked
  | .contradiction d => if c.satRefutation as d then .contradictory else .unchecked
  | .none => .unchecked

theorem satResult_witnessed {c : Checkers} {as : AssumptionSet} {a : SatArtifact}
    (h : satResult c as a = .witnessed) : ∃ d, a = .witness d ∧ c.satWitness as d = true := by
  cases a with
  | witness d =>
    refine ⟨d, rfl, ?_⟩
    cases hw : c.satWitness as d <;> simp_all [satResult]
  | contradiction d => cases hr : c.satRefutation as d <;> simp_all [satResult]
  | none => simp [satResult] at h

/-- Observation recomputed from artifacts (RV-02). `goalOf used` is the generated goal for
the assumptions the proof uses; the declared goal must equal it (RV-12). A counterexample
must target the generated goal under the approved assumptions. -/
def observeWith (c : Checkers) (approved : AssumptionSet) (goalOf : AssumptionSet → Goal)
    (declared : Goal) (a : Artifact) (aSat uSat : SatArtifact) : Observation :=
  match a with
  | .proof prf used =>
    .proof (declared == goalOf used) (c.kernel (goalOf used) prf && c.audit prf)
      (withinApproved approved used) (satResult c approved aSat) (satResult c used uSat)
  | .counterexample w =>
    .counterexample (declared == goalOf approved && c.counterexample (goalOf approved) w)
  | .timeout => .timeout
  | .exhausted => .exhausted
  | .unsupported => .unsupported
  | .toolFailure => .toolFailure

theorem observeWith_proved {c : Checkers} {ap : AssumptionSet} {go : AssumptionSet → Goal}
    {dg : Goal} {a : Artifact} {aS uS : SatArtifact}
    (h : classify (observeWith c ap go dg a aS uS) = .proved) :
    ∃ prf used, a = .proof prf used ∧ dg = go used ∧ c.kernel (go used) prf = true ∧
      c.audit prf = true ∧ withinApproved ap used = true ∧
      ∃ d, aS = .witness d ∧ c.satWitness ap d = true := by
  obtain ⟨_, heq, _⟩ := (classify_proved_iff _).1 h
  cases a with
  | proof prf used =>
    simp only [observeWith, Observation.proof.injEq, Bool.and_eq_true, beq_iff_eq] at heq
    obtain ⟨hst, ⟨hk, hau⟩, hw, hsat, _⟩ := heq
    exact ⟨prf, used, rfl, hst, hk, hau, hw, satResult_witnessed hsat⟩
  | counterexample w => simp [observeWith] at heq
  | timeout | exhausted | unsupported | toolFailure => simp [observeWith] at heq

theorem observeWith_refuted {c : Checkers} {ap : AssumptionSet} {go : AssumptionSet → Goal}
    {dg : Goal} {a : Artifact} {aS uS : SatArtifact}
    (h : classify (observeWith c ap go dg a aS uS) = .refuted) :
    ∃ w, a = .counterexample w ∧ c.counterexample (go ap) w = true := by
  have heq := (classify_refuted_iff _).1 h
  cases a with
  | counterexample w =>
    simp only [observeWith, Observation.counterexample.injEq, Bool.and_eq_true] at heq
    exact ⟨w, rfl, heq.2⟩
  | proof prf used => simp [observeWith] at heq
  | timeout | exhausted | unsupported | toolFailure => simp [observeWith] at heq

def evidenceVerdict (c : Checkers) (s : SpecIdentity) (v : VersionIdentity) (p : PropSpec)
    (e : ProofEvidence) : Verdict :=
  classify (observeWith c (s.approvedFor p) (genGoal s v p) e.goal e.artifact e.approvedSat
    e.usedSat)

def presVerdict (c : Checkers) (s : SpecIdentity) (v b : VersionIdentity) (sc st : Digest)
    (pe : PreservationEvidence) : Verdict :=
  classify (observeWith c s.preservationAssumptions (genPresGoal s v b sc st) pe.goal
    pe.artifact pe.approvedSat pe.usedSat)

/-- The verdict of a proof does not depend on the recorded provenance: rewriting the
binding of an evidence item can neither make an invalid proof valid nor a valid one
invalid. (It can only change whether the item belongs to the run, `BindingsValid`.) -/
theorem verdict_ignores_binding (c : Checkers) (s : SpecIdentity) (v : VersionIdentity)
    (p : PropSpec) (e : ProofEvidence) (b : EvidenceBinding) :
    evidenceVerdict c s v p { e with binding := b } = evidenceVerdict c s v p e := rfl

theorem presVerdict_ignores_binding (c : Checkers) (s : SpecIdentity) (v b : VersionIdentity)
    (sc st : Digest) (pe : PreservationEvidence) (bd : EvidenceBinding) :
    presVerdict c s v b sc st { pe with binding := bd } = presVerdict c s v b sc st pe := rfl

theorem withinApproved_sub {approved used : AssumptionSet}
    (h : withinApproved approved used = true) : ∀ x ∈ used, x ∈ approved := by
  intro x hx
  have := List.all_eq_true.1 h x hx
  simpa using this

/-- RV-02 / RV-12: PROVED means the **generated** goal under the approved assumptions
denotes a true statement, and those assumptions are satisfiable. -/
theorem proved_semantics (σ : Interp) (c : Checkers) (hc : CheckersSound σ c)
    {s : SpecIdentity} {v : VersionIdentity} {p : PropSpec} {e : ProofEvidence}
    (h : evidenceVerdict c s v p e = .proved) :
    (genGoal s v p (s.approvedFor p)).denote σ.E ∧ satDenote σ.E (s.approvedFor p) := by
  obtain ⟨prf, used, _, _, hk, hau, hw, d, _, hsat⟩ := observeWith_proved h
  exact ⟨denote_weaken σ.E _ _ (withinApproved_sub hw) (hc.kernel _ _ hk hau),
    hc.satWitness _ _ hsat⟩

theorem pres_proved_semantics (σ : Interp) (c : Checkers) (hc : CheckersSound σ c)
    {s : SpecIdentity} {v b : VersionIdentity} {sc st : Digest} {pe : PreservationEvidence}
    (h : presVerdict c s v b sc st pe = .proved) :
    (genPresGoal s v b sc st s.preservationAssumptions).denote σ.E ∧
      satDenote σ.E s.preservationAssumptions := by
  obtain ⟨prf, used, _, _, hk, hau, hw, d, _, hsat⟩ := observeWith_proved h
  exact ⟨denote_weaken σ.E _ _ (withinApproved_sub hw) (hc.kernel _ _ hk hau),
    hc.satWitness _ _ hsat⟩

/-- RV-12: PROVED implies the declared goal **is** the generated goal for the used
assumptions — the prover cannot choose what is proved. -/
theorem proved_goal_generated (c : Checkers) {s : SpecIdentity} {v : VersionIdentity}
    {p : PropSpec} {e : ProofEvidence} (h : evidenceVerdict c s v p e = .proved) :
    ∃ used, e.goal = genGoal s v p used ∧ ∀ x ∈ used, x ∈ s.approvedFor p := by
  obtain ⟨_, used, _, hdg, _, _, hw, _⟩ := observeWith_proved h
  exact ⟨used, hdg, withinApproved_sub hw⟩

/-- RV-12: a proof whose declared goal differs from the generated goal in any field
(statement, kind, target, version, assumptions) — e.g. a weaker statement — is ERROR. -/
theorem substitution_error (c : Checkers) (s : SpecIdentity) (v : VersionIdentity)
    (p : PropSpec) (e : ProofEvidence) (prf : Digest) (used : AssumptionSet)
    (ha : e.artifact = .proof prf used) (hne : e.goal ≠ genGoal s v p used) :
    evidenceVerdict c s v p e = .error := by
  simp [evidenceVerdict, observeWith, ha, hne, classify]

theorem conflict_implies_unsound (σ : Interp) (c : Checkers) {s : SpecIdentity}
    {v : VersionIdentity} {p : PropSpec} {e₁ e₂ : ProofEvidence}
    (h₁ : evidenceVerdict c s v p e₁ = .proved) (h₂ : evidenceVerdict c s v p e₂ = .refuted) :
    ¬ CheckersSound σ c := by
  intro hc
  obtain ⟨w, _, hw⟩ := observeWith_refuted h₂
  exact hc.counterexample _ _ hw (proved_semantics σ c hc h₁).1

/-! ## Generic acceptance patterns -/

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

/-! ## Request -/

structure Request where
  target : String
  spec : SpecIdentity
  /-- The formalization record: natural-language side of the approval subject (D07). -/
  record : Formalization
  /-- First content of the requirement artifact and its event history (REQ-04). -/
  initialContent : Digest
  history : List Lifecycle.Event
  impl : ImplIdentity
  closureOrder : List String
  /-- Topological certificate for the baseline closure (RV-13). -/
  baselineClosureOrder : List String
  evidence : List ProofEvidence
  preservation : List PreservationEvidence
  /-- Evidence about the baseline version, used only for the coverage report (RV-16). -/
  baselineEvidence : List ProofEvidence
  deriving DecidableEq, Repr

/-! ### Approval (REQ-04, REQ-29, D07)

One notion of approval: the event history of the requirement artifact. The approval
subject is the digest of the pair (specification, formalization record). The gate
requires that this digest is the artifact's current content **and** its human-approved
content. Approvals by AI or tools never count, and an edit after the approval invalidates
it (`Flowtract.Lifecycle`). -/

def lifecycleState (r : Request) : Lifecycle.LState :=
  Lifecycle.run ⟨r.initialContent, none, none⟩ r.history

def approvalOk (c : Checkers) (r : Request) : Bool :=
  (lifecycleState r).content == c.subject r.spec r.record &&
    (lifecycleState r).approved == some (c.subject r.spec r.record)

def ApprovalValid (c : Checkers) (r : Request) : Prop :=
  (lifecycleState r).content = c.subject r.spec r.record ∧
  (lifecycleState r).approved = some (c.subject r.spec r.record)

theorem approvalOk_iff (c : Checkers) (r : Request) :
    approvalOk c r = true ↔ ApprovalValid c r := by
  simp [approvalOk, ApprovalValid]

/-! ### The formalization record (REQ-01, REQ-02, D07)

The record that links the source text to the specification must be accepted
(`Authoring.Accepted`) and must be the one stored with the requirement revision. -/

/-- The example is for a required proposition, and its proof artifact is accepted by the
example checker for that proposition's statement and approved assumptions, and audited. -/
def ExampleOk (c : Checkers) (s : SpecIdentity) (e : Example) : Prop :=
  ∃ p ∈ s.propositions, p.key = e.proposition ∧
    c.exampleCheck (s.approvedFor p) p.statement e.kind e.data e.proof = true ∧
    c.audit e.proof = true

instance (c : Checkers) (s : SpecIdentity) : DecidablePred (ExampleOk c s) := fun e =>
  inferInstanceAs (Decidable (∃ p ∈ s.propositions, p.key = e.proposition ∧
    c.exampleCheck (s.approvedFor p) p.statement e.kind e.data e.proof = true ∧
    c.audit e.proof = true))

/-- Why the formalization record of the request is not accepted. -/
def recordBlockers (c : Checkers) (r : Request) : List Blocker :=
  blockers r.spec c.dependencies (ExampleOk c r.spec) r.record

def recordOk (c : Checkers) (r : Request) : Bool :=
  (recordBlockers c r).isEmpty &&
    c.recordStore r.spec.reqRevision r.spec.target == some r.record

def RecordValid (c : Checkers) (r : Request) : Prop :=
  Accepted r.spec c.dependencies (ExampleOk c r.spec) r.record ∧
  c.recordStore r.spec.reqRevision r.spec.target = some r.record

theorem recordOk_iff (c : Checkers) (r : Request) : recordOk c r = true ↔ RecordValid c r := by
  simp [recordOk, RecordValid, recordBlockers, List.isEmpty_iff, blockers_eq_nil_iff]

/-- An accepted example establishes what it claims, for the statement and the approved
assumptions of its proposition. -/
theorem exampleOk_sound (σ : Interp) (c : Checkers) (hc : CheckersSound σ c) (s : SpecIdentity)
    (e : Example) (h : ExampleOk c s e) :
    ∃ p ∈ s.propositions, p.key = e.proposition ∧
      ExampleDenote σ.E (s.approvedFor p) p.statement e.kind e.data := by
  obtain ⟨p, hp, hk, hx, ha⟩ := h
  exact ⟨p, hp, hk, hc.exampleCheck _ _ _ _ _ hx ha⟩

/-! ### Provenance of the evidence (REQ-14, REQ-15, REQ-44)

Two different checks, kept apart:

* **Is the proof valid?** Decided only by re-running the checkers on the artifact for the
  *generated* goal (`evidenceVerdict`, `presVerdict`). The goal fixes the implementation
  version(s), statement, scope and assumptions. The recorded binding is not read
  (`verdict_ignores_binding`).
* **Does the stored evidence belong to this run?** Decided by the recorded binding
  (`BindingsValid`), per kind of evidence:

| evidence | implementation version (in the goal) | requirement revision (binding) | tool versions (binding) |
|---|---|---|---|
| current version | current version | current revision | those of the implementation identity |
| preservation | current version and baseline version | current revision | those of the implementation identity |
| baseline version (coverage report) | baseline version | baseline revision or current revision | recorded, not constrained |

Baseline evidence was legitimately produced when the baseline was verified, possibly with
earlier tools; requiring the current binding would make it unusable. It is still
re-checked with the current checkers before it counts (`coverageGaps`).

Evidence with a provenance that does not belong to the run is not ignored: the request is
rejected. The binding is a *record* written by whoever stored the evidence. If only the
record is rewritten to satisfy these conditions, the gate cannot tell — and need not for
soundness: acceptance still implies a valid proof of the generated goal
(`rebinding_cannot_forge` in `Flowtract.GateRejections`). What a rewritten record loses is
the truth of the provenance report; the integrity of the evidence store is an external
obligation. -/

def baselineBindingOk (s : SpecIdentity) (b : EvidenceBinding) : Bool :=
  b.reqRevision == s.reqRevision || s.baseReqRevision == some b.reqRevision

def bindingsOk (r : Request) : Bool :=
  r.evidence.all (fun e => e.binding == genBinding r.spec r.impl) &&
    r.preservation.all (fun e => e.binding == genBinding r.spec r.impl) &&
    r.baselineEvidence.all (fun e => baselineBindingOk r.spec e.binding)

def BindingsValid (r : Request) : Prop :=
  (∀ e ∈ r.evidence, e.binding = genBinding r.spec r.impl) ∧
  (∀ e ∈ r.preservation, e.binding = genBinding r.spec r.impl) ∧
  (∀ e ∈ r.baselineEvidence, e.binding.reqRevision = r.spec.reqRevision ∨
    r.spec.baseReqRevision = some e.binding.reqRevision)

theorem bindingsOk_iff (r : Request) : bindingsOk r = true ↔ BindingsValid r := by
  simp [bindingsOk, BindingsValid, baselineBindingOk, List.all_eq_true, and_assoc]

/-! ### RV-09 / RV-13 / RV-15: a version is checked and its execution mode supported -/

def supportedKind (g : Dependency.Graph) (n : String) : Bool :=
  match g.find? n with
  | some nd => nd.kind == .table || nd.kind == .view
  | none => false

def versionOk (c : Checkers) (target : String) (v : VersionIdentity) (order : List String) :
    Bool :=
  match c.graph v.compiledArtifact, c.config v.configuration with
  | some g, some cfg =>
    Dependency.checkClosure g target order && Dependency.closureIdentity g order == some v.closure &&
      cfg.semanticsVersion == v.semanticsVersion && v.semanticsVersion == supportedSemantics &&
      cfg.atomicWrites && order.all (supportedKind g)
  | _, _ => false

def VersionValid (c : Checkers) (target : String) (v : VersionIdentity) (order : List String) :
    Prop :=
  ∃ g cfg, c.graph v.compiledArtifact = some g ∧ c.config v.configuration = some cfg ∧
    Dependency.checkClosure g target order = true ∧
    Dependency.closureIdentity g order = some v.closure ∧
    cfg.semanticsVersion = v.semanticsVersion ∧ v.semanticsVersion = supportedSemantics ∧
    cfg.atomicWrites = true ∧ ∀ n ∈ order, supportedKind g n = true

theorem versionOk_iff (c : Checkers) (target : String) (v : VersionIdentity)
    (order : List String) : versionOk c target v order = true ↔ VersionValid c target v order := by
  unfold versionOk VersionValid
  cases hg : c.graph v.compiledArtifact <;> cases hc : c.config v.configuration <;>
    simp [List.all_eq_true, and_assoc]

/-! ### RV-10: required set = active requirement set / derived delta -/

def modeReqOk (c : Checkers) (r : Request) (head : Repository.ReqVersion) : Bool :=
  match r.spec.mode with
  | .full => sameSet r.spec.propositions head.entries
  | .delta =>
    match r.spec.baseReqRevision with
    | none => false
    | some b =>
      match c.reqStore b r.spec.target, c.reqLog b r.spec.reqRevision r.spec.target with
      | some base, some log =>
        base.commonAssumptions == head.commonAssumptions &&
        Repository.checkTransition ⟨r.spec.target, b, base.entries, head.entries, log⟩ &&
        sameSet r.spec.propositions (Repository.deltaEntries log)
      | _, _ => false
  | .equivalence =>
    match r.spec.baseReqRevision with
    | none => false
    | some b =>
      match c.reqStore b r.spec.target with
      | some base => base == head && r.spec.propositions.isEmpty
      | none => false

def ModeReq (c : Checkers) (r : Request) (head : Repository.ReqVersion) : Prop :=
  (r.spec.mode = .full → SameSet r.spec.propositions head.entries) ∧
  (r.spec.mode = .delta → ∃ b base log, r.spec.baseReqRevision = some b ∧
    c.reqStore b r.spec.target = some base ∧ c.reqLog b r.spec.reqRevision r.spec.target = some log ∧
    base.commonAssumptions = head.commonAssumptions ∧
    Repository.TransitionValid ⟨r.spec.target, b, base.entries, head.entries, log⟩ ∧
    SameSet r.spec.propositions (Repository.deltaEntries log)) ∧
  (r.spec.mode = .equivalence → ∃ b, r.spec.baseReqRevision = some b ∧
    c.reqStore b r.spec.target = some head ∧ r.spec.propositions = [])

theorem modeReqOk_iff (c : Checkers) (r : Request) (head : Repository.ReqVersion) :
    modeReqOk c r head = true ↔ ModeReq c r head := by
  unfold modeReqOk ModeReq
  cases hm : r.spec.mode with
  | full => simp [sameSet_iff]
  | delta =>
    cases hb : r.spec.baseReqRevision with
    | none => simp
    | some b =>
      cases hs : c.reqStore b r.spec.target <;>
        cases hl : c.reqLog b r.spec.reqRevision r.spec.target <;>
        simp [hs, hl, sameSet_iff, Repository.checkTransition_iff, and_assoc]
  | equivalence =>
    cases hb : r.spec.baseReqRevision with
    | none => simp
    | some b =>
      cases hs : c.reqStore b r.spec.target <;> simp [hs]

def requirementsOk (c : Checkers) (r : Request) : Bool :=
  match c.reqStore r.spec.reqRevision r.spec.target with
  | none => false
  | some head => head.commonAssumptions == r.spec.commonAssumptions && modeReqOk c r head

def RequirementsValid (c : Checkers) (r : Request) : Prop :=
  ∃ head, c.reqStore r.spec.reqRevision r.spec.target = some head ∧
    head.commonAssumptions = r.spec.commonAssumptions ∧ ModeReq c r head

theorem requirementsOk_iff (c : Checkers) (r : Request) :
    requirementsOk c r = true ↔ RequirementsValid c r := by
  unfold requirementsOk RequirementsValid
  cases c.reqStore r.spec.reqRevision r.spec.target <;> simp [modeReqOk_iff]

/-! ### RV-12: type / interface checks against the approved library -/

/-- Schema of the target table of a version: the column types that typing the whole
closure against the catalog of the compiled artifact gives the target node. `none` if the
closure does not resolve, is not well typed, or does not produce the target. -/
def targetSchema (c : Checkers) (v : VersionIdentity) (target : String) : Option Schema :=
  (pipelineNodes c.resolve v.closure).bind fun ns =>
    (typeDag c.registry (c.catalog v.compiledArtifact) ns).bind fun cat => cat target

/-- The requirement is about the target, and the columns it declares — number **and
types**, in order — are the schema of the target. -/
def reqTypeOk (c : Checkers) (r : Request) (p : PropSpec) : Bool :=
  match c.lib.req p.statement with
  | some rd => rd.target == r.spec.target &&
      targetSchema c r.impl.version r.spec.target == some rd.columns
  | none => false

def ReqTypeValid (c : Checkers) (r : Request) (p : PropSpec) : Prop :=
  ∃ rd, c.lib.req p.statement = some rd ∧ rd.target = r.spec.target ∧
    targetSchema c r.impl.version r.spec.target = some rd.columns

theorem reqTypeOk_iff (c : Checkers) (r : Request) (p : PropSpec) :
    reqTypeOk c r p = true ↔ ReqTypeValid c r p := by
  unfold reqTypeOk ReqTypeValid
  cases c.lib.req p.statement <;> simp

def typesOk (c : Checkers) (r : Request) : Bool :=
  r.spec.propositions.all (reqTypeOk c r) && r.spec.allAssumptions.all fun a => (c.lib.assume a).isSome

def TypesValid (c : Checkers) (r : Request) : Prop :=
  (∀ p ∈ r.spec.propositions, ReqTypeValid c r p) ∧
  ∀ a ∈ r.spec.allAssumptions, ∃ d, c.lib.assume a = some d

theorem typesOk_iff (c : Checkers) (r : Request) : typesOk c r = true ↔ TypesValid c r := by
  simp [typesOk, TypesValid, List.all_eq_true, reqTypeOk_iff, Option.isSome_iff_exists]

/-! ### Preservation obligation (RV-01, RV-08, RV-12, RV-13, RV-14) -/

def presDefOk (c : Checkers) (r : Request) (sc st : Digest) : Bool :=
  match c.lib.pres st with
  | some pd => pd.target == r.spec.target && pd.scope == sc
  | none => false

def PresDefValid (c : Checkers) (r : Request) (sc st : Digest) : Prop :=
  ∃ pd, c.lib.pres st = some pd ∧ pd.target = r.spec.target ∧ pd.scope = sc

theorem presDefOk_iff (c : Checkers) (r : Request) (sc st : Digest) :
    presDefOk c r sc st = true ↔ PresDefValid c r sc st := by
  unfold presDefOk PresDefValid
  cases c.lib.pres st <;> simp

/-- RV-14: both DAGs resolve and lie in the exact fragment w.r.t. their catalogs. -/
def exactOk (c : Checkers) (r : Request) (b : VersionIdentity) : Bool :=
  match pipelineNodes c.resolve r.impl.closure, pipelineNodes c.resolve b.closure with
  | some ns, some os =>
    exactDag c.registry (c.catalog r.impl.compiledArtifact) ns &&
      exactDag c.registry (c.catalog b.compiledArtifact) os
  | _, _ => false

def ExactValid (c : Checkers) (r : Request) (b : VersionIdentity) : Prop :=
  ∃ ns os, pipelineNodes c.resolve r.impl.closure = some ns ∧
    pipelineNodes c.resolve b.closure = some os ∧
    exactDag c.registry (c.catalog r.impl.compiledArtifact) ns = true ∧
    exactDag c.registry (c.catalog b.compiledArtifact) os = true

theorem exactOk_iff (c : Checkers) (r : Request) (b : VersionIdentity) :
    exactOk c r b = true ↔ ExactValid c r b := by
  unfold exactOk ExactValid
  cases pipelineNodes c.resolve r.impl.closure <;> cases pipelineNodes c.resolve b.closure <;> simp

/-- N-20: in delta / equivalence mode the approved preservation assumptions contain
assumptions certified to imply conformance of the input to the catalogs of both versions.
Being approved assumptions, the release gate confirms them on the snapshot. -/
def conformanceOk (c : Checkers) (r : Request) : Bool :=
  match r.spec.mode with
  | .full => true
  | _ =>
    match r.impl.baseline with
    | some b =>
      r.spec.preservationAssumptions.any (fun a => c.conformance a r.impl.compiledArtifact) &&
        r.spec.preservationAssumptions.any (fun a => c.conformance a b.compiledArtifact)
    | none => false

def ConformanceValid (c : Checkers) (r : Request) : Prop :=
  r.spec.mode ≠ .full → ∃ b, r.impl.baseline = some b ∧
    (∃ a ∈ r.spec.preservationAssumptions, c.conformance a r.impl.compiledArtifact = true) ∧
    (∃ a ∈ r.spec.preservationAssumptions, c.conformance a b.compiledArtifact = true)

theorem conformanceOk_iff (c : Checkers) (r : Request) :
    conformanceOk c r = true ↔ ConformanceValid c r := by
  unfold conformanceOk ConformanceValid
  cases hm : r.spec.mode with
  | full => simp
  | delta | equivalence => cases hb : r.impl.baseline <;> simp [List.any_eq_true]

def preservationOk (c : Checkers) (r : Request) : Bool :=
  match r.spec.mode with
  | .full => true
  | _ =>
    match r.spec.baseReqRevision, r.impl.baseline, r.spec.observationScope,
      r.spec.preservationStatement with
    | some br, some b, some sc, some st =>
      c.baselineOf br r.spec.target == some b &&
        versionOk c r.spec.target b r.baselineClosureOrder && presDefOk c r sc st &&
        exactOk c r b &&
        provedNoConflict r.preservation (fun _ => true) (presVerdict c r.spec r.impl.version b sc st)
    | _, _, _, _ => false

def PreservationValid (c : Checkers) (r : Request) : Prop :=
  r.spec.mode ≠ .full → ∃ br b sc st,
    r.spec.baseReqRevision = some br ∧ r.impl.baseline = some b ∧
    r.spec.observationScope = some sc ∧ r.spec.preservationStatement = some st ∧
    c.baselineOf br r.spec.target = some b ∧
    VersionValid c r.spec.target b r.baselineClosureOrder ∧ PresDefValid c r sc st ∧
    ExactValid c r b ∧
    ProvedNoConflict r.preservation (fun _ => true) (presVerdict c r.spec r.impl.version b sc st)

theorem preservationOk_iff (c : Checkers) (r : Request) :
    preservationOk c r = true ↔ PreservationValid c r := by
  unfold preservationOk PreservationValid
  cases hm : r.spec.mode with
  | full => simp
  | delta | equivalence =>
    cases hbr : r.spec.baseReqRevision <;> cases hb : r.impl.baseline <;>
      cases hs : r.spec.observationScope <;> cases hst : r.spec.preservationStatement <;>
      simp [versionOk_iff, presDefOk_iff, exactOk_iff, provedNoConflict_iff, and_assoc]

/-! ### The proof gate -/

def obligationsOk (c : Checkers) (r : Request) : Bool :=
  r.spec.propositions.all fun p =>
    provedNoConflict r.evidence (fun e => e.key == p.key) (evidenceVerdict c r.spec r.impl.version p)

/-! ### Whole-closure support (G0-RV-01)

For constructs without formal semantics the source semantics is a deliberate
over-approximation (every outcome is permitted). A weak statement can be provable about
such a semantics, so a kernel-checked proof alone must never pass the gate: the gate
requires, in **every** mode, that the whole dependency closure of the verified version
— and of the baseline, if there is one — resolves, lowers and is well typed. "Cannot be
translated" (`ClosureStatus`, verdict UNSUPPORTED) is thereby kept apart from "cannot be
proved" (verdict UNKNOWN). -/

inductive ClosureStatus where
  | supported
  /-- Some node's compiled SQL does not resolve. -/
  | unresolved
  /-- Some node does not lower: an order-dependent query or a call without a usable
  registry entry for its resolved signature. -/
  | notLowerable
  /-- Some node is not well typed with respect to the catalog. -/
  | illTyped
  deriving DecidableEq, Repr

def closureStatus (c : Checkers) (v : VersionIdentity) : ClosureStatus :=
  match pipelineNodes c.resolve v.closure with
  | none => .unresolved
  | some ns =>
    if (lowerDag c.registry ns).isNone then .notLowerable
    else if (typeDag c.registry (c.catalog v.compiledArtifact) ns).isNone then .illTyped
    else .supported

theorem closureStatus_supported_iff (c : Checkers) (v : VersionIdentity) :
    closureStatus c v = .supported ↔
      ∃ ns plans cat, pipelineNodes c.resolve v.closure = some ns ∧
        lowerDag c.registry ns = some plans ∧
        typeDag c.registry (c.catalog v.compiledArtifact) ns = some cat := by
  unfold closureStatus
  cases hns : pipelineNodes c.resolve v.closure with
  | none => simp
  | some ns =>
    cases hl : lowerDag c.registry ns with
    | none => simp [hl]
    | some plans =>
      cases ht : typeDag c.registry (c.catalog v.compiledArtifact) ns <;> simp [hl, ht]

def supportOk (c : Checkers) (r : Request) : Bool :=
  closureStatus c r.impl.version == .supported &&
    match r.impl.baseline with
    | some b => closureStatus c b == .supported
    | none => true

def SupportValid (c : Checkers) (r : Request) : Prop :=
  closureStatus c r.impl.version = .supported ∧
    ∀ b, r.impl.baseline = some b → closureStatus c b = .supported

theorem supportOk_iff (c : Checkers) (r : Request) : supportOk c r = true ↔ SupportValid c r := by
  unfold supportOk SupportValid
  cases r.impl.baseline <;> simp

/-- The verdict reported for a requirement: UNSUPPORTED whenever the closure is not
supported, whatever evidence exists; otherwise the verdict of the evidence. -/
def requirementVerdict (c : Checkers) (r : Request) (p : PropSpec) (e : ProofEvidence) : Verdict :=
  if closureStatus c r.impl.version = .supported then evidenceVerdict c r.spec r.impl.version p e
  else .unsupported

/-- An unsupported closure is reported as UNSUPPORTED — never as PROVED, and never as
UNKNOWN ("the proof was not found"). -/
theorem requirementVerdict_unsupported (c : Checkers) (r : Request) (p : PropSpec)
    (e : ProofEvidence) (h : closureStatus c r.impl.version ≠ .supported) :
    requirementVerdict c r p e = .unsupported := by
  simp [requirementVerdict, h]

theorem requirementVerdict_supported (c : Checkers) (r : Request) (p : PropSpec)
    (e : ProofEvidence) (h : closureStatus c r.impl.version = .supported) :
    requirementVerdict c r p e = evidenceVerdict c r.spec r.impl.version p e := by
  simp [requirementVerdict, h]

def gate (c : Checkers) (r : Request) : Bool :=
  decide r.spec.WellFormed && r.spec.target == r.target &&
    (!r.spec.propositions.isEmpty || r.spec.mode != .full) && approvalOk c r && recordOk c r &&
    bindingsOk r && versionOk c r.spec.target r.impl.version r.closureOrder &&
    supportOk c r && requirementsOk c r && typesOk c r && obligationsOk c r &&
    preservationOk c r && conformanceOk c r

structure GateValid (c : Checkers) (r : Request) : Prop where
  wellFormed : r.spec.WellFormed
  target : r.spec.target = r.target
  nonempty : r.spec.propositions ≠ [] ∨ r.spec.mode ≠ .full
  approved : ApprovalValid c r
  /-- The formalization record is accepted and stored (REQ-01, REQ-02, D07). -/
  record : RecordValid c r
  bindings : BindingsValid r
  version : VersionValid c r.spec.target r.impl.version r.closureOrder
  /-- The whole closure resolves, lowers and is well typed (all modes). -/
  support : SupportValid c r
  requirements : RequirementsValid c r
  types : TypesValid c r
  obligations : ∀ p ∈ r.spec.propositions,
    ProvedNoConflict r.evidence (fun e => e.key == p.key) (evidenceVerdict c r.spec r.impl.version p)
  preservation : PreservationValid c r
  conformance : ConformanceValid c r

/-- N-05: sound and complete. -/
theorem gate_iff (c : Checkers) (r : Request) : gate c r = true ↔ GateValid c r := by
  simp only [gate, obligationsOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    Bool.or_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, bne_iff_ne, ne_eq,
    approvalOk_iff, recordOk_iff, bindingsOk_iff, versionOk_iff, supportOk_iff, requirementsOk_iff,
    typesOk_iff,
    preservationOk_iff, conformanceOk_iff, List.all_eq_true, provedNoConflict_iff]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hwf, ht⟩, hne⟩, ha⟩, hnl⟩, hbd⟩, hv⟩, hsp⟩, hrq⟩, hty⟩, hob⟩, hpr⟩, hcf⟩
    exact ⟨hwf, ht, hne, ha, hnl, hbd, hv, hsp, hrq, hty, hob, hpr, hcf⟩
  · intro hv
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hv.wellFormed, hv.target⟩, hv.nonempty⟩, hv.approved⟩, hv.record⟩, hv.bindings⟩,
      hv.version⟩, hv.support⟩, hv.requirements⟩, hv.types⟩, hv.obligations⟩, hv.preservation⟩,
      hv.conformance⟩

theorem gate_sound (c : Checkers) (r : Request) (h : gate c r = true) : GateValid c r :=
  (gate_iff c r).1 h

theorem gate_complete (c : Checkers) (r : Request) (h : GateValid c r) : gate c r = true :=
  (gate_iff c r).2 h

def GateSound (c : Checkers) (g : Request → Bool) : Prop := ∀ r, g r = true → GateValid c r

theorem gate_isSound (c : Checkers) : GateSound c (gate c) := gate_sound c

/-! ### Unsupported constructs never pass (G0-RV-01) -/

/-- A request whose closure is not supported is rejected, in every mode and whatever
evidence it carries. -/
theorem unsupported_closure_rejected (c : Checkers) (g : Request → Bool) (hg : GateSound c g)
    (r : Request) (h : closureStatus c r.impl.version ≠ .supported) : g r ≠ true :=
  fun hp => h (hg r hp).support.1

/-- The same for the baseline. -/
theorem unsupported_baseline_rejected (c : Checkers) (g : Request → Bool) (hg : GateSound c g)
    (r : Request) (b : VersionIdentity) (hb : r.impl.baseline = some b)
    (h : closureStatus c b ≠ .supported) : g r ≠ true :=
  fun hp => h ((hg r hp).support.2 b hb)

/-- A closure with **any** node that does not lower is rejected. -/
theorem unlowerable_node_rejected (c : Checkers) (g : Request → Bool) (hg : GateSound c g)
    (r : Request) (ns : List (String × Query))
    (hns : pipelineNodes c.resolve r.impl.closure = some ns) (nq : String × Query)
    (hm : nq ∈ ns) (hl : lowerQ c.registry nq.2 = none) : g r ≠ true := by
  intro hp
  obtain ⟨ns', plans, _, hns', hlow, _⟩ :=
    (closureStatus_supported_iff c r.impl.version).1 (hg r hp).support.1
  rw [show r.impl.version.closure = r.impl.closure from rfl, hns] at hns'
  cases hns'
  obtain ⟨p, hp'⟩ := lowerDag_mem hlow nq hm
  rw [hl] at hp'
  cases hp'

/-- An order-dependent query (ORDER BY / LIMIT, I-04) anywhere in the closure: rejected. -/
theorem order_dependent_rejected (c : Checkers) (g : Request → Bool) (hg : GateSound c g)
    (r : Request) (ns : List (String × Query))
    (hns : pipelineNodes c.resolve r.impl.closure = some ns) (nq : String × Query)
    (hm : nq ∈ ns) (ho : ¬ nq.2.OrderFree) : g r ≠ true :=
  unlowerable_node_rejected c g hg r ns hns nq hm (by simp [lowerQ, ho])

/-- A call without a usable registry entry (unknown function, signature not covered,
semantics not full, aggregate in a scalar position, `SAFE.` without a `SAFE.` variant)
anywhere in the filter or the SELECT list of any node: rejected. -/
theorem unsupported_call_rejected (c : Checkers) (g : Request → Bool) (hg : GateSound c g)
    (r : Request) (ns : List (String × Query))
    (hns : pipelineNodes c.resolve r.impl.closure = some ns) (nq : String × Query)
    (hm : nq ∈ ns)
    (hu : nq.2.filter.supported c.registry = false ∨
      Expr.supportedList c.registry nq.2.select = false) : g r ≠ true := by
  refine unlowerable_node_rejected c g hg r ns hns nq hm ?_
  cases hl : lowerQ c.registry nq.2 with
  | none => rfl
  | some p =>
    have hof := lowerQ_orderFree hl
    simp only [lowerQ, hof, ↓reduceIte] at hl
    obtain ⟨pred, es, hf, hs, -⟩ := lowerCore_some hl
    rcases hu with hu | hu
    · rw [lowerE_supported _ _ hf] at hu
      cases hu
    · rw [lowerL_supported _ _ hs] at hu
      cases hu

/-- What a passing gate establishes about the closure: it resolves, lowers and is well
typed; every node is order free and all its calls have usable entries. -/
theorem gate_closure_supported (c : Checkers) (g : Request → Bool) (hg : GateSound c g)
    (r : Request) (h : g r = true) :
    ∃ ns plans cat, pipelineNodes c.resolve r.impl.closure = some ns ∧
      lowerDag c.registry ns = some plans ∧
      typeDag c.registry (c.catalog r.impl.compiledArtifact) ns = some cat ∧
      ∀ nq ∈ ns, nq.2.OrderFree ∧ nq.2.filter.supported c.registry = true ∧
        Expr.supportedList c.registry nq.2.select = true := by
  obtain ⟨ns, plans, cat, hns, hlow, hty⟩ :=
    (closureStatus_supported_iff c r.impl.version).1 (hg r h).support.1
  refine ⟨ns, plans, cat, hns, hlow, hty, fun nq hm => ?_⟩
  obtain ⟨p, hp⟩ := lowerDag_mem hlow nq hm
  have hof := lowerQ_orderFree hp
  simp only [lowerQ, hof, ↓reduceIte] at hp
  obtain ⟨pred, es, hf, hs, -⟩ := lowerCore_some hp
  exact ⟨hof, lowerE_supported _ _ hf, lowerL_supported _ _ hs⟩

/-- With sound checkers: the semantics the generated goals of a passing request are
about is the semantics of the lowered closure — not an over-approximation of an
unsupported construct. -/
theorem gate_semantics_lowered (σ : Interp) (c : Checkers) (hc : CheckersSound σ c)
    (g : Request → Bool) (hg : GateSound c g) (r : Request) (h : g r = true) :
    ∃ ns plans, versionSem σ.E r.impl.version r.spec.target =
        some (dagSem (srcSem σ.E.env) ns r.spec.target) ∧
      lowerDag σ.E.env.reg ns = some plans ∧
      ∀ db o, dagSem (srcSem σ.E.env) ns r.spec.target db o ↔
        dagSem (IR.irSem σ.E.env) plans r.spec.target db o := by
  obtain ⟨ns, plans, _, hns, hlow, -, -⟩ := gate_closure_supported c g hg r h
  rw [hc.resolve] at hns
  rw [hc.registry] at hlow
  exact ⟨ns, plans, by simp [versionSem, ImplIdentity.version, hns], hlow,
    dagLowering_sound σ.E.env σ.E.env.reg ns plans hlow r.spec.target⟩

/-! ### Semantic consequences -/

/-- RV-02 / RV-08 / RV-12: every required obligation's **generated goal** under its
approved assumptions holds for the current version, the assumptions are satisfiable, and
in delta / equivalence mode the generated preservation goal (with the identified
baseline, scope and statement) holds under satisfiable preservation assumptions. -/
theorem gate_semantic_sound (σ : Interp) (c : Checkers) (hc : CheckersSound σ c)
    (g : Request → Bool) (hg : GateSound c g) (r : Request) (h : g r = true) :
    ApprovalValid c r ∧
    (∀ p ∈ r.spec.propositions,
      (genGoal r.spec r.impl.version p (r.spec.approvedFor p)).denote σ.E ∧
      satDenote σ.E (r.spec.approvedFor p)) ∧
    (r.spec.mode ≠ .full → ∃ b sc st, r.impl.baseline = some b ∧
      r.spec.observationScope = some sc ∧ r.spec.preservationStatement = some st ∧
      (genPresGoal r.spec r.impl.version b sc st r.spec.preservationAssumptions).denote σ.E ∧
      satDenote σ.E r.spec.preservationAssumptions) := by
  have hv := hg r h
  refine ⟨hv.approved, fun p hp => ?_, fun hm => ?_⟩
  · obtain ⟨⟨e, _, _, hpr⟩, _⟩ := hv.obligations p hp
    exact proved_semantics σ c hc hpr
  · obtain ⟨_, b, sc, st, _, hb, hs, hst, _, _, _, _, ⟨pe, _, _, hpv⟩, _⟩ := hv.preservation hm
    exact ⟨b, sc, st, hb, hs, hst, pres_proved_semantics σ c hc hpv⟩

/-- RV-09 / RV-15: the current version's compiled graph was read, its closure checked
(closed, acyclic) and bound to the identity; its configuration states the supported
semantics with atomic writes; every node is a full-refresh `table` or `view`. -/
theorem gate_version_sound (c : Checkers) (g : Request → Bool) (hg : GateSound c g)
    (r : Request) (h : g r = true) :
    ∃ gr cfg, c.graph r.impl.compiledArtifact = some gr ∧ c.config r.impl.configuration = some cfg ∧
      Dependency.closureIdentity gr r.closureOrder = some r.impl.closure ∧
      (∀ n, Dependency.Reach gr r.spec.target n → n ∈ r.closureOrder ∨ n ∈ gr.sources) ∧
      (∀ n, Dependency.Reach gr r.spec.target n → ¬ Dependency.Path gr n n) ∧
      r.impl.semanticsVersion = supportedSemantics ∧ cfg.atomicWrites = true ∧
      ∀ n ∈ r.closureOrder, supportedKind gr n = true := by
  obtain ⟨gr, cfg, hgr, hcfg, hck, hid, _, hsv, hat, hk⟩ := (hg r h).version
  exact ⟨gr, cfg, hgr, hcfg, hid, Dependency.checkClosure_closed gr _ _ hck,
    Dependency.checkClosure_acyclic gr _ _ hck, hsv, hat, hk⟩

/-- RV-13: the baseline is the version registered for the baseline requirement revision,
and it is itself a checked, supported version. -/
theorem gate_baseline_sound (c : Checkers) (g : Request → Bool) (hg : GateSound c g)
    (r : Request) (h : g r = true) (hm : r.spec.mode ≠ .full) :
    ∃ br b, r.spec.baseReqRevision = some br ∧ r.impl.baseline = some b ∧
      c.baselineOf br r.spec.target = some b ∧
      VersionValid c r.spec.target b r.baselineClosureOrder := by
  obtain ⟨br, b, _, _, hbr, hb, _, _, hreg, hver, _⟩ := (hg r h).preservation hm
  exact ⟨br, b, hbr, hb, hreg, hver⟩

/-- RV-14 / N-20: preservation of the generated goal transfers to real engines that conform
to the per-node semantics and are live. Conformance of every admissible input to both
catalogs is not a hypothesis: it follows from the approved, certified preservation
assumptions. -/
theorem gate_real_preservation (σ : Interp) (c : Checkers) (hc : CheckersSound σ c)
    (g : Request → Bool) (hg : GateSound c g) (r : Request) (h : g r = true)
    (hm : r.spec.mode ≠ .full) :
    ∃ b pd ns os, r.impl.baseline = some b ∧
      pipelineNodes σ.E.resolve r.impl.closure = some ns ∧
      pipelineNodes σ.E.resolve b.closure = some os ∧
      ∀ (rOld rNew : Semantics Database Table),
        (∀ i o, rOld i o → dagSem (srcSem σ.E.env) os r.spec.target i o) →
        (∀ i o, rNew i o → dagSem (srcSem σ.E.env) ns r.spec.target i o) →
        (∀ i, asDenote σ.E r.spec.preservationAssumptions i → ∃ o, rOld i o) →
        (∀ i, asDenote σ.E r.spec.preservationAssumptions i → ∃ o, rNew i o) →
        Preserves (asDenote σ.E r.spec.preservationAssumptions) rOld (presObs pd) rNew (presObs pd) := by
  have hv := hg r h
  obtain ⟨_, b, sc, st, _, hb, _, _, _, _, _, ⟨ns, os, hns, hos, hen, heo⟩, _⟩ := hv.preservation hm
  obtain ⟨b', sc', st', hb', _, _, hden, _⟩ := (gate_semantic_sound σ c hc g hg r h).2.2 hm
  rw [hb] at hb'
  cases hb'
  rw [hc.resolve] at hns hos
  rw [hc.registry] at hen heo
  simp only [Goal.denote, genPresGoal] at hden
  obtain ⟨pd, b'', _, sem, old, hbb, _, _, _, _, hsem, hold, hpres⟩ := hden
  cases hbb
  simp only [versionSem, ImplIdentity.version, hns, hos, Option.map_some, Option.some.injEq] at hsem hold
  subst hsem
  subst hold
  obtain ⟨b₂, hb₂, ⟨a₁, ha₁, hc₁⟩, ⟨a₂, ha₂, hc₂⟩⟩ := hv.conformance hm
  have hbb : b₂ = b := Option.some.inj (hb₂.symm.trans hb)
  subst hbb
  have hconf : ∀ db, asDenote σ.E r.spec.preservationAssumptions db →
      Conforms (c.catalog b₂.compiledArtifact) db ∧
      Conforms (c.catalog r.impl.compiledArtifact) db := by
    intro db hadm
    obtain ⟨d₁, hd₁, hp₁⟩ := hadm a₁ ha₁
    obtain ⟨d₂, hd₂, hp₂⟩ := hadm a₂ ha₂
    exact ⟨hc.conformance a₂ _ hc₂ d₂ hd₂ db hp₂, hc.conformance a₁ _ hc₁ d₁ hd₁ db hp₁⟩
  refine ⟨b₂, pd, ns, os, hb, hns, hos, fun rOld rNew cO cN lO lN => ?_⟩
  exact dag_preservation_transfer σ.E.env σ.E.consistent (presObs_permInv pd) os ns _ _ heo hen r.spec.target
    _ hconf rOld rNew cO cN lO lN hpres

theorem gate_full_complete (c : Checkers) (g : Request → Bool) (hg : GateSound c g)
    (r : Request) (h : g r = true) (hm : r.spec.mode = .full) :
    ∃ head, c.reqStore r.spec.reqRevision r.spec.target = some head ∧
      ∀ e ∈ head.entries, e ∈ r.spec.propositions := by
  obtain ⟨head, hh, _, hfull, _, _⟩ := (hg r h).requirements
  exact ⟨head, hh, (hfull hm).2⟩

theorem gate_delta_complete (c : Checkers) (g : Request → Bool) (hg : GateSound c g)
    (r : Request) (h : g r = true) (hm : r.spec.mode = .delta) :
    ∃ b head base, r.spec.baseReqRevision = some b ∧
      c.reqStore r.spec.reqRevision r.spec.target = some head ∧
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
    (r : Request) (hm : r.spec.mode ≠ .full) (hb : r.impl.baseline = none) : g r ≠ true := by
  intro hp
  obtain ⟨_, b, _, _, _, hb', _⟩ := (hg r hp).preservation hm
  rw [hb] at hb'
  cases hb'

/-- RV-13: a baseline that is not the version registered for the baseline requirement
revision is rejected (no mixing of baseline versions). -/
theorem baseline_mismatch_rejected (c : Checkers) (g : Request → Bool) (hg : GateSound c g)
    (r : Request) (hm : r.spec.mode ≠ .full) (br : Digest) (b : VersionIdentity)
    (hbr : r.spec.baseReqRevision = some br) (hb : r.impl.baseline = some b)
    (hne : c.baselineOf br r.spec.target ≠ some b) : g r ≠ true := by
  intro hp
  obtain ⟨br', b', _, _, hbr', hb', _, _, hreg, _⟩ := (hg r hp).preservation hm
  rw [hbr] at hbr'
  rw [hb] at hb'
  cases hbr'
  cases hb'
  exact hne hreg

theorem missing_preservation_rejected (c : Checkers) (g : Request → Bool) (hg : GateSound c g)
    (r : Request) (hm : r.spec.mode ≠ .full) (hp0 : r.preservation = []) : g r ≠ true := by
  intro hp
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, ⟨pe, hpe, _⟩, _⟩ := (hg r hp).preservation hm
  rw [hp0] at hpe
  cases hpe

/-- RV-14: a DAG outside the exact fragment is rejected in delta / equivalence mode. -/
theorem inexact_rejected (c : Checkers) (g : Request → Bool) (hg : GateSound c g)
    (r : Request) (hm : r.spec.mode ≠ .full) (ns : List (String × Query))
    (hns : pipelineNodes c.resolve r.impl.closure = some ns)
    (hx : exactDag c.registry (c.catalog r.impl.compiledArtifact) ns = false) : g r ≠ true := by
  intro hp
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, ⟨ns', _, hns', _, hen, _⟩, _⟩ := (hg r hp).preservation hm
  rw [hns] at hns'
  cases hns'
  rw [hx] at hen
  cases hen

/-- RV-15: an unsupported node kind (incremental / operation) is rejected. -/
theorem unsupported_kind_rejected (c : Checkers) (g : Request → Bool) (hg : GateSound c g)
    (r : Request) (gr : Dependency.Graph) (hgr : c.graph r.impl.compiledArtifact = some gr)
    (n : String) (hn : n ∈ r.closureOrder) (hk : supportedKind gr n = false) : g r ≠ true := by
  intro hp
  obtain ⟨gr', _, hgr', _, _, _, _, _, _, hks⟩ := (hg r hp).version
  simp only [ImplIdentity.version] at hgr'
  rw [hgr] at hgr'
  cases hgr'
  rw [hks n hn] at hk
  cases hk

/-- RV-15: non-atomic writes or another semantics version are rejected. -/
theorem unsupported_config_rejected (c : Checkers) (g : Request → Bool) (hg : GateSound c g)
    (r : Request) (cfg : ExecConfig) (hcfg : c.config r.impl.configuration = some cfg)
    (hbad : cfg.atomicWrites = false ∨ r.impl.semanticsVersion ≠ supportedSemantics) :
    g r ≠ true := by
  intro hp
  obtain ⟨_, cfg', _, hcfg', _, _, _, hsv, hat, _⟩ := (hg r hp).version
  simp only [ImplIdentity.version] at hcfg' hsv
  rw [hcfg] at hcfg'
  cases hcfg'
  rcases hbad with h1 | h1
  · rw [h1] at hat
    cases hat
  · exact h1 hsv

/-- REQ-04 / P03: without a human approval event in the history the gate rejects;
approvals by AI or tools never count. -/
theorem unapproved_rejected (c : Checkers) (g : Request → Bool) (hg : GateSound c g)
    (r : Request) (hno : ∀ e ∈ r.history, ¬ Lifecycle.IsHumanApproval e) : g r ≠ true := by
  intro hp
  have ha := (hg r hp).approved.2
  simp only [lifecycleState] at ha
  rw [Lifecycle.approved_stable _ r.history hno] at ha
  cases ha

theorem duplicate_keys_rejected (c : Checkers) (g : Request → Bool) (hg : GateSound c g)
    (r : Request) (hd : ¬ (r.spec.propositions.map PropSpec.key).Nodup) : g r ≠ true :=
  fun hp => hd (hg r hp).wellFormed.1

theorem conflicting_evidence_rejected (c : Checkers) (g : Request → Bool) (hg : GateSound c g)
    (r : Request) (p : PropSpec) (hp : p ∈ r.spec.propositions) (e : ProofEvidence)
    (he : e ∈ r.evidence) (hk : e.key = p.key)
    (hbad : evidenceVerdict c r.spec r.impl.version p e = .refuted ∨
      evidenceVerdict c r.spec r.impl.version p e = .invalidAssumptions) : g r ≠ true := by
  intro hg'
  have := ((hg r hg').obligations p hp).2 e he (by simp [hk])
  rcases hbad with h | h
  · exact this.1 h
  · exact this.2 h

/-- RV-12: if every relevant evidence declares a goal other than the generated one, the
gate rejects (substitution by a different or weaker statement). -/
theorem substitution_rejected (c : Checkers) (g : Request → Bool) (hg : GateSound c g)
    (r : Request) (p : PropSpec) (hp : p ∈ r.spec.propositions)
    (hsub : ∀ e ∈ r.evidence, e.key = p.key → ∀ used, e.goal ≠ genGoal r.spec r.impl.version p used) :
    g r ≠ true := by
  intro hg'
  obtain ⟨⟨e, he, hk, hpr⟩, _⟩ := (hg r hg').obligations p hp
  obtain ⟨used, hgoal, _⟩ := proved_goal_generated c hpr
  exact hsub e he (by simpa using hk) used hgoal

/-- RV-12: a proposition whose library definition is missing, for another table, or with
other columns (number or types) than the target's schema is rejected. -/
theorem type_mismatch_rejected (c : Checkers) (g : Request → Bool) (hg : GateSound c g)
    (r : Request) (p : PropSpec) (hp : p ∈ r.spec.propositions) (hbad : ¬ ReqTypeValid c r p) :
    g r ≠ true := fun hg' => hbad ((hg r hg').types.1 p hp)

/-- A requirement whose declared columns differ from the schema of the target — in number
or in the type of any column — is rejected. -/
theorem column_type_mismatch_rejected (c : Checkers) (g : Request → Bool) (hg : GateSound c g)
    (r : Request) (p : PropSpec) (hp : p ∈ r.spec.propositions) (rd : ReqDef)
    (hrd : c.lib.req p.statement = some rd)
    (hne : targetSchema c r.impl.version r.spec.target ≠ some rd.columns) : g r ≠ true := by
  refine type_mismatch_rejected c g hg r p hp ?_
  rintro ⟨rd', hrd', -, hs⟩
  rw [hrd] at hrd'
  cases hrd'
  exact hne hs

/-- A request that passes the gate has a typed target, and every required statement
declares exactly its columns. -/
theorem gate_columns_typed (c : Checkers) (g : Request → Bool) (hg : GateSound c g)
    (r : Request) (h : g r = true) (p : PropSpec) (hp : p ∈ r.spec.propositions) :
    ∃ rd, c.lib.req p.statement = some rd ∧
      targetSchema c r.impl.version r.spec.target = some rd.columns := by
  obtain ⟨rd, hrd, -, hs⟩ := (hg r h).types.1 p hp
  exact ⟨rd, hrd, hs⟩

/-! ## Delta coverage of existing requirements (RV-16) -/

inductive CoverageGap where
  | noBaselineProof
  | assumptionsNotIncluded
  | notWithinScope
  deriving DecidableEq, Repr

/-- Why an existing requirement `p` is **not** guaranteed by a delta pass. Empty list =
covered: proved for the baseline, its assumptions include the preservation assumptions,
and its postcondition depends only on the preservation observation. -/
def coverageGaps (c : Checkers) (r : Request) (b : VersionIdentity) (st : Digest) (p : PropSpec) :
    List CoverageGap :=
  (if r.baselineEvidence.any (fun e => e.key == p.key && evidenceVerdict c r.spec b p e == .proved)
    then [] else [.noBaselineProof]) ++
  (if r.spec.preservationAssumptions.all (r.spec.approvedFor p).contains then []
    else [.assumptionsNotIncluded]) ++
  (if c.factors p.statement st then [] else [.notWithinScope])

/-- RV-16: an existing requirement without coverage gaps holds for the new version (its
generated goal), under sound checkers and a passing delta / equivalence gate. -/
theorem coverage_transfer (σ : Interp) (c : Checkers) (hc : CheckersSound σ c)
    (g : Request → Bool) (hg : GateSound c g) (r : Request) (h : g r = true)
    (hm : r.spec.mode ≠ .full) (b : VersionIdentity) (st : Digest) (hb : r.impl.baseline = some b)
    (hst : r.spec.preservationStatement = some st) (p : PropSpec)
    (hgap : coverageGaps c r b st p = []) :
    (genGoal r.spec r.impl.version p (r.spec.approvedFor p)).denote σ.E := by
  simp only [coverageGaps, List.append_eq_nil_iff, ite_eq_left_iff, reduceCtorEq, imp_false,
    Decidable.not_not] at hgap
  obtain ⟨⟨hbase, hsub⟩, hfac⟩ := hgap
  simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hbase
  obtain ⟨e, _, _, hbp⟩ := hbase
  have hbden := (proved_semantics σ c hc hbp).1
  have hsub' : ∀ x ∈ r.spec.preservationAssumptions, x ∈ r.spec.approvedFor p := by
    intro x hx
    simpa using List.all_eq_true.1 hsub x hx
  obtain ⟨b', sc', st', hb', _, hst', hpden, _⟩ := (gate_semantic_sound σ c hc g hg r h).2.2 hm
  rw [hb] at hb'
  cases hb'
  rw [hst] at hst'
  cases hst'
  simp only [Goal.denote, genPresGoal] at hpden
  obtain ⟨pd, bb, _, sem, old, hbb, _, hpd, _, _, hsem, hold, hpres⟩ := hpden
  cases hbb
  have hadm : ∀ i, asDenote σ.E (r.spec.approvedFor p) i →
      asDenote σ.E r.spec.preservationAssumptions i := fun i ha => asDenote_mono hsub' ha
  cases hk : p.kind with
  | post =>
    simp only [Goal.denote, genGoal, hk, ObligationKind.goalKind] at hbden ⊢
    obtain ⟨rd, semB, hrd, hrt, hsemB, hpc⟩ := hbden
    rw [hold] at hsemB
    cases hsemB
    have hF := hc.factors _ _ hfac rd pd hrd hpd
    exact ⟨rd, sem, hrd, hrt, hsem, preserves_transfer_restrict_partial hadm hpres rd.post
      (fun i s s' hobs hps => hF i s s' hobs hps) false hpc⟩
  | success =>
    simp only [Goal.denote, genGoal, hk, ObligationKind.goalKind] at hbden ⊢
    obtain ⟨rd, semB, hrd, hrt, hsemB, hts⟩ := hbden
    rw [hold] at hsemB
    cases hsemB
    exact ⟨rd, sem, hrd, hrt, hsem, preserves_transfer_restrict_total hadm hpres rd.post rd.post
      true true hts⟩

/-! ## Release gate (I-01, D06, REQ-27, RV-07, RV-11, N-16) -/

structure CheckRecord where
  assumption : String × Digest
  snapshot : Snapshot
  context : Digest
  result : Digest
  deriving DecidableEq, Repr

structure ReleaseRequest where
  proof : Request
  snapshot : Snapshot
  context : Digest
  checks : List CheckRecord
  attestations : List Attestation
  deriving DecidableEq, Repr

/-- N-16: the snapshot names each table at most once and covers every source table of the
current closure. -/
def snapshotOk (c : Checkers) (rr : ReleaseRequest) : Bool :=
  match c.graph rr.proof.impl.compiledArtifact with
  | some g => decide (rr.snapshot.map Prod.fst).Nodup &&
      g.sources.all fun s => (rr.snapshot.map Prod.fst).contains s
  | none => false

def SnapshotValid (c : Checkers) (rr : ReleaseRequest) : Prop :=
  ∃ g, c.graph rr.proof.impl.compiledArtifact = some g ∧ (rr.snapshot.map Prod.fst).Nodup ∧
    ∀ s ∈ g.sources, s ∈ rr.snapshot.map Prod.fst

theorem snapshotOk_iff (c : Checkers) (rr : ReleaseRequest) :
    snapshotOk c rr = true ↔ SnapshotValid c rr := by
  unfold snapshotOk SnapshotValid
  cases c.graph rr.proof.impl.compiledArtifact <;> simp [List.all_eq_true]

/-- N-16: context dependence from the approved library; unknown counts as dependent. -/
def ctxDep (c : Checkers) (a : String × Digest) : Bool :=
  match c.lib.assume a with
  | some d => d.contextDependent
  | none => true

def checkRel (c : Checkers) (rr : ReleaseRequest) (a : String × Digest) (k : CheckRecord) : Bool :=
  k.assumption == a && k.snapshot == rr.snapshot && (!ctxDep c a || k.context == rr.context)

def checkPass (c : Checkers) (a : String × Digest) (k : CheckRecord) : Bool :=
  c.dataCheck k.snapshot a k.context k.result == some true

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
  gate c rr.proof && snapshotOk c rr &&
    rr.proof.spec.allAssumptions.all (fun a => confirmedBy rr.checks (checkRel c rr a) (checkPass c a)) &&
    policyOk c rr

structure ReleaseValid (c : Checkers) (rr : ReleaseRequest) : Prop where
  proofGate : GateValid c rr.proof
  snapshot : SnapshotValid c rr
  confirmed : ∀ a ∈ rr.proof.spec.allAssumptions,
    ConfirmedBy rr.checks (checkRel c rr a) (checkPass c a)
  policy : PolicyValid c rr

theorem releaseGate_iff (c : Checkers) (rr : ReleaseRequest) :
    releaseGate c rr = true ↔ ReleaseValid c rr := by
  simp only [releaseGate, Bool.and_eq_true, List.all_eq_true, gate_iff, confirmedBy_iff,
    policyOk_iff, snapshotOk_iff]
  constructor
  · rintro ⟨⟨⟨hg, hs⟩, hc⟩, hp⟩
    exact ⟨hg, hs, hc, hp⟩
  · intro hv
    exact ⟨⟨⟨hv.proofGate, hv.snapshot⟩, hv.confirmed⟩, hv.policy⟩

theorem releaseGate_sound (c : Checkers) (rr : ReleaseRequest) (h : releaseGate c rr = true) :
    ReleaseValid c rr := (releaseGate_iff c rr).1 h

def ReleaseSound (c : Checkers) (g : ReleaseRequest → Bool) : Prop :=
  ∀ rr, g rr = true → ReleaseValid c rr

theorem releaseGate_semantic_sound (σ : Interp) (c : Checkers) (hc : CheckersSound σ c)
    (g : ReleaseRequest → Bool) (hg : ReleaseSound c g) (rr : ReleaseRequest)
    (h : g rr = true) :
    (∀ p ∈ rr.proof.spec.propositions,
      (genGoal rr.proof.spec rr.proof.impl.version p (rr.proof.spec.approvedFor p)).denote σ.E) ∧
    (∀ a ∈ rr.proof.spec.allAssumptions, ∃ ctx, σ.holdsOn rr.snapshot a ctx ∧
      (ctxDep c a = true → ctx = rr.context)) ∧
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
    simp only [checkRel, checkPass, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true,
      Bool.not_eq_true'] at hrel hok
    obtain ⟨⟨hka, hks⟩, hctx⟩ := hrel
    refine ⟨k.context, ?_, fun hd => ?_⟩
    · rw [← hks]
      exact hc.dataPass _ _ _ _ hok
    · rcases hctx with h1 | h1
      · rw [hd] at h1
        cases h1
      · exact h1
  · obtain ⟨pol, hpol, hres, horg⟩ := hv.policy
    refine ⟨pol, hpol, fun n hn => ?_, ?_⟩
    · obtain ⟨⟨att, hatt, hrel, hok⟩, _⟩ := hres n hn
      simp only [residualRel, attBound, attPass, Bool.and_eq_true, beq_iff_eq] at hrel hok
      exact ⟨att, hatt, hrel.1, hrel.2.1.1, hrel.2.1.2, hrel.2.2, hc.attPass _ hok⟩
    · obtain ⟨⟨att, hatt, hrel, hok⟩, _⟩ := horg
      simp only [orgRel, attBound, attPass, Bool.and_eq_true, beq_iff_eq,
        List.contains_iff_mem] at hrel hok
      exact ⟨att, hatt, hrel.1.1, hrel.1.2, hrel.2.1.1, hrel.2.1.2, hrel.2.2, hc.attPass _ hok⟩

theorem conflicting_check_rejected (c : Checkers) (g : ReleaseRequest → Bool)
    (hg : ReleaseSound c g) (rr : ReleaseRequest) (a : String × Digest)
    (ha : a ∈ rr.proof.spec.allAssumptions) (k : CheckRecord) (hk : k ∈ rr.checks)
    (hrel : checkRel c rr a k = true) (hbad : checkPass c a k = false) : g rr ≠ true := by
  intro h
  have := ((hg rr h).confirmed a ha).2 k hk hrel
  rw [hbad] at this
  cases this

/-- N-16: a snapshot that does not identify every source table blocks release. -/
theorem incomplete_snapshot_rejected (c : Checkers) (g : ReleaseRequest → Bool)
    (hg : ReleaseSound c g) (rr : ReleaseRequest) (gr : Dependency.Graph)
    (hgr : c.graph rr.proof.impl.compiledArtifact = some gr) (s : String) (hs : s ∈ gr.sources)
    (hmiss : s ∉ rr.snapshot.map Prod.fst) : g rr ≠ true := by
  intro h
  obtain ⟨gr', hgr', _, hcov⟩ := (hg rr h).snapshot
  rw [hgr] at hgr'
  cases hgr'
  exact hmiss (hcov s hs)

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

theorem missing_policy_rejected (c : Checkers) (g : ReleaseRequest → Bool)
    (hg : ReleaseSound c g) (rr : ReleaseRequest) (hn : c.policy rr.proof.spec.target = none) :
    g rr ≠ true := by
  intro h
  obtain ⟨pol, hpol, _⟩ := (hg rr h).policy
  rw [hn] at hpol
  cases hpol

/-! ## CI gate selection (I-05)

The verification report is defined in `Flowtract.Report`. -/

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

end Flowtract
