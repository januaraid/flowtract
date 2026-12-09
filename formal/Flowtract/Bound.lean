import Flowtract.Gate
import Flowtract.GateRejections
import Flowtract.Lifecycle
import Flowtract.TestReplacement

/-!
# Flowtract.Bound — the connected gates (F1: G-1, G-2, G-3, G-5, G-8, G-10, N-20)
(REQ-04, REQ-10, REQ-14, REQ-15, REQ-27, REQ-42, REQ-44, D03, D07)

`Flowtract.Gate` stays unchanged. This module adds the connections that the inventory found
missing, as a **strict strengthening**: the bound gates are the v0.6 gates *and* additional
conditions, so every property proved for `GateValid` / `ReleaseValid` (and for every sound
gate) applies to what the bound gates accept (`boundGate_core`, `boundRelease_core`).

* **G-1 / G-8 — evidence binding.** Evidence is stored with an `EvidenceBinding`: the tool
  versions it was produced with and the requirement commit. The generated `BoundGoal` adds
  the binding of the request (`genBinding`: `ImplIdentity.toolVersions`, `reqCommit`) to the
  generated goal. Reuse (`reusableBound`) needs an identical bound goal, and the bound gate
  rejects a request that carries any evidence with another binding (stale evidence is an
  error, not ignored).
* **G-2 — natural-language source.** `NlSources` gives, per required proposition, the
  digest of its natural-language source text. It must cover exactly the required
  propositions and be the pair stored in the requirement repository (`nlStore`, D07).
* **G-3 — lifecycle.** The approval subject is the digest `subject spec nl`. The request
  carries the event history of the requirement artifact; the gate requires that the
  lifecycle state has this subject as its current content and as its human-approved
  content. Hence no acceptance without a human approval event, none after a later edit, and
  `Lifecycle.Accepted` of the recorded result ↔ the bound gate passes
  (`accepted_iff_boundGate`).
* **N-20 — catalog conformance.** In delta / equivalence mode the approved preservation
  assumptions must contain assumptions certified (`conformance`) to imply conformance of
  the input to the catalogs of both versions. Being approved assumptions they are data
  assumptions confirmed by the release gate on the same snapshot. The free hypothesis of
  `gate_real_preservation` is thereby discharged (`bound_real_preservation`).
* **G-10 — inherited requirements.** `inheritStatus` reports an existing requirement as
  inherited only if it has no coverage gap **and** its own approved assumptions are
  confirmed on the release snapshot; otherwise `notInheritable` with the reasons.
* **G-5 — test replacement.** `testReplaceable` is derived from the gate inputs: release
  gate passed, a required postcondition certified to imply the test property, and the
  success obligation as well if the test also fails on run errors.
-/

namespace Flowtract

open Flowtract.Sql Flowtract.Pipeline

/-! ## G-1 / G-8: evidence binding -/

/-- What a piece of evidence is bound to besides its declared goal. -/
structure EvidenceBinding where
  /-- Versions of the tools that produced and checked the evidence (REQ-14). -/
  toolVersions : List (String × String)
  /-- Requirement commit the evidence was produced against (REQ-44). -/
  reqCommit : Digest
  deriving DecidableEq, Repr

/-- The binding of a request: tool versions of the implementation identity and the
requirement commit of the approved specification. -/
def genBinding (s : SpecIdentity) (i : ImplIdentity) : EvidenceBinding :=
  ⟨i.toolVersions, s.reqCommit⟩

structure BoundGoal where
  goal : Goal
  binding : EvidenceBinding
  deriving DecidableEq, Repr

def genBoundGoal (s : SpecIdentity) (i : ImplIdentity) (p : PropSpec) (used : AssumptionSet) :
    BoundGoal :=
  ⟨genGoal s i.version p used, genBinding s i⟩

def genBoundPresGoal (s : SpecIdentity) (i : ImplIdentity) (b : VersionIdentity) (sc st : Digest)
    (used : AssumptionSet) : BoundGoal :=
  ⟨genPresGoal s i.version b sc st used, genBinding s i⟩

structure BoundEvidence where
  binding : EvidenceBinding
  evidence : ProofEvidence
  deriving DecidableEq, Repr

structure BoundPreservation where
  binding : EvidenceBinding
  evidence : PreservationEvidence
  deriving DecidableEq, Repr

/-- The bound goal a piece of evidence declares. -/
def BoundEvidence.declared (e : BoundEvidence) : BoundGoal := ⟨e.evidence.goal, e.binding⟩

/-- Reuse criterion (REQ-15, REQ-42): identical key and identical bound goal (version
identity, statement, assumptions, tool versions, requirement commit). -/
def reusableBound (e : BoundEvidence) (key : String × ObligationKind) (g : BoundGoal) : Bool :=
  e.evidence.key == key && e.declared == g

theorem reusableBound_sound (e : BoundEvidence) (key : String × ObligationKind) (g : BoundGoal)
    (h : reusableBound e key g = true) : e.evidence.key = key ∧ e.declared = g := by
  simpa [reusableBound] using h

/-- The bound criterion implies the v0.6 criterion (it only adds conditions). -/
theorem reusableBound_reusable (e : BoundEvidence) (key : String × ObligationKind) (g : BoundGoal)
    (h : reusableBound e key g = true) : reusable e.evidence key g.goal = true := by
  obtain ⟨hk, hd⟩ := reusableBound_sound e key g h
  simp [reusable, hk, ← hd, BoundEvidence.declared]

/-- G-1: evidence produced with other tool versions is never reused. -/
theorem tool_change_blocks_reuse (e : BoundEvidence) (key : String × ObligationKind)
    (g : BoundGoal) (h : e.binding.toolVersions ≠ g.binding.toolVersions) :
    reusableBound e key g = false := by
  cases hr : reusableBound e key g
  · rfl
  · exact absurd (congrArg (fun x => x.binding.toolVersions) (reusableBound_sound _ _ _ hr).2) h

/-- G-8: evidence produced against another requirement commit is never reused. -/
theorem reqCommit_change_blocks_reuse (e : BoundEvidence) (key : String × ObligationKind)
    (g : BoundGoal) (h : e.binding.reqCommit ≠ g.binding.reqCommit) :
    reusableBound e key g = false := by
  cases hr : reusableBound e key g
  · rfl
  · exact absurd (congrArg (fun x => x.binding.reqCommit) (reusableBound_sound _ _ _ hr).2) h

/-- G-1 / G-8: the generated bound goal determines the tool versions, the requirement
commit and the whole version identity. -/
theorem genBoundGoal_inj {s s' : SpecIdentity} {i i' : ImplIdentity} {p p' : PropSpec}
    {u u' : AssumptionSet} (h : genBoundGoal s i p u = genBoundGoal s' i' p' u') :
    i.toolVersions = i'.toolVersions ∧ s.reqCommit = s'.reqCommit ∧ i.version = i'.version ∧
      p.statement = p'.statement ∧ u = u' := by
  simp only [genBoundGoal, genBinding, BoundGoal.mk.injEq, EvidenceBinding.mk.injEq] at h
  obtain ⟨hg, ht, hr⟩ := h
  obtain ⟨_, _, hv, hst, hu⟩ := genGoal_inj hg
  exact ⟨ht, hr, hv, hst, hu⟩

/-! ## Requests and checkers -/

/-- G-2: digest of the natural-language source text of each required proposition. -/
abbrev NlSources := List ((String × ObligationKind) × Digest)

structure BoundRequest where
  target : String
  spec : SpecIdentity
  approval : Option Approval
  impl : ImplIdentity
  closureOrder : List String
  baselineClosureOrder : List String
  evidence : List BoundEvidence
  preservation : List BoundPreservation
  baselineEvidence : List BoundEvidence
  /-- G-2: the natural-language side of the canonical pair. -/
  nl : NlSources
  /-- G-3: first content of the requirement artifact and its event history. -/
  initialContent : Digest
  history : List Lifecycle.Event
  deriving DecidableEq, Repr

/-- The v0.6 request contained in a bound request. -/
def BoundRequest.core (r : BoundRequest) : Request :=
  { target := r.target, spec := r.spec, approval := r.approval, impl := r.impl,
    closureOrder := r.closureOrder, baselineClosureOrder := r.baselineClosureOrder,
    evidence := r.evidence.map (·.evidence), preservation := r.preservation.map (·.evidence),
    baselineEvidence := r.baselineEvidence.map (·.evidence) }

structure BoundCheckers where
  base : Checkers
  /-- G-2 / G-3: digest of the approval subject (specification and natural-language sources). -/
  subject : SpecIdentity → NlSources → Digest
  /-- G-2: natural-language sources stored in the requirement repository (D07). -/
  nlStore : Digest → String → Option NlSources
  /-- N-20: certificate that an approved assumption implies conformance to the catalog of a
  compiled artifact. -/
  conformance : (String × Digest) → Digest → Bool
  /-- G-5: certificate that, under the given assumptions, a requirement statement implies a
  test property. -/
  impliesTest : AssumptionSet → Digest → Digest → Bool

structure BoundInterp where
  base : Interp
  /-- G-5: meaning of a test property. -/
  test : Digest → Option (Database → Table → Prop)

/-- External trust obligations of the bound gates (hypotheses, never axioms). -/
structure BoundCheckersSound (σ : BoundInterp) (c : BoundCheckers) : Prop where
  base : CheckersSound σ.base c.base
  conformance : ∀ a art, c.conformance a art = true → ∀ d, σ.base.E.lib.assume a = some d →
    ∀ db, d.pred db → Conforms (c.base.catalog art) db
  impliesTest : ∀ as st td, c.impliesTest as st td = true → ∀ rd T,
    σ.base.E.lib.req st = some rd → σ.test td = some T →
    ∀ db t, asDenote σ.base.E as db → rd.post db t → T db t

/-! ### G-1 / G-8: every evidence item carries the binding of the request -/

def bindingsOk (r : BoundRequest) : Bool :=
  r.evidence.all (fun e => e.binding == genBinding r.spec r.impl) &&
    r.preservation.all (fun e => e.binding == genBinding r.spec r.impl) &&
    r.baselineEvidence.all (fun e => e.binding == genBinding r.spec r.impl)

def BindingsValid (r : BoundRequest) : Prop :=
  (∀ e ∈ r.evidence, e.binding = genBinding r.spec r.impl) ∧
  (∀ e ∈ r.preservation, e.binding = genBinding r.spec r.impl) ∧
  (∀ e ∈ r.baselineEvidence, e.binding = genBinding r.spec r.impl)

theorem bindingsOk_iff (r : BoundRequest) : bindingsOk r = true ↔ BindingsValid r := by
  simp [bindingsOk, BindingsValid, List.all_eq_true, and_assoc]

/-! ### G-2: natural-language sources -/

def nlOk (c : BoundCheckers) (r : BoundRequest) : Bool :=
  r.nl.map Prod.fst == r.spec.propositions.map PropSpec.key &&
    match c.nlStore r.spec.reqCommit r.spec.target with
    | some st => r.nl.all st.contains
    | none => false

def NlValid (c : BoundCheckers) (r : BoundRequest) : Prop :=
  r.nl.map Prod.fst = r.spec.propositions.map PropSpec.key ∧
  ∃ st, c.nlStore r.spec.reqCommit r.spec.target = some st ∧ ∀ x ∈ r.nl, x ∈ st

theorem nlOk_iff (c : BoundCheckers) (r : BoundRequest) : nlOk c r = true ↔ NlValid c r := by
  unfold nlOk NlValid
  cases c.nlStore r.spec.reqCommit r.spec.target <;> simp [List.all_eq_true]

/-! ### G-3: lifecycle -/

def lifecycleState (r : BoundRequest) : Lifecycle.LState :=
  Lifecycle.run ⟨r.initialContent, none, none⟩ r.history

def lifecycleOk (c : BoundCheckers) (r : BoundRequest) : Bool :=
  (lifecycleState r).content == c.subject r.spec r.nl &&
    (lifecycleState r).approved == some (c.subject r.spec r.nl)

def LifecycleValid (c : BoundCheckers) (r : BoundRequest) : Prop :=
  (lifecycleState r).content = c.subject r.spec r.nl ∧
  (lifecycleState r).approved = some (c.subject r.spec r.nl)

theorem lifecycleOk_iff (c : BoundCheckers) (r : BoundRequest) :
    lifecycleOk c r = true ↔ LifecycleValid c r := by
  simp [lifecycleOk, LifecycleValid]

/-! ### N-20: catalog conformance as an approved assumption -/

def conformanceOk (c : BoundCheckers) (r : BoundRequest) : Bool :=
  match r.spec.mode with
  | .full => true
  | _ =>
    match r.impl.baseline with
    | some b =>
      r.spec.preservationAssumptions.any (fun a => c.conformance a r.impl.compiledArtifact) &&
        r.spec.preservationAssumptions.any (fun a => c.conformance a b.compiledArtifact)
    | none => false

def ConformanceValid (c : BoundCheckers) (r : BoundRequest) : Prop :=
  r.spec.mode ≠ .full → ∃ b, r.impl.baseline = some b ∧
    (∃ a ∈ r.spec.preservationAssumptions, c.conformance a r.impl.compiledArtifact = true) ∧
    (∃ a ∈ r.spec.preservationAssumptions, c.conformance a b.compiledArtifact = true)

theorem conformanceOk_iff (c : BoundCheckers) (r : BoundRequest) :
    conformanceOk c r = true ↔ ConformanceValid c r := by
  unfold conformanceOk ConformanceValid
  cases hm : r.spec.mode with
  | full => simp
  | delta | equivalence => cases hb : r.impl.baseline <;> simp [List.any_eq_true]

/-! ## The bound proof gate -/

def boundGate (c : BoundCheckers) (r : BoundRequest) : Bool :=
  gate c.base r.core && bindingsOk r && nlOk c r && lifecycleOk c r && conformanceOk c r

structure BoundGateValid (c : BoundCheckers) (r : BoundRequest) : Prop where
  core : GateValid c.base r.core
  bindings : BindingsValid r
  nl : NlValid c r
  lifecycle : LifecycleValid c r
  conformance : ConformanceValid c r

/-- Sound and complete (N-05). -/
theorem boundGate_iff (c : BoundCheckers) (r : BoundRequest) :
    boundGate c r = true ↔ BoundGateValid c r := by
  simp only [boundGate, Bool.and_eq_true, gate_iff, bindingsOk_iff, nlOk_iff, lifecycleOk_iff,
    conformanceOk_iff]
  constructor
  · rintro ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
    exact ⟨h1, h2, h3, h4, h5⟩
  · intro h
    exact ⟨⟨⟨⟨h.core, h.bindings⟩, h.nl⟩, h.lifecycle⟩, h.conformance⟩

def BoundGateSound (c : BoundCheckers) (g : BoundRequest → Bool) : Prop :=
  ∀ r, g r = true → BoundGateValid c r

theorem boundGate_isSound (c : BoundCheckers) : BoundGateSound c (boundGate c) :=
  fun r h => (boundGate_iff c r).1 h

/-- Strict strengthening: whatever a sound bound gate accepts passes the v0.6 gate, so
every v0.6 theorem about sound gates applies to its core request. -/
theorem boundGate_core (c : BoundCheckers) (g : BoundRequest → Bool) (hg : BoundGateSound c g)
    (r : BoundRequest) (h : g r = true) : gate c.base r.core = true :=
  gate_complete c.base r.core (hg r h).core

/-- Semantic soundness, inherited from the v0.6 gate. -/
theorem bound_semantic_sound (σ : Interp) (c : BoundCheckers) (hc : CheckersSound σ c.base)
    (g : BoundRequest → Bool) (hg : BoundGateSound c g) (r : BoundRequest) (h : g r = true) :
    ∀ p ∈ r.spec.propositions,
      (genGoal r.spec r.impl.version p (r.spec.approvedFor p)).denote σ.E ∧
      satDenote σ.E (r.spec.approvedFor p) :=
  (gate_semantic_sound σ c.base hc (gate c.base) (gate_isSound c.base) r.core
    (boundGate_core c g hg r h)).2.1

/-! ### G-1 / G-8 consequences -/

/-- G-1: a request carrying evidence produced with other tool versions is rejected. -/
theorem stale_tools_rejected (c : BoundCheckers) (g : BoundRequest → Bool)
    (hg : BoundGateSound c g) (r : BoundRequest) (e : BoundEvidence) (he : e ∈ r.evidence)
    (h : e.binding.toolVersions ≠ r.impl.toolVersions) : g r ≠ true := by
  intro hp
  have := (hg r hp).bindings.1 e he
  exact h (by rw [this]; rfl)

/-- G-8: a request carrying evidence produced against another requirement commit is
rejected. -/
theorem stale_reqCommit_rejected (c : BoundCheckers) (g : BoundRequest → Bool)
    (hg : BoundGateSound c g) (r : BoundRequest) (e : BoundEvidence) (he : e ∈ r.evidence)
    (h : e.binding.reqCommit ≠ r.spec.reqCommit) : g r ≠ true := by
  intro hp
  have := (hg r hp).bindings.1 e he
  exact h (by rw [this]; rfl)

/-- G-1 / G-8 / RV-12: for every required proposition some evidence declares exactly the
generated **bound** goal — the prover chooses neither the statement nor the binding. -/
theorem proved_bound_goal_generated (c : BoundCheckers) (g : BoundRequest → Bool)
    (hg : BoundGateSound c g) (r : BoundRequest) (h : g r = true) (p : PropSpec)
    (hp : p ∈ r.spec.propositions) :
    ∃ e ∈ r.evidence, ∃ used, e.declared = genBoundGoal r.spec r.impl p used ∧
      ∀ x ∈ used, x ∈ r.spec.approvedFor p := by
  have hv := hg r h
  obtain ⟨⟨e', he', _, hpr⟩, _⟩ := hv.core.obligations p hp
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 he'
  obtain ⟨used, hgoal, hsub⟩ := proved_goal_generated c.base hpr
  refine ⟨e, he, used, ?_, hsub⟩
  have hb := hv.bindings.1 e he
  simp only [BoundEvidence.declared, genBoundGoal, BoundGoal.mk.injEq]
  exact ⟨hgoal, hb⟩

/-! ### G-3 consequences -/

/-- G-3 / P03: without a human approval event in the history the gate rejects; approvals
by AI or tools never count. -/
theorem no_human_approval_rejected (c : BoundCheckers) (g : BoundRequest → Bool)
    (hg : BoundGateSound c g) (r : BoundRequest)
    (hno : ∀ e ∈ r.history, ¬ Lifecycle.IsHumanApproval e) : g r ≠ true := by
  intro hp
  have ha := (hg r hp).lifecycle.2
  simp only [lifecycleState] at ha
  rw [Lifecycle.approved_stable _ r.history hno] at ha
  cases ha

/-- G-3: the approved content is the current content. -/
theorem bound_approved_current (c : BoundCheckers) (g : BoundRequest → Bool)
    (hg : BoundGateSound c g) (r : BoundRequest) (h : g r = true) :
    (lifecycleState r).approved = some (lifecycleState r).content := by
  obtain ⟨h1, h2⟩ := (hg r h).lifecycle
  rw [h1, h2]

/-- G-3 / REQ-04: an edit after the last approval (to content other than the approved one)
invalidates the approval. -/
theorem edited_after_approval_rejected (c : BoundCheckers) (g : BoundRequest → Bool)
    (hg : BoundGateSound c g) (r : BoundRequest) (es : List Lifecycle.Event)
    (p : Lifecycle.Principal) (d : Digest) (hh : r.history = es ++ [.edit p d])
    (hne : (Lifecycle.run ⟨r.initialContent, none, none⟩ es).approved ≠ some d) : g r ≠ true := by
  intro hp
  have hcur := bound_approved_current c g hg r hp
  simp only [lifecycleState, hh, Lifecycle.run, List.foldl_append, List.foldl_cons, List.foldl_nil,
    Lifecycle.step] at hcur
  exact hne hcur

/-- G-2 / D07: one approved digest authorizes exactly one pair of specification and
natural-language sources, barring a collision of the subject digest between the two pairs
(`hcol`; collision resistance of the digest is an external obligation, Q-08). -/
theorem approval_binds_nl (c : BoundCheckers) (g : BoundRequest → Bool)
    (hg : BoundGateSound c g) (r r' : BoundRequest) (h : g r = true) (h' : g r' = true)
    (hsame : (lifecycleState r').approved = (lifecycleState r).approved)
    (hcol : c.subject r'.spec r'.nl = c.subject r.spec r.nl → r'.spec = r.spec ∧ r'.nl = r.nl) :
    r'.spec = r.spec ∧ r'.nl = r.nl := by
  have h1 := (hg r h).lifecycle.2
  have h2 := (hg r' h').lifecycle.2
  rw [hsame, h1] at h2
  exact hcol (Option.some.inj h2).symm

/-- G-2: altering the natural-language sources after approval (so that the subject digest
changes) is rejected, exactly like altering the specification. -/
theorem altered_subject_rejected (c : BoundCheckers) (g : BoundRequest → Bool)
    (hg : BoundGateSound c g) (r : BoundRequest)
    (hne : (lifecycleState r).approved ≠ some (c.subject r.spec r.nl)) : g r ≠ true :=
  fun hp => hne (hg r hp).lifecycle.2

/-- G-2: natural-language sources that are not the stored pair of the requirement commit
are rejected. -/
theorem nl_not_stored_rejected (c : BoundCheckers) (g : BoundRequest → Bool)
    (hg : BoundGateSound c g) (r : BoundRequest) (st : NlSources)
    (hst : c.nlStore r.spec.reqCommit r.spec.target = some st)
    (x : (String × ObligationKind) × Digest) (hx : x ∈ r.nl) (hout : x ∉ st) : g r ≠ true := by
  intro hp
  obtain ⟨_, st', hst', hall⟩ := (hg r hp).nl
  rw [hst] at hst'
  cases hst'
  exact hout (hall x hx)

/-- G-2: every required proposition has a natural-language source, and no other entry is
approved with it. -/
theorem nl_covers_required (c : BoundCheckers) (g : BoundRequest → Bool)
    (hg : BoundGateSound c g) (r : BoundRequest) (h : g r = true) :
    r.nl.map Prod.fst = r.spec.propositions.map PropSpec.key := (hg r h).nl.1

/-- The verdict the gate run records in the lifecycle of the requirement artifact. -/
def gateRecord (c : BoundCheckers) (r : BoundRequest) : Lifecycle.Event :=
  .record (c.subject r.spec r.nl) (if boundGate c r then .proved else .unknown)

/-- G-3: `Lifecycle.Accepted` after recording the gate run ↔ the bound gate passes. -/
theorem accepted_iff_boundGate (c : BoundCheckers) (r : BoundRequest)
    (hl : LifecycleValid c r) :
    Lifecycle.Accepted (Lifecycle.step (lifecycleState r) (gateRecord c r)) ↔
      boundGate c r = true := by
  obtain ⟨h1, h2⟩ := hl
  unfold Lifecycle.Accepted gateRecord
  simp only [Lifecycle.step, h1, h2, true_and, Option.some.injEq, Prod.mk.injEq]
  cases boundGate c r <;> simp

/-- G-3: an accepted lifecycle state whose evidence is the gate record implies the gate
passed (acceptance is never reached by a failing gate run). -/
theorem accepted_requires_gate (c : BoundCheckers) (r : BoundRequest)
    (h : Lifecycle.Accepted (Lifecycle.step (lifecycleState r) (gateRecord c r))) :
    boundGate c r = true := by
  obtain ⟨_, he⟩ := h
  simp only [Lifecycle.step, gateRecord, Option.some.injEq, Prod.mk.injEq] at he
  cases hb : boundGate c r
  · rw [hb] at he
    simp at he
  · rfl

/-! ### N-20 consequences -/

/-- N-20: in delta / equivalence mode a request without an approved assumption certified
to imply conformance to the current catalog is rejected. -/
theorem missing_conformance_rejected (c : BoundCheckers) (g : BoundRequest → Bool)
    (hg : BoundGateSound c g) (r : BoundRequest) (hm : r.spec.mode ≠ .full)
    (hno : ∀ a ∈ r.spec.preservationAssumptions,
      c.conformance a r.impl.compiledArtifact = false) : g r ≠ true := by
  intro hp
  obtain ⟨_, _, ⟨a, ha, hca⟩, _⟩ := (hg r hp).conformance hm
  rw [hno a ha] at hca
  cases hca

/-- N-20: preservation transfers to real engines **without** a free catalog-conformance
hypothesis: conformance of every admissible input follows from the approved, certified
assumptions (which the release gate confirms on the snapshot). -/
theorem bound_real_preservation (σ : BoundInterp) (c : BoundCheckers)
    (hc : BoundCheckersSound σ c) (g : BoundRequest → Bool) (hg : BoundGateSound c g)
    (r : BoundRequest) (h : g r = true) (hm : r.spec.mode ≠ .full) :
    ∃ b pd ns os, r.impl.baseline = some b ∧
      pipelineNodes σ.base.E.resolve r.impl.closure = some ns ∧
      pipelineNodes σ.base.E.resolve b.closure = some os ∧
      ∀ (rOld rNew : Semantics Database Table),
        (∀ i o, rOld i o → dagSem (srcSem σ.base.E.fnSem) os r.spec.target i o) →
        (∀ i o, rNew i o → dagSem (srcSem σ.base.E.fnSem) ns r.spec.target i o) →
        (∀ i, asDenote σ.base.E r.spec.preservationAssumptions i → ∃ o, rOld i o) →
        (∀ i, asDenote σ.base.E r.spec.preservationAssumptions i → ∃ o, rNew i o) →
        Preserves (asDenote σ.base.E r.spec.preservationAssumptions) rOld (presObs pd) rNew
          (presObs pd) := by
  obtain ⟨b, pd, ns, os, hb, hns, hos, hall⟩ :=
    gate_real_preservation σ.base c.base hc.base (gate c.base) (gate_isSound c.base) r.core
      (boundGate_core c g hg r h) hm
  refine ⟨b, pd, ns, os, hb, hns, hos, fun rOld rNew cO cN lO lN => hall rOld rNew cO cN lO lN ?_⟩
  intro db hadm
  obtain ⟨b', hb', ⟨a₁, ha₁, hc₁⟩, ⟨a₂, ha₂, hc₂⟩⟩ := (hg r h).conformance hm
  have hbb : b' = b := Option.some.inj (hb'.symm.trans hb)
  subst hbb
  obtain ⟨d₁, hd₁, hp₁⟩ := hadm a₁ ha₁
  obtain ⟨d₂, hd₂, hp₂⟩ := hadm a₂ ha₂
  exact ⟨hc.conformance a₂ _ hc₂ d₂ hd₂ db hp₂, hc.conformance a₁ _ hc₁ d₁ hd₁ db hp₁⟩

/-! ## The bound release gate -/

structure BoundReleaseRequest where
  proof : BoundRequest
  snapshot : Snapshot
  context : Digest
  checks : List CheckRecord
  attestations : List Attestation
  deriving DecidableEq, Repr

def BoundReleaseRequest.core (rr : BoundReleaseRequest) : ReleaseRequest :=
  { proof := rr.proof.core, snapshot := rr.snapshot, context := rr.context, checks := rr.checks,
    attestations := rr.attestations }

def boundReleaseGate (c : BoundCheckers) (rr : BoundReleaseRequest) : Bool :=
  boundGate c rr.proof && releaseGate c.base rr.core

structure BoundReleaseValid (c : BoundCheckers) (rr : BoundReleaseRequest) : Prop where
  proofGate : BoundGateValid c rr.proof
  release : ReleaseValid c.base rr.core

theorem boundReleaseGate_iff (c : BoundCheckers) (rr : BoundReleaseRequest) :
    boundReleaseGate c rr = true ↔ BoundReleaseValid c rr := by
  simp only [boundReleaseGate, Bool.and_eq_true, boundGate_iff, releaseGate_iff]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2⟩, fun h => ⟨h.proofGate, h.release⟩⟩

def BoundReleaseSound (c : BoundCheckers) (g : BoundReleaseRequest → Bool) : Prop :=
  ∀ rr, g rr = true → BoundReleaseValid c rr

theorem boundReleaseGate_isSound (c : BoundCheckers) : BoundReleaseSound c (boundReleaseGate c) :=
  fun rr h => (boundReleaseGate_iff c rr).1 h

/-- Strict strengthening of the release gate. -/
theorem boundRelease_core (c : BoundCheckers) (g : BoundReleaseRequest → Bool)
    (hg : BoundReleaseSound c g) (rr : BoundReleaseRequest) (h : g rr = true) :
    releaseGate c.base rr.core = true :=
  (releaseGate_iff c.base rr.core).2 (hg rr h).release

/-- CI gate selection (I-05) over the bound gates. -/
def boundCiDecision (c : BoundCheckers) (sel : GateSelection) (rr : BoundReleaseRequest) : Bool :=
  match sel with
  | .proof => boundGate c rr.proof
  | .release => boundReleaseGate c rr

theorem boundCiDecision_sound (c : BoundCheckers) (sel : GateSelection)
    (rr : BoundReleaseRequest) (h : boundCiDecision c sel rr = true) :
    (sel = .proof → BoundGateValid c rr.proof) ∧ (sel = .release → BoundReleaseValid c rr) := by
  cases sel with
  | proof => exact And.intro (fun _ => (boundGate_iff c _).1 h) (fun h' => nomatch h')
  | release => exact And.intro (fun h' => nomatch h') (fun _ => (boundReleaseGate_iff c _).1 h)

/-! ## G-10: existing requirements inherited by a delta / equivalence release -/

/-- Approved assumptions of `p` without a passing, relevant check on the release snapshot. -/
def unconfirmed (c : Checkers) (rr : ReleaseRequest) (p : PropSpec) : AssumptionSet :=
  (rr.proof.spec.approvedFor p).filter fun a =>
    !confirmedBy rr.checks (checkRel c rr a) (checkPass c a)

/-- Coverage gaps of `p` for the request's baseline and preservation statement; a missing
baseline or statement counts as "no baseline proof". -/
def inheritGaps (c : Checkers) (rr : ReleaseRequest) (p : PropSpec) : List CoverageGap :=
  match rr.proof.impl.baseline, rr.proof.spec.preservationStatement with
  | some b, some st => coverageGaps c rr.proof b st p
  | _, _ => [.noBaselineProof]

/-- `p` is an active requirement of the head requirement version. -/
def activeRequirement (c : Checkers) (rr : ReleaseRequest) (p : PropSpec) : Bool :=
  match c.reqStore rr.proof.spec.reqCommit rr.proof.spec.target with
  | some head => head.entries.contains p
  | none => false

/-- G-10: an existing requirement may be reported as inherited only in delta / equivalence
mode, if it is active, has no coverage gap, and **its own** approved assumptions are
confirmed on the release snapshot. -/
def inheritedOk (c : Checkers) (rr : ReleaseRequest) (p : PropSpec) : Bool :=
  rr.proof.spec.mode != .full && activeRequirement c rr p && (inheritGaps c rr p).isEmpty &&
    (unconfirmed c rr p).isEmpty

inductive InheritStatus where
  | inherited
  /-- Not inheritable: coverage gaps and unconfirmed assumptions (both may be empty when the
  mode is full or the requirement is not active). -/
  | notInheritable (gaps : List CoverageGap) (unconfirmed : AssumptionSet)
  deriving DecidableEq, Repr

def inheritStatus (c : Checkers) (rr : ReleaseRequest) (p : PropSpec) : InheritStatus :=
  if inheritedOk c rr p then .inherited
  else .notInheritable (inheritGaps c rr p) (unconfirmed c rr p)

theorem inheritStatus_inherited_iff (c : Checkers) (rr : ReleaseRequest) (p : PropSpec) :
    inheritStatus c rr p = .inherited ↔ inheritedOk c rr p = true := by
  unfold inheritStatus
  cases inheritedOk c rr p <;> simp

/-- Report of every active requirement outside the required set (the existing
requirements of a delta / equivalence release). -/
def inheritanceReport (c : Checkers) (rr : ReleaseRequest) :
    List (PropSpec × InheritStatus) :=
  match c.reqStore rr.proof.spec.reqCommit rr.proof.spec.target with
  | some head =>
    (head.entries.filter fun p => !rr.proof.spec.propositions.contains p).map fun p =>
      (p, inheritStatus c rr p)
  | none => []

/-- G-10: no existing requirement is left out of the report. -/
theorem inheritanceReport_complete (c : Checkers) (rr : ReleaseRequest)
    (head : Repository.ReqVersion)
    (hh : c.reqStore rr.proof.spec.reqCommit rr.proof.spec.target = some head) (p : PropSpec)
    (hp : p ∈ head.entries) (hout : p ∉ rr.proof.spec.propositions) :
    (p, inheritStatus c rr p) ∈ inheritanceReport c rr := by
  simp only [inheritanceReport, hh, List.mem_map, List.mem_filter]
  exact ⟨p, ⟨hp, by simpa using hout⟩, rfl⟩

/-- G-10: a requirement reported as inherited holds for the new version (its generated
goal under its own approved assumptions), **and** each of those assumptions holds on the
release snapshot (in the release context if context dependent). -/
theorem inherited_sound (σ : Interp) (c : Checkers) (hc : CheckersSound σ c)
    (g : ReleaseRequest → Bool) (hg : ReleaseSound c g) (rr : ReleaseRequest) (h : g rr = true)
    (p : PropSpec) (hs : inheritStatus c rr p = .inherited) :
    (genGoal rr.proof.spec rr.proof.impl.version p (rr.proof.spec.approvedFor p)).denote σ.E ∧
    (∀ a ∈ rr.proof.spec.approvedFor p, ∃ ctx, σ.holdsOn rr.snapshot a ctx ∧
      (ctxDep c a = true → ctx = rr.context)) := by
  have hok := (inheritStatus_inherited_iff c rr p).1 hs
  simp only [inheritedOk, Bool.and_eq_true, bne_iff_ne, ne_eq, List.isEmpty_iff] at hok
  obtain ⟨⟨⟨hm, _⟩, hgap⟩, hun⟩ := hok
  have hgate : gate c rr.proof = true := gate_complete c rr.proof (hg rr h).proofGate
  refine ⟨?_, fun a ha => ?_⟩
  · unfold inheritGaps at hgap
    cases hb : rr.proof.impl.baseline with
    | none => simp [hb] at hgap
    | some b =>
      cases hst : rr.proof.spec.preservationStatement with
      | none => simp [hb, hst] at hgap
      | some st =>
        simp only [hb, hst] at hgap
        exact coverage_transfer σ c hc (gate c) (gate_isSound c) rr.proof hgate hm b st hb hst p hgap
  · have hconf : confirmedBy rr.checks (checkRel c rr a) (checkPass c a) = true := by
      have hnot : a ∉ unconfirmed c rr p := by rw [hun]; exact List.not_mem_nil
      simp only [unconfirmed, List.mem_filter, Bool.not_eq_true', not_and,
        Bool.not_eq_false] at hnot
      exact hnot ha
    obtain ⟨⟨k, _, hrel, hok'⟩, _⟩ := (confirmedBy_iff _ _ _).1 hconf
    simp only [checkRel, checkPass, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true,
      Bool.not_eq_true'] at hrel hok'
    obtain ⟨⟨_, hks⟩, hctx⟩ := hrel
    refine ⟨k.context, ?_, fun hd => ?_⟩
    · rw [← hks]
      exact hc.dataPass _ _ _ _ hok'
    · rcases hctx with h1 | h1
      · rw [hd] at h1
        cases h1
      · exact h1

/-- G-10: an existing requirement with an unconfirmed own assumption is reported as not
inheritable, whatever its coverage. -/
theorem unconfirmed_not_inherited (c : Checkers) (rr : ReleaseRequest) (p : PropSpec)
    (a : String × Digest) (ha : a ∈ rr.proof.spec.approvedFor p)
    (hno : confirmedBy rr.checks (checkRel c rr a) (checkPass c a) = false) :
    inheritStatus c rr p ≠ .inherited := by
  intro hs
  have hok := (inheritStatus_inherited_iff c rr p).1 hs
  simp only [inheritedOk, Bool.and_eq_true, List.isEmpty_iff] at hok
  have hmem : a ∈ unconfirmed c rr p := by
    simp only [unconfirmed, List.mem_filter, Bool.not_eq_true']
    exact ⟨ha, hno⟩
  rw [hok.2] at hmem
  cases hmem

/-- G-10: full verification inherits nothing (every active requirement is required). -/
theorem full_inherits_nothing (c : Checkers) (rr : ReleaseRequest) (p : PropSpec)
    (hm : rr.proof.spec.mode = .full) : inheritStatus c rr p ≠ .inherited := by
  intro hs
  have hok := (inheritStatus_inherited_iff c rr p).1 hs
  simp [inheritedOk, hm] at hok

/-! ## G-5: test replacement derived from the gate inputs -/

/-- An existing test proposed for omission. -/
structure TestSpec where
  name : String
  /-- Id of the approved requirement claimed to imply the test. -/
  requirement : String
  /-- Digest of the test property definition. -/
  property : Digest
  /-- The test also fails when the run fails (then the success guarantee is needed too). -/
  failsOnError : Bool
  deriving DecidableEq, Repr

def coversPost (c : BoundCheckers) (rr : BoundReleaseRequest) (t : TestSpec) (p : PropSpec) : Bool :=
  p.id == t.requirement && p.kind == .post &&
    c.impliesTest (rr.proof.spec.approvedFor p) p.statement t.property

def coversSuccess (t : TestSpec) (q : PropSpec) : Bool :=
  q.id == t.requirement && q.kind == .success

/-- REQ-27: a test may be omitted only if the **release** gate passed (proof and confirmed
assumptions on the same snapshot), a required postcondition is certified to imply the test
property, and — for tests that fail on run errors — the success obligation of the same
requirement is required as well. A separate decision from the proof gate. -/
def testReplaceable (c : BoundCheckers) (rr : BoundReleaseRequest) (t : TestSpec) : Bool :=
  boundReleaseGate c rr && rr.proof.spec.propositions.any (coversPost c rr t) &&
    (!t.failsOnError || rr.proof.spec.propositions.any (coversSuccess t))

/-- REQ-27: the proof gate alone never replaces a test. -/
theorem no_replacement_without_release (c : BoundCheckers) (rr : BoundReleaseRequest)
    (t : TestSpec) (h : boundReleaseGate c rr = false) : testReplaceable c rr t = false := by
  simp [testReplaceable, h]

/-- REQ-27: a test that fails on run errors is not replaced by a postcondition alone. -/
theorem no_replacement_without_success (c : BoundCheckers) (rr : BoundReleaseRequest)
    (t : TestSpec) (hf : t.failsOnError = true)
    (hno : ∀ q ∈ rr.proof.spec.propositions, coversSuccess t q = false) :
    testReplaceable c rr t = false := by
  cases hr : testReplaceable c rr t
  · rfl
  · simp only [testReplaceable, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      List.any_eq_true] at hr
    rcases hr.2 with h | ⟨q, hq, hcov⟩
    · rw [hf] at h
      cases h
    · rw [hno q hq] at hcov
      cases hcov

/-- G-5: soundness of the derived replacement decision. For the test property `T`:
every successful output of an admissible input satisfies `T`; if the test fails on run
errors, every outcome of an input admissible for both obligations passes the test; and
every approved assumption is confirmed on the release snapshot. -/
theorem testReplaceable_sound (σ : BoundInterp) (c : BoundCheckers)
    (hc : BoundCheckersSound σ c) (rr : BoundReleaseRequest) (t : TestSpec)
    (T : Database → Table → Prop) (hT : σ.test t.property = some T)
    (h : testReplaceable c rr t = true) :
    ∃ p ∈ rr.proof.spec.propositions, p.id = t.requirement ∧ ∃ sem,
      versionSem σ.base.E rr.proof.impl.version rr.proof.spec.target = some sem ∧
      (∀ db tb, asDenote σ.base.E (rr.proof.spec.approvedFor p) db → sem db (.success tb) → T db tb) ∧
      (t.failsOnError = true → ∃ q ∈ rr.proof.spec.propositions, q.id = t.requirement ∧
        ∀ db, asDenote σ.base.E (rr.proof.spec.approvedFor p) db →
          asDenote σ.base.E (rr.proof.spec.approvedFor q) db → ∀ o, sem db o → TestPasses T db o) ∧
      (∀ a ∈ rr.proof.spec.allAssumptions, ∃ ctx, σ.base.holdsOn rr.snapshot a ctx) := by
  simp only [testReplaceable, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    List.any_eq_true] at h
  obtain ⟨⟨hrel, p, hp, hcov⟩, hsucc⟩ := h
  simp only [coversPost, Bool.and_eq_true, beq_iff_eq] at hcov
  obtain ⟨⟨hid, hkind⟩, himp⟩ := hcov
  have hrv := (boundReleaseGate_iff c rr).1 hrel
  obtain ⟨hden, hhold, _⟩ := releaseGate_semantic_sound σ.base c.base hc.base (releaseGate c.base)
    (fun x hx => (releaseGate_iff c.base x).1 hx) rr.core ((releaseGate_iff c.base rr.core).2 hrv.release)
  have hgv := hrv.release.proofGate
  have hpd := hden p hp
  simp only [Goal.denote, genGoal, hkind, ObligationKind.goalKind] at hpd
  obtain ⟨rd, sem, hrd, _, hsem, hpc⟩ := hpd
  have hTimp := hc.impliesTest _ _ _ himp rd T hrd hT
  refine ⟨p, hp, hid, sem, hsem, fun db tb hadm hrun => hTimp db tb hadm (hpc db tb hadm hrun), ?_,
    fun a ha => let ⟨ctx, hctx, _⟩ := hhold a ha; ⟨ctx, hctx⟩⟩
  intro hf
  rcases hsucc with hs | ⟨q, hq, hcq⟩
  · rw [hf] at hs
    cases hs
  · simp only [coversSuccess, Bool.and_eq_true, beq_iff_eq] at hcq
    obtain ⟨hqid, hqk⟩ := hcq
    have hqd := hden q hq
    simp only [Goal.denote, genGoal, hqk, ObligationKind.goalKind] at hqd
    obtain ⟨rd', sem', _, _, hsem', hts⟩ := hqd
    have hss : sem' = sem := Option.some.inj (hsem'.symm.trans hsem)
    subst hss
    refine ⟨q, hq, hqid, fun db hap haq => ?_⟩
    exact replacement_sound_total
      (c := ⟨fun i => asDenote σ.base.E (rr.proof.spec.approvedFor p) i ∧
        asDenote σ.base.E (rr.proof.spec.approvedFor q) i, rd.post, false⟩)
      (fun i s ha hr => hpc i s ha.1 hr) (fun i ha => hts i ha.2)
      (fun i s ha hpost => hTimp i s ha.1 hpost) db ⟨hap, haq⟩

end Flowtract
