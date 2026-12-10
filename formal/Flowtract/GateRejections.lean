import Flowtract.Gate

/-!
# Flowtract.GateRejections — what the gates reject, as general theorems
(REQ-06, REQ-10, REQ-14, REQ-15, REQ-24, REQ-35, REQ-44, D07)

Consequences of `GateValid` / `ReleaseValid`, stated for **every** sound gate
(`GateSound` / `ReleaseSound`), not only for the reference gate. Together with the
rejection theorems in `Flowtract.Gate` they replace example-based regression tests.

Sections: examples; provenance of evidence; version and
requirement set; preservation; release.
-/

namespace Flowtract

/-! ## Examples (REQ-01)

Examples are checked, and the result is reported apart from the proof. -/

/-- **The proof gate does not depend on the examples**: with other examples, or none,
the same request is decided the same way. A mismatching example is reported
(`Review.statusOf`) and changes nothing about what is proved. -/
theorem gate_ignores_examples (c : Checkers) (r : Request) (x : List Authoring.Example) :
    gate c { r with examples := x } = gate c r := rfl

/-- An example that the checker does not accept makes the check of the examples fail. -/
theorem failed_example_reported (c : Checkers) (r : Request) (e : Authoring.Example)
    (he : e ∈ r.examples) (hn : ¬ ExampleOk c r.spec e) : examplesOk c r ≠ true :=
  fun h => hn (((examplesOk_iff c r).1 h).1 e he)

/-- Examples that are not the stored ones of the requirement revision make the check of
the examples fail: an example cannot be left out or exchanged unnoticed. -/
theorem examples_not_stored_reported (c : Checkers) (r : Request)
    (hne : c.exampleStore r.spec.reqRevision r.spec.target ≠ some r.examples) :
    examplesOk c r ≠ true :=
  fun h => hne ((examplesOk_iff c r).1 h).2

/-- When the check of the examples passes, every example is what it claims to be, for
the statement and the stated assumptions of its proposition. -/
theorem checked_examples_sound (σ : Interp) (c : Checkers) (hc : CheckersSound σ c)
    (r : Request) (h : examplesOk c r = true) (e : Authoring.Example) (he : e ∈ r.examples) :
    ∃ p ∈ r.spec.propositions, p.key = e.proposition ∧
      Authoring.ExampleDenote σ.E (r.spec.statedFor p) p.statement e.kind e.data :=
  exampleOk_sound σ c hc r.spec e (((examplesOk_iff c r).1 h).1 e he)

/-! ## Provenance of evidence (REQ-14, REQ-15, REQ-44) -/

/-- A request carrying current-version evidence produced with other tool versions is
rejected (not silently ignored). -/
theorem stale_tools_rejected (c : Checkers) (g : Request → Bool) (hg : GateSound c g)
    (r : Request) (e : ProofEvidence) (he : e ∈ r.evidence)
    (h : e.binding.toolVersions ≠ r.impl.toolVersions) : g r ≠ true := by
  intro hp
  have := (hg r hp).bindings.1 e he
  exact h (by rw [this]; rfl)

/-- A request carrying current-version evidence produced against another requirement
revision is rejected. -/
theorem stale_reqRevision_rejected (c : Checkers) (g : Request → Bool) (hg : GateSound c g)
    (r : Request) (e : ProofEvidence) (he : e ∈ r.evidence)
    (h : e.binding.reqRevision ≠ r.spec.reqRevision) : g r ≠ true := by
  intro hp
  have := (hg r hp).bindings.1 e he
  exact h (by rw [this]; rfl)

/-- Preservation evidence is produced for the current run, like current-version evidence. -/
theorem stale_preservation_rejected (c : Checkers) (g : Request → Bool) (hg : GateSound c g)
    (r : Request) (e : PreservationEvidence) (he : e ∈ r.preservation)
    (h : e.binding ≠ genBinding r.spec r.impl) : g r ≠ true :=
  fun hp => h ((hg r hp).bindings.2.1 e he)

/-- Baseline evidence produced when the baseline was verified — against the baseline
requirement revision, with whatever tools were current then — has an acceptable provenance. -/
theorem baseline_binding_of_baseline_revision (s : SpecIdentity) (b : EvidenceBinding)
    (h : s.baseReqRevision = some b.reqRevision) : baselineBindingOk s b = true := by
  simp [baselineBindingOk, h]

/-- Baseline evidence from an unrelated requirement revision is rejected. -/
theorem foreign_baseline_evidence_rejected (c : Checkers) (g : Request → Bool)
    (hg : GateSound c g) (r : Request) (e : ProofEvidence) (he : e ∈ r.baselineEvidence)
    (h1 : e.binding.reqRevision ≠ r.spec.reqRevision)
    (h2 : r.spec.baseReqRevision ≠ some e.binding.reqRevision) : g r ≠ true := by
  intro hp
  rcases (hg r hp).bindings.2.2 e he with h | h
  · exact h1 h
  · exact h2 h

/-- For every required proposition some evidence declares exactly the generated goal
**and** carries the provenance of this run: the prover chooses neither. -/
theorem proved_evidence_bound (c : Checkers) (g : Request → Bool) (hg : GateSound c g)
    (r : Request) (h : g r = true) (p : PropSpec) (hp : p ∈ r.spec.propositions) :
    ∃ e ∈ r.evidence, e.binding = genBinding r.spec r.impl ∧
      ∃ used, e.goal = genGoal r.spec r.impl.version p used ∧
        ∀ x ∈ used, x ∈ r.spec.statedFor p := by
  have hv := hg r h
  obtain ⟨⟨e, he, _, hpr⟩, _⟩ := hv.obligations p hp
  obtain ⟨used, hgoal, hsub⟩ := proved_goal_generated c hpr
  exact ⟨e, he, hv.bindings.1 e he, used, hgoal, hsub⟩

/-- Rewriting only the provenance of evidence cannot make the gate accept an unproved
obligation: whatever the bindings say, acceptance implies that some evidence item passes
the proof check for the generated goal. (Soundness never rests on the recorded binding;
`verdict_ignores_binding`.) -/
theorem rebinding_cannot_forge (c : Checkers) (g : Request → Bool) (hg : GateSound c g)
    (r : Request) (h : g r = true) (p : PropSpec) (hp : p ∈ r.spec.propositions) :
    ∃ e ∈ r.evidence, ∀ b : EvidenceBinding,
      evidenceVerdict c r.spec r.impl.version p { e with binding := b } = .proved := by
  obtain ⟨⟨e, he, _, hpr⟩, _⟩ := (hg r h).obligations p hp
  exact ⟨e, he, fun b => (verdict_ignores_binding c _ _ p e b).trans hpr⟩

/-! ## Version and requirement set -/

/-- REQ-06: a compiled artifact whose graph cannot be read is rejected. -/
theorem missing_graph_rejected (c : Checkers) (g : Request → Bool) (hg : GateSound c g)
    (r : Request) (hn : c.graph r.impl.compiledArtifact = none) : g r ≠ true := by
  intro hp
  obtain ⟨gr, _, hgr, _⟩ := (hg r hp).version
  simp only [ImplIdentity.version] at hgr
  rw [hn] at hgr
  cases hgr

/-- REQ-06 / REQ-35: a closure identity that the compiled graph does not yield for the
given order is rejected. -/
theorem closure_mismatch_rejected (c : Checkers) (g : Request → Bool) (hg : GateSound c g)
    (r : Request)
    (hmis : ∀ gr, c.graph r.impl.compiledArtifact = some gr →
      Dependency.closureIdentity gr r.closureOrder ≠ some r.impl.closure) : g r ≠ true := by
  intro hp
  obtain ⟨gr, _, hgr, _, _, hid, _⟩ := (hg r hp).version
  exact hmis gr hgr hid

/-- REQ-24: in full mode an active requirement of the repository that is left out of the
required set is rejected. -/
theorem exclusion_rejected (c : Checkers) (g : Request → Bool) (hg : GateSound c g)
    (r : Request) (hm : r.spec.mode = .full) (head : Repository.ReqVersion)
    (hh : c.reqStore r.spec.reqRevision r.spec.target = some head) (e : PropSpec)
    (he : e ∈ head.entries) (hout : e ∉ r.spec.propositions) : g r ≠ true := by
  intro hp
  obtain ⟨head', hh', hin⟩ := gate_full_complete c g hg r hp hm
  rw [hh] at hh'
  cases hh'
  exact hout (hin e he)

/-- REQ-35: delta / equivalence verification without a stated preservation statement
is rejected. -/
theorem missing_preservation_statement_rejected (c : Checkers) (g : Request → Bool)
    (hg : GateSound c g) (r : Request) (hm : r.spec.mode ≠ .full)
    (hs : r.spec.preservationStatement = none) : g r ≠ true := by
  intro hp
  obtain ⟨_, _, _, st, _, _, _, hst, _⟩ := (hg r hp).preservation hm
  rw [hs] at hst
  cases hst

/-- REQ-35 / RV-08: preservation evidence that is refuted, or whose assumptions are shown
contradictory, blocks the gate (for the identified baseline, scope and statement). -/
theorem invalid_preservation_rejected (c : Checkers) (g : Request → Bool) (hg : GateSound c g)
    (r : Request) (hm : r.spec.mode ≠ .full) (b : VersionIdentity) (sc st : Digest)
    (hb : r.impl.baseline = some b) (hs : r.spec.observationScope = some sc)
    (hst : r.spec.preservationStatement = some st) (pe : PreservationEvidence)
    (hpe : pe ∈ r.preservation)
    (hbad : presVerdict c r.spec r.impl.version b sc st pe = .invalidAssumptions ∨
      presVerdict c r.spec r.impl.version b sc st pe = .refuted) : g r ≠ true := by
  intro hp
  obtain ⟨_, b', sc', st', _, hb', hs', hst', _, _, _, _, _, hall⟩ := (hg r hp).preservation hm
  rw [hb] at hb'
  rw [hs] at hs'
  rw [hst] at hst'
  cases hb'
  cases hs'
  cases hst'
  have := hall pe hpe rfl
  rcases hbad with h | h
  · exact this.2 h
  · exact this.1 h

/-- REQ-15: if every evidence item for a required proposition declares a goal about another
implementation version, the gate rejects (stale evidence is never accepted). -/
theorem stale_rejected (c : Checkers) (g : Request → Bool) (hg : GateSound c g) (r : Request)
    (p : PropSpec) (hp : p ∈ r.spec.propositions)
    (hstale : ∀ e ∈ r.evidence, e.goal.impl ≠ r.impl.version) : g r ≠ true := by
  intro hg'
  obtain ⟨⟨e, he, _, hpr⟩, _⟩ := (hg r hg').obligations p hp
  obtain ⟨used, hgoal, _⟩ := proved_goal_generated c hpr
  exact hstale e he (by rw [hgoal]; rfl)

/-- N-20: in delta / equivalence mode a request without a stated assumption certified
to imply conformance to the current catalog is rejected. -/
theorem missing_conformance_rejected (c : Checkers) (g : Request → Bool) (hg : GateSound c g)
    (r : Request) (hm : r.spec.mode ≠ .full)
    (hno : ∀ a ∈ r.spec.preservationAssumptions,
      c.conformance a r.impl.compiledArtifact = false) : g r ≠ true := by
  intro hp
  obtain ⟨_, _, ⟨a, ha, hca⟩, _⟩ := (hg r hp).conformance hm
  rw [hno a ha] at hca
  cases hca

/-! ## Release -/

/-- REQ-10: a preservation assumption without any relevant check record (same assumption,
same snapshot, and same context if it is context dependent) blocks release. -/
theorem preservation_assumption_unchecked_rejected (c : Checkers) (g : ReleaseRequest → Bool)
    (hg : ReleaseSound c g) (rr : ReleaseRequest) (a : String × Digest)
    (ha : a ∈ rr.proof.spec.preservationAssumptions)
    (hnone : ∀ k ∈ rr.checks, checkRel c rr a k = false) : g rr ≠ true := by
  intro h
  have hall : a ∈ rr.proof.spec.allAssumptions := by
    simp only [SpecIdentity.allAssumptions, List.mem_append]
    exact Or.inr ha
  obtain ⟨⟨k, hk, hrel, _⟩, _⟩ := (hg rr h).confirmed a hall
  rw [hnone k hk] at hrel
  cases hrel

end Flowtract
