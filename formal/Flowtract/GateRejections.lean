import Flowtract.Gate

/-!
# Flowtract.GateRejections — what the gates reject, as general theorems
(REQ-04, REQ-06, REQ-10, REQ-14, REQ-15, REQ-24, REQ-29, REQ-35, REQ-44, D07)

Consequences of `GateValid` / `ReleaseValid`, stated for **every** sound gate
(`GateSound` / `ReleaseSound`), not only for the reference gate. Together with the
rejection theorems in `Flowtract.Gate` they replace example-based regression tests.

Sections: approval and the formalization record; provenance of evidence; version and
requirement set; preservation; release.
-/

namespace Flowtract

/-! ## Approval and the formalization record (REQ-01, REQ-02, REQ-04, REQ-29, D07) -/

/-- Altering the specification or the formalization record after approval (so that the
subject digest is no longer the approved one) is rejected. -/
theorem altered_subject_rejected (c : Checkers) (g : Request → Bool) (hg : GateSound c g)
    (r : Request) (hne : (lifecycleState r).approved ≠ some (c.subject r.spec r.record)) :
    g r ≠ true :=
  fun hp => hne (hg r hp).approved.2

/-- The approved content is the current content of the requirement artifact. -/
theorem approved_is_current (c : Checkers) (g : Request → Bool) (hg : GateSound c g)
    (r : Request) (h : g r = true) :
    (lifecycleState r).approved = some (lifecycleState r).content := by
  obtain ⟨h1, h2⟩ := (hg r h).approved
  rw [h1, h2]

/-- An edit after the last approval (to content other than the approved one) invalidates
the approval. -/
theorem edited_after_approval_rejected (c : Checkers) (g : Request → Bool)
    (hg : GateSound c g) (r : Request) (es : List Lifecycle.Event) (p : Lifecycle.Principal)
    (d : Digest) (hh : r.history = es ++ [.edit p d])
    (hne : (Lifecycle.run ⟨r.initialContent, none, none⟩ es).approved ≠ some d) : g r ≠ true := by
  intro hp
  have hcur := approved_is_current c g hg r hp
  simp only [lifecycleState, hh, Lifecycle.run, List.foldl_append, List.foldl_cons, List.foldl_nil,
    Lifecycle.step] at hcur
  exact hne hcur

/-- One approved digest authorizes exactly one pair of specification and formalization
record, barring a collision of the subject digest between the two pairs (`hcol`;
collision resistance is an external obligation, Q-08). -/
theorem approval_binds_subject (c : Checkers) (g : Request → Bool) (hg : GateSound c g)
    (r r' : Request) (h : g r = true) (h' : g r' = true)
    (hsame : (lifecycleState r').approved = (lifecycleState r).approved)
    (hcol : c.subject r'.spec r'.record = c.subject r.spec r.record →
      r'.spec = r.spec ∧ r'.record = r.record) :
    r'.spec = r.spec ∧ r'.record = r.record := by
  have h1 := (hg r h).approved.2
  have h2 := (hg r' h').approved.2
  rw [hsame, h1] at h2
  exact hcol (Option.some.inj h2).symm

/-- **A change after approval makes the approval lapse.** If a request passes and a second
request presents the same approval history with a different specification or a different
formalization record — another link, exclusion, example, clause wording, or question
decision — the second one is rejected (barring a digest collision, `hcol`). -/
theorem changed_after_approval_rejected (c : Checkers) (g : Request → Bool) (hg : GateSound c g)
    (r r' : Request) (h : g r = true) (hinit : r'.initialContent = r.initialContent)
    (hhist : r'.history = r.history) (hne : r'.spec ≠ r.spec ∨ r'.record ≠ r.record)
    (hcol : c.subject r'.spec r'.record = c.subject r.spec r.record →
      r'.spec = r.spec ∧ r'.record = r.record) : g r' ≠ true := by
  intro h'
  have hsame : (lifecycleState r').approved = (lifecycleState r).approved := by
    simp [lifecycleState, hinit, hhist]
  obtain ⟨hs, hr⟩ := approval_binds_subject c g hg r r' h h' hsame hcol
  rcases hne with hne | hne
  · exact hne hs
  · exact hne hr

/-- A formalization record that is not the stored one of the requirement revision is
rejected. -/
theorem record_not_stored_rejected (c : Checkers) (g : Request → Bool) (hg : GateSound c g)
    (r : Request) (hne : c.recordStore r.spec.reqRevision r.spec.target ≠ some r.record) :
    g r ≠ true :=
  fun hp => hne (hg r hp).record.2

/-- A request passes only with an accepted formalization record: no blocker remains. -/
theorem gate_record_accepted (c : Checkers) (g : Request → Bool) (hg : GateSound c g)
    (r : Request) (h : g r = true) : recordBlockers c r = [] :=
  (Authoring.blockers_eq_nil_iff _ _ _ _).2 (hg r h).record.1

/-- REQ-01: a clause of the source text that is neither formalized nor explicitly excluded
is rejected. -/
theorem uncovered_clause_rejected (c : Checkers) (g : Request → Bool) (hg : GateSound c g)
    (r : Request) (cl : Authoring.Clause) (hc : cl ∈ r.record.clauses)
    (hl : ¬ r.record.Linked cl.id) (hx : ¬ r.record.Excluded cl.id) : g r ≠ true :=
  fun hp => ((hg r hp).record.1.covered cl hc).elim hl hx

/-- REQ-01: a request whose clauses do not make up the whole source text is rejected:
text of the requirement cannot be dropped in the division into clauses. -/
theorem source_text_lost_rejected (c : Checkers) (g : Request → Bool) (hg : GateSound c g)
    (r : Request) (hne : Authoring.concat r.record.clauses ≠ r.record.source) : g r ≠ true :=
  fun hp => hne (hg r hp).record.1.sourceCovered

/-- REQ-01: a required proposition that no clause of the source text is linked to is
rejected. -/
theorem unsourced_proposition_rejected (c : Checkers) (g : Request → Bool) (hg : GateSound c g)
    (r : Request) (p : PropSpec) (hp : p ∈ r.spec.propositions)
    (hn : ¬ r.record.Sourced (.proposition p.key)) : g r ≠ true :=
  fun h => hn ((hg r h).record.1.propositions p hp)

/-- REQ-01: an approved assumption that no clause of the source text is linked to — a
hidden assumption — is rejected. -/
theorem unsourced_assumption_rejected (c : Checkers) (g : Request → Bool) (hg : GateSound c g)
    (r : Request) (a : String × Digest) (ha : a ∈ r.spec.allAssumptions)
    (hn : ¬ r.record.Sourced (.assumption a)) : g r ≠ true :=
  fun h => hn ((hg r h).record.1.assumptions a ha)

/-- REQ-02: a request with an undecided question is rejected. -/
theorem open_question_rejected (c : Checkers) (g : Request → Bool) (hg : GateSound c g)
    (r : Request) (q : Authoring.Question) (hq : q ∈ r.record.questions)
    (ho : q.status.closed = false) : g r ≠ true := by
  intro h
  rw [(hg r h).record.1.questionsClosed q hq] at ho
  cases ho

/-- REQ-02: a question that no human decided or withdrew is rejected, whatever an AI or
a tool recorded for it. -/
theorem question_without_human_decision_rejected (c : Checkers) (g : Request → Bool)
    (hg : GateSound c g) (r : Request) (q : Authoring.Question) (hq : q ∈ r.record.questions)
    (hn : ∀ e ∈ q.log, ¬ Authoring.IsHumanDecision e) : g r ≠ true := by
  intro h
  obtain ⟨e, he, hd⟩ := (hg r h).record.1.question_human q hq
  exact hn e he hd

/-- REQ-01: an example that the checker does not accept is rejected. -/
theorem failed_example_rejected (c : Checkers) (g : Request → Bool) (hg : GateSound c g)
    (r : Request) (e : Authoring.Example) (he : e ∈ r.record.examples)
    (hn : ¬ ExampleOk c r.spec e) : g r ≠ true :=
  fun h => hn ((hg r h).record.1.examples e he)

/-- REQ-01: when the gate passes, every example of the record is what it claims to be,
for the statement and the approved assumptions of its proposition. -/
theorem gate_examples_sound (σ : Interp) (c : Checkers) (hc : CheckersSound σ c)
    (g : Request → Bool) (hg : GateSound c g) (r : Request) (h : g r = true)
    (e : Authoring.Example) (he : e ∈ r.record.examples) :
    ∃ p ∈ r.spec.propositions, p.key = e.proposition ∧
      Authoring.ExampleDenote σ.E (r.spec.approvedFor p) p.statement e.kind e.data :=
  exampleOk_sound σ c hc r.spec e ((hg r h).record.1.examples e he)

/-- The verdict the gate run records in the lifecycle of the requirement artifact. -/
def gateRecord (c : Checkers) (r : Request) : Lifecycle.Event :=
  .record (c.subject r.spec r.record) (if gate c r then .proved else .unknown)

/-- `Lifecycle.Accepted` after recording the gate run means the gate passed: acceptance
is never reached by a failing run. -/
theorem accepted_requires_gate (c : Checkers) (r : Request)
    (h : Lifecycle.Accepted (Lifecycle.step (lifecycleState r) (gateRecord c r))) :
    gate c r = true := by
  obtain ⟨_, he⟩ := h
  simp only [Lifecycle.step, gateRecord, Option.some.injEq, Prod.mk.injEq] at he
  cases hb : gate c r
  · rw [hb] at he
    simp at he
  · rfl

/-- Conversely a passing gate run makes the artifact `Accepted`. -/
theorem gate_accepted (c : Checkers) (r : Request) (h : gate c r = true) :
    Lifecycle.Accepted (Lifecycle.step (lifecycleState r) (gateRecord c r)) := by
  obtain ⟨h1, h2⟩ := (gate_sound c r h).approved
  unfold Lifecycle.Accepted gateRecord
  simp [Lifecycle.step, h1, h2, h]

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
        ∀ x ∈ used, x ∈ r.spec.approvedFor p := by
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

/-- REQ-35: delta / equivalence verification without an approved preservation statement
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

/-- N-20: in delta / equivalence mode a request without an approved assumption certified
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
