import Flowtract.Gate

/-!
# Flowtract.GateRejections — general rejection theorems restored from v0.5 (F1 / G-9)
(REQ-04, REQ-06, REQ-10, REQ-15, REQ-24, REQ-35)

The v0.6 revision of `Flowtract.Gate` kept the conditions (`gate_iff`, `releaseGate_iff`)
but dropped eight general rejection theorems of v0.5 (source commit `145e4b55`). They are
restored here **for the current definitions** and, as in v0.5, for *every* sound gate
(`GateSound` / `ReleaseSound`), not only for the reference gate.

| v0.5 theorem | here | difference of the statement |
|---|---|---|
| `altered_spec_rejected` | same name | none |
| `closure_mismatch_rejected` | same name | none (`r.impl.version` exposes the same fields) |
| `missing_graph_rejected` | same name | none |
| `exclusion_rejected` | same name | none |
| `missing_preservation_statement_rejected` | same name | none |
| `invalid_preservation_rejected` | same name | the baseline is a full `VersionIdentity` (RV-13) and every preservation evidence is relevant (no `presMatch`: the declared goal is compared with the generated one, RV-12); also covers `refuted` |
| `preservation_assumption_unchecked_rejected` | same name | `checkRel` takes the checkers (context dependence, N-16) |
| `stale_rejected` | same name | evidence carries its declared goal instead of an `impl` field (RV-12): evidence whose declared goal is about another version is stale |

Nothing in `Flowtract.Gate` is changed; these are consequences of `GateValid` /
`ReleaseValid`.
-/

namespace Flowtract

/-- REQ-04: an approval of a different specification (any field altered after approval)
is rejected. -/
theorem altered_spec_rejected (c : Checkers) (g : Request → Bool) (hg : GateSound c g)
    (r : Request) (a : Approval) (ha : r.approval = some a) (hne : a.spec ≠ r.spec) :
    g r ≠ true := by
  intro hp
  obtain ⟨a', ha', hv⟩ := (hg r hp).approved
  rw [ha] at ha'
  cases ha'
  exact hne hv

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
    (hh : c.reqStore r.spec.reqCommit r.spec.target = some head) (e : PropSpec)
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
