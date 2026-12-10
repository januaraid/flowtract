import Flowtract.Report

/-!
# Flowtract.Bundle — identification of artifacts and shared proof evidence
(REQ-14, REQ-15, REQ-42, REQ-44)

**No version-control system is required.** Requirements, implementation and compiled
artifact are identified by opaque content identifiers (`SpecIdentity.reqRevision`,
`VersionIdentity.revision`, `compiledArtifact`, the closure with the digests of the
compiled SQL, the configuration digest). A Git commit id can serve as a revision
identifier; a digest of the stored files can as well. Requirements and project may live
in one directory tree or in two (`Cli.Invocation.requirementsRoot`): no identity contains
a location.

**What belongs together** is fixed by identities that already exist; nothing new is
introduced:

| artifact | identified by | bound to |
|---|---|---|
| requirement | `reqRevision`, target, approval subject (`Checkers.subject`) | — |
| implementation | `ImplIdentity`: revision, compiled artifact, closure, configuration, semantics and tool versions | — |
| compiled artifact | its digest; the closure lists the digest of every node's compiled SQL | implementation |
| proof | the declared `Goal` (target, version identity, statement, assumptions) and the `EvidenceBinding` (requirement revision, tool versions) | requirement and implementation |
| report | target, subject, requirement revision, implementation identity, and per proof its goal provenance and artifact (`report_identifies`) | all of the above |

**Sharing.** Proof evidence can be kept in any shared collection — a directory, a CI
cache. `select` takes from such a store the evidence that belongs to the present run. It
takes an item only if key, declared goal and provenance are *identical* to what the
present run generates (`select_sound`); evidence for another closure, another requirement
revision or other tools is never taken (`other_closure_not_selected`,
`other_revision_not_selected`, `other_tools_not_selected`). Selecting is not accepting:
the gate re-runs the checkers on every item it is given, whoever produced it.

Reuse of a proof for a version it was not produced for — because the change does not
affect it — is **not** permitted here: its safety is not established (handed to H1).
-/

namespace Flowtract.Bundle

open Flowtract

/-- A shared collection of proof evidence, from any number of people and runs. -/
abbrev Store := List ProofEvidence

/-- The assumptions an evidence item declares to use. -/
def usedBy (s : SpecIdentity) (p : PropSpec) (ev : ProofEvidence) : AssumptionSet :=
  match ev.artifact with
  | .proof _ used => used
  | _ => s.approvedFor p

/-- The goal the present run generates for the item, if it is evidence for `p`. -/
def expectedGoal (s : SpecIdentity) (i : ImplIdentity) (p : PropSpec) (ev : ProofEvidence) :
    Goal :=
  genGoal s i.version p (usedBy s p ev)

/-- The item is evidence of the present run for one of its propositions. -/
def belongs (s : SpecIdentity) (i : ImplIdentity) (ev : ProofEvidence) : Bool :=
  s.propositions.any fun p => reusable ev p.key (expectedGoal s i p ev) (genBinding s i)

/-- The evidence of a store that belongs to the present run. -/
def select (s : SpecIdentity) (i : ImplIdentity) (store : Store) : List ProofEvidence :=
  store.filter (belongs s i)

/-- **Only exact matches are taken**: a selected item is evidence for a proposition of
the specification, declares exactly the goal the present run generates for it, and was
produced against the present requirement revision with the present tools. -/
theorem select_sound (s : SpecIdentity) (i : ImplIdentity) (store : Store)
    (ev : ProofEvidence) (h : ev ∈ select s i store) :
    ev ∈ store ∧ ∃ p ∈ s.propositions, ev.key = p.key ∧ ev.goal = expectedGoal s i p ev ∧
      ev.binding = genBinding s i := by
  obtain ⟨hm, hb⟩ := List.mem_filter.1 h
  obtain ⟨p, hp, hr⟩ := List.any_eq_true.1 hb
  exact ⟨hm, p, hp, reusable_sound _ _ _ _ hr⟩

/-- Every matching item of the store is taken. -/
theorem select_complete (s : SpecIdentity) (i : ImplIdentity) (store : Store)
    (ev : ProofEvidence) (hm : ev ∈ store) (p : PropSpec) (hp : p ∈ s.propositions)
    (hk : ev.key = p.key) (hg : ev.goal = expectedGoal s i p ev)
    (hb : ev.binding = genBinding s i) : ev ∈ select s i store :=
  List.mem_filter.2 ⟨hm, List.any_eq_true.2 ⟨p, hp, by simp [reusable, hk, ← hg, hb]⟩⟩

/-- The selected evidence has the provenance the gate requires of the evidence of a
run. -/
theorem select_bindings (s : SpecIdentity) (i : ImplIdentity) (store : Store) :
    ∀ ev ∈ select s i store, ev.binding = genBinding s i := fun ev h =>
  let ⟨_, _, _, _, _, hb⟩ := select_sound s i store ev h
  hb

/-- Stores can be merged: selecting from two stores together is selecting from each. -/
theorem select_append (s : SpecIdentity) (i : ImplIdentity) (a b : Store) :
    select s i (a ++ b) = select s i a ++ select s i b := List.filter_append ..

/-- Evidence for another dependency closure — any change of a node's compiled SQL or of
the set of nodes — is never taken. -/
theorem other_closure_not_selected (s : SpecIdentity) (i : ImplIdentity) (store : Store)
    (ev : ProofEvidence) (h : ev.goal.impl.closure ≠ i.closure) : ev ∉ select s i store :=
  fun hm =>
    let ⟨_, _, _, _, hg, _⟩ := select_sound s i store ev hm
    h (by rw [hg]; rfl)

/-- Evidence for another compiled artifact, configuration or semantics version is never
taken. -/
theorem other_version_not_selected (s : SpecIdentity) (i : ImplIdentity) (store : Store)
    (ev : ProofEvidence) (h : ev.goal.impl ≠ i.version) : ev ∉ select s i store :=
  fun hm =>
    let ⟨_, _, _, _, hg, _⟩ := select_sound s i store ev hm
    h (by rw [hg]; rfl)

/-- Evidence produced against another requirement revision is never taken. -/
theorem other_revision_not_selected (s : SpecIdentity) (i : ImplIdentity) (store : Store)
    (ev : ProofEvidence) (h : ev.binding.reqRevision ≠ s.reqRevision) :
    ev ∉ select s i store :=
  fun hm => h (by rw [select_bindings s i store ev hm]; rfl)

/-- Evidence produced with other tool versions is never taken. -/
theorem other_tools_not_selected (s : SpecIdentity) (i : ImplIdentity) (store : Store)
    (ev : ProofEvidence) (h : ev.binding.toolVersions ≠ i.toolVersions) :
    ev ∉ select s i store :=
  fun hm => h (by rw [select_bindings s i store ev hm]; rfl)

/-- **The report identifies what it is about**: the target, the approval subject, the
requirement revision and the whole implementation identity (revision, compiled artifact,
closure, configuration, semantics and tool versions) of the request it was made for. -/
theorem report_identifies (c : Checkers) (sel : GateSelection) (rr : ReleaseRequest)
    (tests : List TestSpec) :
    let x := mkReport c sel rr tests
    x.target = rr.proof.target ∧ x.subject = c.subject rr.proof.spec rr.proof.record ∧
    x.reqRevision = rr.proof.spec.reqRevision ∧ x.impl = rr.proof.impl ∧
    x.snapshot = rr.snapshot ∧ x.context = rr.context :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **A passing report is about one requirement revision and one implementation**: every
proof it relied on was produced against the reported requirement revision with the
reported tools. -/
theorem passing_report_bound (c : Checkers) (rr : ReleaseRequest) (tests : List TestSpec)
    (sel : GateSelection) (h : (mkReport c sel rr tests).proofGate = true) :
    ∀ ev ∈ rr.proof.evidence,
      ev.binding.reqRevision = (mkReport c sel rr tests).reqRevision ∧
      ev.binding.toolVersions = (mkReport c sel rr tests).impl.toolVersions := by
  intro ev hev
  rw [mkReport_proofGate] at h
  have := (gate_sound c rr.proof h).bindings.1 ev hev
  rw [this]
  exact ⟨rfl, rfl⟩

end Flowtract.Bundle
