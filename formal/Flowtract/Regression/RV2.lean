import Flowtract.Regression.RV
import Flowtract.Regression.V04
import Flowtract.Pipeline

/-!
# Flowtract.Regression.RV2 — second independent review, RV-08 .. RV-11

For each finding: a **before** example on the frozen v0.4 definitions (`Flowtract.V04`,
review target `a3ba0f7`), **after** examples showing rejection on the current
definitions, and **positive** examples showing that correct inputs pass. All
machine-checked.
-/

namespace Flowtract.Regression

open Flowtract

/-! ## v0.4 fixtures -/

def cV04 : V04.Checkers where
  kernel _ st _ prf := st == "d1" && prf == "π1"
  audit _ := true
  counterexample _ _ _ _ := false
  satWitness _ _ d := d == "w"
  satRefutation _ _ _ := false
  preservation _ _ _ st prf := st == "ps" && prf == "πvac"
  preservationCex _ _ _ _ _ := false
  exact _ _ := true
  dataCheck _ _ d := if d == "ok" then some true else none

def implV04 : V04.ImplIdentity :=
  { implCommit := "c1", baselineCommit := some "base", closure := [("mart.sales", "hX")],
    configuration := "cfg", semanticsVersion := "s", toolVersions := [] }

def pV04 : V04.PropSpec := { id := "P1", kind := .post, statement := "d1", localAssumptions := [] }

def specV04 (m : V04.Mode) : V04.SpecIdentity :=
  { target := "mart.sales", reqCommit := "r2", mode := m, propositions := [pV04],
    commonAssumptions := [("A1", "a1")], observationScope := some "scope",
    preservationStatement := some "ps" }

def evV04 : V04.ProofEvidence :=
  { key := ("P1", .post), statement := "d1", impl := implV04, artifact := .proof "π1" [],
    approvedSat := .witness "w", usedSat := .witness "w" }

/-- A "preservation proof" whose assumption `A4` was never approved, never shown
satisfiable and is in fact contradictory: v0.4 cannot see any of this. -/
def presV04 : V04.PreservationEvidence :=
  { impl := implV04, baseline := "base", scope := "scope", statement := "ps",
    artifact := .proof "πvac" [("A4", "x = 0 ∧ x = 1")] }

def reqV04 (m : V04.Mode) : V04.Request :=
  { target := "mart.sales", spec := specV04 m, approval := some ⟨"owner", specV04 m⟩,
    impl := implV04, evidence := [evV04], preservation := [presV04] }

def relV04 (m : V04.Mode) : V04.ReleaseRequest :=
  { proof := reqV04 m, snapshot := "s1", checks := [⟨("A1", "a1"), "s1", "ok"⟩],
    residualChecksPassed := true, orgPolicyApproved := true }

/-! ## RV-08 — assumptions of the preservation proof -/

/-- Before: v0.4 accepts the vacuous preservation proof, and releases without ever
checking its assumption on data. -/
theorem rv08_before :
    V04.gate cV04 (reqV04 .delta) = true ∧ V04.releaseGate cV04 (relV04 .delta) = true := by
  decide

/-- Checkers that can refute the contradictory assumption `A4`. -/
def c₈ : Checkers :=
  { c₀ with satRefutation := fun _ as d => d == "refute" && as.contains ("A4", "x = 0 ∧ x = 1") }

def presUnwitnessed : PreservationEvidence := { presΔ with approvedSat := .none }
def presContra : PreservationEvidence :=
  { presΔ with artifact := .proof "πp" [("A4", "x = 0 ∧ x = 1")], usedSat := .contradiction "refute" }
def presUnapproved : PreservationEvidence :=
  { presΔ with artifact := .proof "πp" [("A4", "y ≥ 0")] }

/-- After: approved preservation assumptions without satisfiability witness (UNKNOWN),
a contradictory used set (INVALID_ASSUMPTIONS, rejected even next to a valid proof),
and an unapproved assumption (CONDITIONAL) are all rejected. -/
theorem rv08_after :
    presVerdict c₀ reqΔ "base" "scope" "ps" presUnwitnessed = .unknown ∧
    gate c₀ { reqΔ with preservation := [presUnwitnessed] } = false ∧
    presVerdict c₈ reqΔ "base" "scope" "ps" presContra = .invalidAssumptions ∧
    gate c₈ { reqΔ with preservation := [presΔ, presContra] } = false ∧
    presVerdict c₀ reqΔ "base" "scope" "ps" presUnapproved = .conditional ∧
    gate c₀ { reqΔ with preservation := [presUnapproved] } = false := by decide

def attΔ : List Attestation := [attRes implΔ "sig-ok", attOrg implΔ "release-manager" "sig-ok"]
def checksΔ : List CheckRecord :=
  [⟨("A1", "a1"), "s1", "ok"⟩, ⟨("A2", "a2"), "s1", "ok"⟩, ⟨("A3", "a3"), "s1", "ok"⟩]
def relΔ : ReleaseRequest :=
  { proof := reqΔ, snapshot := "s1", context := "ctx", checks := checksΔ, attestations := attΔ }

/-- After: release requires the preservation assumption `A3` on the snapshot; positive
case passes. -/
theorem rv08_release :
    releaseGate c₀ relΔ = true ∧ releaseGate c₀ { relΔ with checks := checksΔ.take 2 } = false := by
  decide

/-! ## RV-09 — dependency closure is a gate condition bound to the identity -/

/-- Before: v0.4 accepts an identity whose closure (`mart.sales ↦ hX`) was never checked
against any compiled artifact. -/
theorem rv09_before : V04.gate cV04 (reqV04 .full) = true := by decide

def implBadClosure : ImplIdentity := { impl₀ with closure := [("mart.sales", "hX")] }
def implNoArtifact : ImplIdentity := { impl₀ with compiledArtifact := "missing" }

/-- After: a closure that differs from the checked graph, an unreadable compiled artifact,
and a non-topological certificate are rejected; the bound closure passes. -/
theorem rv09_after :
    gate c₀ { req₀ with impl := implBadClosure, evidence := [{ ev₀ with impl := implBadClosure }] } = false ∧
    gate c₀ { req₀ with impl := implNoArtifact, evidence := [{ ev₀ with impl := implNoArtifact }] } = false ∧
    gate c₀ { req₀ with closureOrder := ["mart.sales", "stg.orders"] } = false ∧
    gate c₀ req₀ = true := by decide

/-- After, semantic: a passing gate has read the graph of `impl₀`'s compiled artifact and
its closure is acyclic. -/
example : ∃ gr, c₀.graph "art" = some gr ∧
    ∀ n, Dependency.Reach gr "mart.sales" n → ¬ Dependency.Path gr n n := by
  obtain ⟨gr, h1, _, _, h4⟩ := gate_closure_sound c₀ (gate c₀) (gate_isSound c₀) req₀ req₀_passes
  exact ⟨gr, h1, h4⟩

/-- N-02: the identity denotes the pipeline whose nodes are exactly the checked closure,
in certificate order. -/
def res₂ : Pipeline.Resolver :=
  ⟨fun d => if d = "h0" then some Pipeline.qStg else if d = "h1" then some Pipeline.qMart else none⟩

example : (Pipeline.pipelineNodes res₂ impl₀).map (·.map Prod.fst) = some order₀ := by decide

/-! ## RV-10 — required set equals the active requirement set -/

/-- Before: v0.4 never consults the requirement repository; a spec that covers only `P1`
passes regardless of other active requirements. -/
theorem rv10_before : V04.gate cV04 (reqV04 .full) = true := by decide

def retireP₂ : Repository.Change :=
  { table := "mart.sales", baseVersion := "r2", kind := .retire, key := p₂.key, old := some p₂, new := none, approver := "owner" }

/-- Repository with commit `r3`: `P2` properly retired after `r2`. -/
def c₁₀ : Checkers :=
  { c₀ with
    reqStore := fun cm t => if cm == "r3" && t == "mart.sales" then some ⟨[p₁], [("A1", "a1")]⟩ else c₀.reqStore cm t
    reqLog := fun b h t => if b == "r2" && h == "r3" && t == "mart.sales" then some [retireP₂] else c₀.reqLog b h t }

def spec₂ (cm : Digest) (ps : List PropSpec) : SpecIdentity := { spec₀ with reqCommit := cm, propositions := ps }
def ev₂ : ProofEvidence :=
  { key := ("P2", .success), statement := "d2", impl := impl₀, artifact := .proof "π2" [("A1", "a1")], approvedSat := .witness "w", usedSat := .witness "w" }
def reqFull (cm : Digest) (ps : List PropSpec) : Request :=
  { req₀ with spec := spec₂ cm ps, approval := some ⟨"owner", spec₂ cm ps⟩, evidence := [ev₀, ev₂] }

/-- After (full): excluding active `P2` at `r2` is rejected; covering it passes; at `r3`,
where `P2` was retired by an approved record, covering only `P1` passes. -/
theorem rv10_after_full :
    gate c₁₀ (reqFull "r2" [p₁]) = false ∧
    gate c₁₀ (reqFull "r2" [p₁, p₂]) = true ∧
    gate c₁₀ (reqFull "r3" [p₁]) = true ∧
    gate c₁₀ (reqFull "r3" [p₁, p₂]) = false := by decide

def specΔempty : SpecIdentity := { specΔ with propositions := [] }

/-- After (delta): the change log `r0 → r1` adds `P1`; a delta request that omits it is
rejected, the derived delta set passes (`rv01_after_complete`). -/
theorem rv10_after_delta :
    gate c₀ { reqΔ with spec := specΔempty, approval := some ⟨"owner", specΔempty⟩ } = false ∧
    gate c₀ reqΔ = true := by decide

/-! ## RV-11 — release inputs are verified attestations, not flags -/

/-- Before: v0.4 releases on two self-declared Booleans. -/
theorem rv11_before : V04.releaseGate cV04 (relV04 .full) = true := by decide

def implOtherRun : ImplIdentity := { impl₀ with implCommit := "c2" }

/-- After: no attestation, an attestation for another implementation, for another
execution context, with an unverifiable signature, a failing residual next to a passing
one, and an approval by an unauthorized issuer are all rejected. -/
theorem rv11_after :
    releaseGate c₀ { rel₀ with attestations := [] } = false ∧
    releaseGate c₀ { rel₀ with attestations := [attRes implOtherRun "sig-ok", attOrg impl₀ "release-manager" "sig-ok"] } = false ∧
    releaseGate c₀ { rel₀ with context := "other-run" } = false ∧
    releaseGate c₀ { rel₀ with attestations := [attRes impl₀ "sig-forged", attOrg impl₀ "release-manager" "sig-ok"] } = false ∧
    releaseGate c₀ { rel₀ with attestations := [attRes impl₀ "sig-ok", attRes impl₀ "sig-ng", attOrg impl₀ "release-manager" "sig-ok"] } = false ∧
    releaseGate c₀ { rel₀ with attestations := [attRes impl₀ "sig-ok", attOrg impl₀ "intern" "sig-ok"] } = false ∧
    releaseGate c₀ rel₀ = true := by decide

/-- Positive, semantic: with sound checkers the released residual check is an attested
real-world fact for this implementation, snapshot and context. -/
example : ∃ att ∈ rel₀.attestations, att.kind = .residual "regression-suite" ∧
    att.subject = impl₀ ∧ att.snapshot = "s1" ∧ att.context = "ctx" ∧ σ₀.attested att := by
  obtain ⟨_, _, pol, hpol, hres, _⟩ :=
    releaseGate_semantic_sound σ₀ c₀ c₀_sound (releaseGate c₀) (releaseGate_sound c₀) rel₀ rel₀_passes
  have hp : c₀.policy "mart.sales" = some ⟨["regression-suite"], ["release-manager"]⟩ := by decide
  simp only [rel₀, req₀, spec₀] at hpol
  rw [hp] at hpol
  cases hpol
  exact hres "regression-suite" (List.mem_singleton.2 rfl)

/-! ## N-05 — completeness: the gates accept every request satisfying the conditions -/

example : GateValid c₀ req₀ := gate_sound c₀ req₀ req₀_passes
example (h : GateValid c₀ req₀) : gate c₀ req₀ = true := gate_complete c₀ req₀ h
example (h : ReleaseValid c₀ rel₀) : releaseGate c₀ rel₀ = true := (releaseGate_iff c₀ rel₀).2 h

end Flowtract.Regression
