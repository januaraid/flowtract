import Flowtract.Regression.RV2
import Flowtract.Regression.V05

/-!
# Flowtract.Regression.RV3 — third independent review, RV-12 .. RV-16, N-16

For each finding: **before** on the frozen v0.5 definitions (`Flowtract.V05`, review
target `145e4b5`), **after** rejections and **positive** cases on the current
definitions. All machine-checked.
-/

namespace Flowtract.Regression

open Flowtract Flowtract.Sql Flowtract.Pipeline

/-! ## v0.5 fixtures -/

open V05.Dependency in
def gV05 : V05.Dependency.Graph :=
  { nodes := [{ name := "mart.sales", kind := .incremental, aliases := [], declaredDeps := ["stg.orders"], sqlRefs := ["stg.orders", "mart.sales"], sqlDigest := "h1" },
              { name := "stg.orders", kind := .view, aliases := [], declaredDeps := ["raw.orders"], sqlRefs := ["raw.orders"], sqlDigest := "h0" }],
    sources := ["raw.orders"] }

def pPostV05 : V05.PropSpec := { id := "P1", kind := .post, statement := "d1", localAssumptions := [] }
/-- Success obligation with the **same** statement digest as the post obligation. -/
def pSuccV05 : V05.PropSpec := { pPostV05 with kind := .success }

def addV05 (p : V05.PropSpec) : V05.Repository.Change :=
  { table := "mart.sales", baseVersion := "r0", kind := .add, key := p.key, old := none, new := some p, approver := "owner" }

def cV05 : V05.Checkers where
  kernel _ st _ prf := st == "d1" && prf == "π1"
  audit _ := true
  counterexample _ _ _ _ := false
  satWitness _ _ d := d == "w"
  satRefutation _ _ _ := false
  preservation _ _ _ st _ prf := st == "ps" && prf == "πp"
  preservationCex _ _ _ _ _ _ := false
  exact _ _ := true
  dataCheck _ _ d := if d == "ok" then some true else none
  graph d := if d == "art" then some gV05 else none
  reqStore cm _ := if cm == "r1" then some ⟨[pPostV05, pSuccV05], []⟩ else if cm == "r0" then some ⟨[], []⟩ else none
  reqLog b h _ := if b == "r0" && h == "r1" then some [addV05 pPostV05, addV05 pSuccV05] else none
  policy _ := some ⟨[], ["rm"]⟩
  attestation _ := some true

def implV05 : V05.ImplIdentity :=
  { implCommit := "c1", compiledArtifact := "art", baselineCommit := none,
    closure := [("stg.orders", "h0"), ("mart.sales", "h1")], configuration := "anything",
    semanticsVersion := "any-version", toolVersions := [] }

def specV05 : V05.SpecIdentity :=
  { target := "mart.sales", reqCommit := "r1", baseReqCommit := none, mode := .full,
    propositions := [pPostV05, pSuccV05], commonAssumptions := [], observationScope := none,
    preservationStatement := none, preservationAssumptions := [] }

def evPostV05 (i : V05.ImplIdentity) : V05.ProofEvidence :=
  { key := pPostV05.key, statement := "d1", impl := i, artifact := .proof "π1" [], approvedSat := .witness "w", usedSat := .witness "w" }
/-- The partial-correctness proof `π1`, filed under the success obligation. -/
def evSuccV05 (i : V05.ImplIdentity) : V05.ProofEvidence := { evPostV05 i with key := pSuccV05.key }

def reqV05 : V05.Request :=
  { target := "mart.sales", spec := specV05, approval := some ⟨"owner", specV05⟩, impl := implV05,
    closureOrder := ["stg.orders", "mart.sales"], evidence := [evPostV05 implV05, evSuccV05 implV05], preservation := [] }

def implV05Δ : V05.ImplIdentity := { implV05 with baselineCommit := some "never-built" }
def specV05Δ : V05.SpecIdentity := { specV05 with mode := .delta, baseReqCommit := some "r0", observationScope := some "scope", preservationStatement := some "ps" }
def presV05 : V05.PreservationEvidence :=
  { impl := implV05Δ, baseline := "never-built", scope := "scope", statement := "ps", artifact := .proof "πp" [], approvedSat := .witness "w", usedSat := .witness "w" }
def reqV05Δ : V05.Request :=
  { reqV05 with spec := specV05Δ, approval := some ⟨"owner", specV05Δ⟩, impl := implV05Δ, evidence := [evPostV05 implV05Δ, evSuccV05 implV05Δ], preservation := [presV05] }

/-! ## RV-12 — proof obligations are generated, not chosen -/

/-- Before (v0.5): (1) the success obligation is accepted with the partial-correctness
proof because the kernel check is not bound to the obligation kind; (2) the meaning of a
preservation statement does not depend on the statement digest at all. -/
theorem rv12_before :
    V05.gate cV05 reqV05 = true ∧
    ∀ (fnSem : FnSem) (res : V05.Pipeline.Resolver) (tg : String)
      (asm : String × V05.Digest → Database → Prop) (post : V05.Digest → Database → Table → Prop)
      (rs : V05.Digest → Bool) (bs : V05.Digest → Option (Semantics Database Table))
      (obs : V05.Digest → Table → Table) (ex : V05.ImplIdentity → V05.Digest → Prop)
      (ho : V05.Digest → (String × V05.Digest) → Prop) (at' : V05.Attestation → Prop)
      (i : V05.ImplIdentity) (b sc : V05.Digest) (as : V05.AssumptionSet),
      (V05.Pipeline.pipelineInterp fnSem res tg asm post rs bs obs ex ho at').preservedModel i b sc "ps" as =
      (V05.Pipeline.pipelineInterp fnSem res tg asm post rs bs obs ex ho at').preservedModel i b sc "anything" as :=
  ⟨by decide, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl⟩

def pS : PropSpec := { p₁ with kind := .success }

/-- A success-kind evidence carrying the post proof. -/
def evS : ProofEvidence := { ev₀ with key := pS.key, goal := genGoal spec₀ impl₀.version pS [("A1", "a1")] }
/-- The post proof filed under the success obligation with its *post* goal declared. -/
def evSasPost : ProofEvidence := { ev₀ with key := pS.key }
/-- Weaker statement `d1weak` proved instead of `d1`. -/
def evWeak : ProofEvidence := { ev₀ with goal := { ev₀.goal with statement := "d1weak" }, artifact := .proof "πweak" [("A1", "a1")] }
/-- Goal for another target / another version / other assumptions. -/
def evOtherTarget : ProofEvidence := { ev₀ with goal := { ev₀.goal with target := "other.table" } }
def evOtherVersion : ProofEvidence := { ev₀ with goal := { ev₀.goal with impl := base₀ } }
def evOtherAssumptions : ProofEvidence := { ev₀ with goal := { ev₀.goal with assumptions := [("A2", "a2")] } }

def pOther : PropSpec := { p₁ with statement := "dOther" }
def pWide : PropSpec := { p₁ with statement := "dWide" }
def specT (p : PropSpec) : SpecIdentity := { spec₀ with propositions := [p] }
def reqT (p : PropSpec) : Request := { req₀ with spec := specT p, approval := some ⟨"owner", specT p⟩ }

/-- After: the post proof does not discharge the success goal (kind is part of the
generated goal), substituted statements / targets / versions / assumptions are ERROR and
rejected by the gate, the library definitions must match target and output width, and
an unknown preservation statement or a mismatching scope denotes nothing. -/
theorem rv12_after :
    evidenceVerdict c₀ spec₀ impl₀.version pS evS = .error ∧
    evidenceVerdict c₀ spec₀ impl₀.version pS evSasPost = .error ∧
    evidenceVerdict c₀ spec₀ impl₀.version p₁ evWeak = .error ∧
    gate c₀ { req₀ with evidence := [evWeak] } = false ∧
    evidenceVerdict c₀ spec₀ impl₀.version p₁ evOtherTarget = .error ∧
    evidenceVerdict c₀ spec₀ impl₀.version p₁ evOtherVersion = .error ∧
    evidenceVerdict c₀ spec₀ impl₀.version p₁ evOtherAssumptions = .error ∧
    gate c₀ (reqT pOther) = false ∧ gate c₀ (reqT pWide) = false ∧
    gate c₀ req₀ = true := by decide

theorem rv12_pres_statement :
    ¬ (genPresGoal specΔ implΔ.version base₀ "scope" "unknown" []).denote E₀ ∧
    ¬ (genPresGoal specΔ implΔ.version base₀ "other-scope" "ps" []).denote E₀ := by
  constructor
  · simp [Goal.denote, genPresGoal, E₀, lib₀]
  · simp [Goal.denote, genPresGoal, E₀, lib₀]

/-- Positive: the accepted evidence is exactly the generated goal. -/
example : ∃ used, ev₀.goal = genGoal spec₀ impl₀.version p₁ used :=
  let ⟨u, h, _⟩ := proved_goal_generated c₀ (show evidenceVerdict c₀ spec₀ impl₀.version p₁ ev₀ = .proved by decide)
  ⟨u, h⟩

/-! ## RV-13 — the baseline is a fully identified, registered version -/

/-- Before (v0.5): a baseline commit `never-built` with no compiled artifact, closure,
configuration or semantics version passes delta verification. -/
theorem rv13_before : V05.gate cV05 reqV05Δ = true := by decide

def baseOther : VersionIdentity := { base₀ with commit := "c0'" }
def baseNoArtifact : VersionIdentity := { base₀ with compiledArtifact := "missing" }
def reqBase (b : VersionIdentity) : Request :=
  { reqΔ with impl := { implΔ with baseline := some b }, evidence := [{ evΔ with goal := genGoal specΔ ({ implΔ with baseline := some b } : ImplIdentity).version p₁ [("A1", "a1")] }], preservation := [{ presΔ with goal := genPresGoal specΔ implΔ.version b "scope" "ps" [("A3", "a3")] }] }
/-- Preservation evidence declared against another baseline. -/
def presOtherBase : PreservationEvidence := { presΔ with goal := genPresGoal specΔ implΔ.version baseOther "scope" "ps" [("A3", "a3")] }

/-- After: a baseline not registered for the baseline requirement commit, a baseline
whose artifact is unreadable, and preservation evidence for another baseline are
rejected; the registered baseline passes. -/
theorem rv13_after :
    gate c₀ (reqBase baseOther) = false ∧
    gate c₀ (reqBase baseNoArtifact) = false ∧
    gate c₀ { reqΔ with preservation := [presOtherBase] } = false ∧
    gate c₀ reqΔ = true := by decide

/-! ## RV-14 — exactness of whole DAGs -/

/-- Before (v0.5): exactness is a free Boolean (`cV05.exact = true`); delta verification
passes without examining any SQL of either DAG (same request as `rv13_before`). -/
theorem rv14_before : V05.gate cV05 reqV05Δ = true ∧ cV05.exact implV05Δ "never-built" = true := by
  decide

/-- After: a DAG with a node outside the exact fragment is rejected; the exact two-stage
DAG passes. -/
theorem rv14_after : gate c₀ reqInexact = false ∧ gate c₀ reqΔ = true := by decide

/-- After, semantic: (1) a multi-stage pipeline and its refactoring are equivalent for all
conforming inputs (`Pipeline.twoStage_equiv`); (2) for the passing request the generated
preservation goal transfers to real engines that conform node-wise, are live, and read
catalog-conforming inputs. -/
theorem rv14_semantic :
    Preserves (Conforms env₀) (dagSem (srcSem noFn) oldDag "mart") bagObs
      (dagSem (srcSem noFn) newDag "mart") bagObs ∧
    ∃ b pd ns os, implΔ.baseline = some b ∧
      pipelineNodes σ₀.E.resolve implΔ.closure = some ns ∧ pipelineNodes σ₀.E.resolve b.closure = some os ∧
      ∀ (rOld rNew : Semantics Database Table),
        (∀ i o, rOld i o → dagSem (srcSem σ₀.E.fnSem) os "mart.sales" i o) →
        (∀ i o, rNew i o → dagSem (srcSem σ₀.E.fnSem) ns "mart.sales" i o) →
        (∀ i, asDenote σ₀.E [("A3", "a3")] i → ∃ o, rOld i o) →
        (∀ i, asDenote σ₀.E [("A3", "a3")] i → ∃ o, rNew i o) →
        (∀ db, asDenote σ₀.E [("A3", "a3")] db → Conforms cat₀ db ∧ Conforms cat₀ db) →
        Preserves (asDenote σ₀.E [("A3", "a3")]) rOld (presObs pd) rNew (presObs pd) :=
  ⟨twoStage_equiv noFn,
    gate_real_preservation σ₀ c₀ c₀_sound (gate c₀) (gate_isSound c₀) reqΔ reqΔ_passes (by decide)⟩

/-! ## RV-15 — execution modes -/

/-- Before (v0.5): an `incremental` node, an arbitrary configuration and an arbitrary
semantics version pass (same request as `rv12_before`). -/
theorem rv15_before : V05.gate cV05 reqV05 = true ∧ gV05.nodes.any (·.kind == .incremental) = true := by
  decide

def implInc : ImplIdentity := { impl₀ with compiledArtifact := "artInc" }
def implNA : ImplIdentity := { impl₀ with configuration := "cfgNA" }
def implSem : ImplIdentity := { impl₀ with semanticsVersion := "other-semantics" }

/-- After: incremental nodes, non-atomic writes and another semantics version are
rejected (UNSUPPORTED / outside the guarantee); the supported configuration passes. -/
theorem rv15_after :
    gate c₀ { req₀ with impl := implInc, evidence := [evFor implInc] } = false ∧
    gate c₀ { req₀ with impl := implNA, evidence := [evFor implNA] } = false ∧
    gate c₀ { req₀ with impl := implSem, evidence := [evFor implSem] } = false ∧
    gate c₀ req₀ = true := by decide

/-! ## RV-16 — what a delta pass does and does not guarantee -/

/-- Before (v0.5): delta verification passes (`rv13_before`) and nothing in v0.5 relates
it to unchanged requirements; semantically, preservation without a baseline proof does
not give the requirement (baseline bug). -/
theorem rv16_before :
    V05.gate cV05 reqV05Δ = true ∧
    (Preserves (fun _ => True) buggy id buggy id ∧
      ¬ PartialCorrect buggy ⟨fun _ => True, fun i s => s = i, false⟩) :=
  ⟨by decide, preservation_without_baseline_proof⟩

def specCov : SpecIdentity := { specΔ with preservationAssumptions := [("A1", "a1")] }
def evBase : ProofEvidence := { ev₀ with goal := genGoal specCov base₀ p₁ [("A1", "a1")] }
def reqCov : Request :=
  { reqΔ with spec := specCov, approval := some ⟨"owner", specCov⟩, preservation := [{ presΔ with goal := genPresGoal specCov implΔ.version base₀ "scope" "ps" [("A1", "a1")], artifact := .proof "πp" [("A1", "a1")] }], baselineEvidence := [evBase] }

/-- After: coverage gaps are reported — no baseline proof, preservation assumptions not
implied by the requirement's assumptions, postcondition outside the observation scope;
a fully covered requirement has no gap. -/
theorem rv16_after :
    gate c₀ reqCov = true ∧
    coverageGaps c₀ reqCov base₀ "ps" p₁ = [] ∧
    coverageGaps c₀ reqΔ base₀ "ps" p₁ = [.noBaselineProof, .assumptionsNotIncluded] ∧
    coverageGaps c₀ reqCov base₀ "ps" p₂ = [.noBaselineProof, .notWithinScope] := by decide

/-- After, semantic: the covered existing requirement holds for the new version. -/
theorem rv16_semantic : (genGoal specCov implΔ.version p₁ (specCov.approvedFor p₁)).denote σ₀.E :=
  coverage_transfer σ₀ c₀ c₀_sound (gate c₀) (gate_isSound c₀) reqCov (rv16_after.1) (by decide)
    base₀ "ps" rfl rfl p₁ rv16_after.2.1

/-! ## N-16 — snapshot identification and context binding -/

def relV05 : V05.ReleaseRequest :=
  { proof := reqV05, snapshot := "s1", context := "ctx", checks := [],
    attestations := [⟨.orgApproval, "rm", implV05, "s1", "ctx", "sig"⟩] }

/-- Before (v0.5): the snapshot is an opaque digest unrelated to the tables read. -/
theorem n16_before : V05.releaseGate cV05 relV05 = true := by decide

def relCtx : ReleaseRequest :=
  { relΔ with checks := [chk ("A1", "a1") "other-ctx" "ok", chk ("A2", "a2") "ctx" "ok", chk ("A3", "a3") "other-ctx" "ok"] }
def relCtxIndep : ReleaseRequest :=
  { relΔ with checks := [chk ("A1", "a1") "other-ctx" "ok", chk ("A2", "a2") "ctx" "ok", chk ("A3", "a3") "ctx" "ok"] }

/-- After: a snapshot that does not identify `raw.orders` is rejected; the
context-dependent assumption `A3` checked in another context is rejected, while the
context-independent `A1` may be checked in another context. -/
theorem n16_after :
    releaseGate c₀ { relΔ with snapshot := [], checks := [], attestations := [] } = false ∧
    releaseGate c₀ relCtx = false ∧
    releaseGate c₀ relCtxIndep = true ∧
    releaseGate c₀ relΔ = true := by decide

end Flowtract.Regression
