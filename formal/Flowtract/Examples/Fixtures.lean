import Flowtract.Gate
import Flowtract.Sql.CoreFns

/-!
# Flowtract.Examples.Fixtures — a small complete world in which the gates accept

A two-node pipeline `raw.orders → stg.orders → mart.sales` in the exact fragment, an
approved library, a baseline version, a requirement repository, a release policy, and a
checker set `c₀` that is **proved sound** (`c₀_sound`) for the interpretation `σ₀`.

Purpose: **non-vacuity** of the gate theorems. The general theorems of `Flowtract.Gate`
are implications from "the gate accepts"; `gates_satisfiable` shows that their hypotheses
can hold together (sound checkers and accepted requests in full and delta mode, proof
gate and release gate). Rejections are covered by general theorems
(`Flowtract.Gate`, `Flowtract.GateRejections`), not by examples.
-/

namespace Flowtract.Examples

open Flowtract Flowtract.Sql Flowtract.Pipeline

def qStg₀ : Query := keepAll "raw.orders"
def qMart₀ : Query := keepAll "stg.orders"
/-- Outside the exact fragment (checked addition can fail). -/
def qBad : Query :=
  { source := "stg.orders", select := [.fn "$add" (intInt .int64) [.col 0, .lit .int64 (Value.int 1)]],
    filter := .lit .bool (Value.bool true) }

def res₀ : Digest → Option Query := fun d =>
  if d = "h0" then some qStg₀ else if d = "h1" then some qMart₀ else if d = "hBad" then some qBad else none

def cat₀ : Catalog := fun x => if x = "raw.orders" then some [.int64] else none

def snap₀ : Snapshot := [("raw.orders", "v1")]

def db₀ : Database := fun t => if t = "raw.orders" then some [] else none

/-- The core registry and an execution context. -/
def env₀ : Env := ⟨Registry.core, ⟨0, "UTC", "", fun _ => none⟩⟩

def lib₀ : ReqLib where
  req st :=
    if st = "d1" ∨ st = "d2" ∨ st = "d1weak" then some ⟨"mart.sales", [.int64], fun _ _ => True⟩
    else if st = "dOther" then some ⟨"other.table", [.int64], fun _ _ => True⟩
    else if st = "dWide" then some ⟨"mart.sales", [.int64, .int64], fun _ _ => True⟩
    else none
  pres st := if st = "ps" then some ⟨"mart.sales", "scope", [0]⟩ else none
  assume a :=
    if a = ("A1", "a1") then some ⟨Conforms cat₀, false⟩
    else if a = ("A2", "a2") ∨ a = ("A9", "a9") then some ⟨fun _ => True, false⟩
    else if a = ("A3", "a3") then some ⟨fun _ => True, true⟩
    else none
  sample _ := none

def E₀ : Elab := ⟨env₀, core_consistent, res₀, lib₀⟩

def σ₀ : Interp where
  E := E₀
  holdsOn s _ _ := s = snap₀
  attested a := a.record = "sig-ok"
  test td := if td = "t1" then some (fun _ _ => True) else none

open Dependency in
def g₀ : Graph :=
  { nodes := [{ name := "mart.sales", kind := .table, aliases := [], declaredDeps := ["stg.orders"], sqlRefs := ["stg.orders"], sqlDigest := "h1" },
              { name := "stg.orders", kind := .view, aliases := [], declaredDeps := ["raw.orders"], sqlRefs := ["raw.orders"], sqlDigest := "h0" }],
    sources := ["raw.orders"] }

open Dependency in
def gBad₀ : Graph :=
  { nodes := [{ name := "mart.sales", kind := .table, aliases := [], declaredDeps := ["stg.orders"], sqlRefs := ["stg.orders"], sqlDigest := "hBad" },
              { name := "stg.orders", kind := .view, aliases := [], declaredDeps := ["raw.orders"], sqlRefs := ["raw.orders"], sqlDigest := "h0" }],
    sources := ["raw.orders"] }

open Dependency in
def gInc₀ : Graph :=
  { nodes := [{ name := "mart.sales", kind := .incremental, aliases := [], declaredDeps := ["stg.orders"], sqlRefs := ["stg.orders", "mart.sales"], sqlDigest := "h1" },
              { name := "stg.orders", kind := .view, aliases := [], declaredDeps := ["raw.orders"], sqlRefs := ["raw.orders"], sqlDigest := "h0" }],
    sources := ["raw.orders"] }

def p₁ : PropSpec := { id := "P1", kind := .post, statement := "d1", localAssumptions := [("A2", "a2")] }
def p₂ : PropSpec := { id := "P2", kind := .post, statement := "d2", localAssumptions := [] }

def addP₁ : Repository.Change :=
  { table := "mart.sales", baseVersion := "r0", kind := .add, key := p₁.key, old := none, new := some p₁, approver := "owner" }
def retireP₂ : Repository.Change :=
  { table := "mart.sales", baseVersion := "r2", kind := .retire, key := p₂.key, old := some p₂, new := none, approver := "owner" }

def order₀ : List String := ["stg.orders", "mart.sales"]
def closure₀ : List (String × Digest) := [("stg.orders", "h0"), ("mart.sales", "h1")]

def base₀ : VersionIdentity := ⟨"c0", "art0", closure₀, "cfg", supportedSemantics⟩

/-- Kernel fixture: proofs of post goals for `d1`/`d2`/`d1weak` (trivial postconditions)
whose version resolves, and preservation goals between versions that resolve to the same
pipeline. -/
def postOk (g : Goal) : Bool :=
  g.kind == .post && g.target == "mart.sales" && (pipelineNodes res₀ g.impl.closure).isSome

def presOk (g : Goal) : Bool :=
  g.kind == .preservation && g.statement == "ps" && g.target == "mart.sales" &&
    g.scope == some "scope" &&
    match g.baseline with
    | some b => (pipelineNodes res₀ g.impl.closure).isSome &&
        pipelineNodes res₀ g.impl.closure == pipelineNodes res₀ b.closure
    | none => false

def spec₀ : SpecIdentity :=
  { target := "mart.sales", reqRevision := "r3", baseReqRevision := none, mode := .full,
    propositions := [p₁], commonAssumptions := [("A1", "a1")], observationScope := none,
    preservationStatement := none, preservationAssumptions := [] }

/-- In delta mode the approved preservation assumptions contain `A1`, which is certified
to imply conformance of the input to the catalog (N-20). -/
def specΔ : SpecIdentity :=
  { spec₀ with reqRevision := "r1", mode := .delta, baseReqRevision := some "r0", observationScope := some "scope",
               preservationStatement := some "ps",
               preservationAssumptions := [("A1", "a1"), ("A3", "a3")] }

/-- Formalization record of `spec₀`: one clause, the source of the proposition and of its
assumptions. -/
def rec₀ : Authoring.Formalization :=
  { source := "nl1", clauses := [⟨"C1", "nl1"⟩],
    links := [⟨"C1", .proposition p₁.key⟩, ⟨"C1", .assumption ("A1", "a1")⟩,
              ⟨"C1", .assumption ("A2", "a2")⟩],
    exclusions := [], definitions := [], examples := [], questions := [] }

/-- Formalization record of `specΔ`: a second clause is the source of the preservation
statement and of its assumption. -/
def recΔ : Authoring.Formalization :=
  { rec₀ with source := "nl1nl2", clauses := [⟨"C1", "nl1"⟩, ⟨"C2", "nl2"⟩],
              links := rec₀.links ++ [⟨"C2", .preservation⟩, ⟨"C2", .assumption ("A3", "a3")⟩] }

def c₀ : Checkers where
  kernel g prf :=
    (((prf == "π1" && g.statement == "d1") || (prf == "π2" && g.statement == "d2") ||
      (prf == "πweak" && g.statement == "d1weak")) && postOk g) || (prf == "πp" && presOk g)
  audit prf := prf != "πunaudited"
  counterexample _ _ := false
  satWitness as d := d == "w" && as.all fun a => (lib₀.assume a).isSome
  satRefutation _ _ := false
  resolve := res₀
  lib := lib₀
  registry := Registry.core
  catalog _ := cat₀
  graph d := if d == "art" || d == "art0" then some g₀ else if d == "artBad" then some gBad₀
    else if d == "artInc" then some gInc₀ else none
  config d := if d == "cfg" then some ⟨supportedSemantics, true⟩
    else if d == "cfgNA" then some ⟨supportedSemantics, false⟩ else none
  reqStore cm t :=
    if t != "mart.sales" then none
    else if cm == "r0" then some ⟨[], [("A1", "a1")]⟩
    else if cm == "r1" then some ⟨[p₁], [("A1", "a1")]⟩
    else if cm == "r2" then some ⟨[p₁, p₂], [("A1", "a1")]⟩
    else if cm == "r3" then some ⟨[p₁], [("A1", "a1")]⟩
    else none
  reqLog b h t :=
    if t != "mart.sales" then none
    else if b == "r0" && h == "r1" then some [addP₁]
    else if b == "r2" && h == "r3" then some [retireP₂]
    else none
  baselineOf br t := if (br == "r0" || br == "r1") && t == "mart.sales" then some base₀ else none
  factors st ps := st == "d1" && ps == "ps"
  dataCheck s _ _ d := if s == snap₀ && d == "ok" then some true
    else if s != snap₀ && d == "ng" then some false else none
  policy t := if t == "mart.sales" then some ⟨["regression-suite"], ["release-manager"]⟩ else none
  attestation a := if a.record == "sig-ok" then some true
    else if a.record == "sig-ng" then some false else none
  subject s f := if s == spec₀ && f == rec₀ then "subject0"
    else if s == specΔ && f == recΔ then "subjectΔ" else "subject-other"
  recordStore cm t :=
    if t != "mart.sales" then none
    else if cm == "r3" then some rec₀ else if cm == "r1" then some recΔ else none
  dependencies _ := some []
  exampleCheck _ _ _ _ _ := false
  conformance a _ := a == ("A1", "a1")
  testDef td := if td == "t1" then some ("mart.sales", false) else none
  impliesTest _ _ td := td == "t1"

theorem lib₀_assume_db₀ (a : String × Digest) (d : AssumptionDef) (h : lib₀.assume a = some d) :
    d.pred db₀ := by
  simp only [lib₀] at h
  split at h
  · cases h
    intro t k hk
    simp only [cat₀] at hk
    split at hk
    · rename_i ht
      subst ht
      exact ⟨[], by simp [db₀], fun _ hr => by cases hr⟩
    · cases hk
  · split at h
    · cases h; trivial
    · split at h
      · cases h; trivial
      · cases h

theorem lib₀_req_true {st : Digest} {rd : ReqDef} (h : lib₀.req st = some rd) :
    ∀ db t, rd.post db t := by
  simp only [lib₀] at h
  split at h
  · cases h; intros; trivial
  · split at h
    · cases h; intros; trivial
    · split at h
      · cases h; intros; trivial
      · cases h

theorem c₀_sound : CheckersSound σ₀ c₀ where
  kernel := by
    intro g prf hk _
    simp only [c₀, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hk
    rcases hk with ⟨hst, hpost⟩ | ⟨_, hpres⟩
    · simp only [postOk, Bool.and_eq_true, beq_iff_eq, Option.isSome_iff_exists] at hpost
      obtain ⟨⟨hkind, htgt⟩, ns, hns⟩ := hpost
      have hreq : lib₀.req g.statement = some ⟨"mart.sales", [.int64], fun _ _ => True⟩ := by
        rcases hst with (⟨_, h⟩ | ⟨_, h⟩) | ⟨_, h⟩ <;> simp [lib₀, h]
      unfold Goal.denote
      rw [hkind]
      exact ⟨_, dagSem (srcSem env₀) ns g.target, by simpa [σ₀, E₀] using hreq, htgt.symm,
        by simp [versionSem, σ₀, E₀, hns], fun _ _ _ _ => trivial⟩
    · simp only [presOk, Bool.and_eq_true, beq_iff_eq] at hpres
      obtain ⟨⟨⟨⟨hkind, hst⟩, htgt⟩, hsc⟩, hb⟩ := hpres
      cases hbase : g.baseline with
      | none => rw [hbase] at hb; cases hb
      | some b =>
        rw [hbase] at hb
        simp only [Bool.and_eq_true, beq_iff_eq, Option.isSome_iff_exists] at hb
        obtain ⟨⟨ns, hns⟩, heq⟩ := hb
        unfold Goal.denote
        rw [hkind]
        have hnb : pipelineNodes res₀ b.closure = some ns := heq ▸ hns
        refine ⟨⟨"mart.sales", "scope", [0]⟩, b, "scope", dagSem (srcSem env₀) ns g.target,
          dagSem (srcSem env₀) ns g.target, hbase, hsc, by simp [σ₀, E₀, lib₀, hst],
          htgt.symm, rfl, by simp [versionSem, σ₀, E₀, hns], by simp [versionSem, σ₀, E₀, hnb],
          fun _ _ _ => Iff.rfl⟩
  counterexample := by intro _ _ h; simp [c₀] at h
  satWitness := by
    intro as d h
    simp only [c₀, Bool.and_eq_true, List.all_eq_true, Option.isSome_iff_exists] at h
    refine ⟨db₀, fun a ha => ?_⟩
    obtain ⟨d', hd'⟩ := h.2 a ha
    exact ⟨d', hd', lib₀_assume_db₀ a d' hd'⟩
  satRefutation := by intro _ _ h; simp [c₀] at h
  resolve := rfl
  lib := rfl
  registry := rfl
  factors := by
    intro st ps _ rd pd hrd _ db t t' _ _
    exact lib₀_req_true hrd db t'
  dataPass := by
    intro s a ctx d h
    show s = snap₀
    by_cases hs : s = snap₀
    · exact hs
    · simp [c₀, hs] at h
  dataFail := by
    intro s a ctx d h hh
    have hh' : s = snap₀ := hh
    subst hh'
    simp [c₀] at h
  attPass := by
    intro a h
    show a.record = "sig-ok"
    by_cases hr : a.record = "sig-ok"
    · exact hr
    · simp [c₀, hr] at h
  attFail := by
    intro a h hh
    have hh' : a.record = "sig-ok" := hh
    simp [c₀, hh'] at h
  conformance := by
    intro a art h d hd db hp
    have ha : a = ("A1", "a1") := by simpa [c₀] using h
    subst ha
    have hd' : d = ⟨Conforms cat₀, false⟩ := by simpa [σ₀, E₀, lib₀] using hd.symm
    subst hd'
    exact hp
  testDef := by
    intro td m h
    have htd : td = "t1" := by
      by_cases htd : td = "t1"
      · exact htd
      · simp [c₀, htd] at h
    exact ⟨fun _ _ => True, by simp [σ₀, htd]⟩
  impliesTest := by
    intro as st td h rd T _ hT db t _ _
    have htd : td = "t1" := by simpa [c₀] using h
    have hT' : T = fun _ _ => True := by simpa [σ₀, htd] using hT.symm
    subst hT'
    trivial
  exampleCheck := by intro _ _ _ _ _ h; simp [c₀] at h

/-! ## Requests -/

def impl₀ : ImplIdentity :=
  { implRevision := "c1", compiledArtifact := "art", baseline := none, closure := closure₀,
    configuration := "cfg", semanticsVersion := supportedSemantics, toolVersions := [("lean", "4.36.0")] }

def ev₀ : ProofEvidence :=
  { key := p₁.key, binding := genBinding spec₀ impl₀,
    goal := genGoal spec₀ impl₀.version p₁ [("A1", "a1")],
    artifact := .proof "π1" [("A1", "a1")], approvedSat := .witness "w", usedSat := .witness "w" }

def req₀ : Request :=
  { target := "mart.sales", spec := spec₀, record := rec₀, initialContent := "subject0",
    history := [.approve (.human "owner")], impl := impl₀,
    closureOrder := order₀, baselineClosureOrder := [], evidence := [ev₀], preservation := [],
    baselineEvidence := [] }

theorem req₀_passes : gate c₀ req₀ = true := by decide

def implΔ : ImplIdentity := { impl₀ with baseline := some base₀ }

def evΔ : ProofEvidence :=
  { ev₀ with binding := genBinding specΔ implΔ,
             goal := genGoal specΔ implΔ.version p₁ [("A1", "a1")] }

def presΔ : PreservationEvidence :=
  { binding := genBinding specΔ implΔ,
    goal := genPresGoal specΔ implΔ.version base₀ "scope" "ps" [("A3", "a3")],
    artifact := .proof "πp" [("A3", "a3")], approvedSat := .witness "w", usedSat := .witness "w" }

/-- Evidence about the baseline, produced when the baseline was verified against the
baseline requirement revision `r0` with the tools of that time. -/
def evBase : ProofEvidence :=
  { key := p₁.key, binding := ⟨[("lean", "4.30.0")], "r0"⟩,
    goal := genGoal specΔ base₀ p₁ [("A1", "a1")],
    artifact := .proof "π1" [("A1", "a1")], approvedSat := .witness "w", usedSat := .witness "w" }

def reqΔ : Request :=
  { req₀ with spec := specΔ, record := recΔ, initialContent := "subjectΔ", impl := implΔ,
              baselineClosureOrder := order₀, evidence := [evΔ], preservation := [presΔ],
              baselineEvidence := [evBase] }

theorem reqΔ_passes : gate c₀ reqΔ = true := by decide

def attRes (i : ImplIdentity) (sig : Digest) : Attestation :=
  { kind := .residual "regression-suite", issuer := "ci", subject := i, snapshot := snap₀, context := "ctx", record := sig }
def attOrg (i : ImplIdentity) (issuer sig : String) : Attestation :=
  { kind := .orgApproval, issuer := issuer, subject := i, snapshot := snap₀, context := "ctx", record := sig }

def chk (a : String × Digest) (ctx res : Digest) : CheckRecord := ⟨a, snap₀, ctx, res⟩

def rel₀ : ReleaseRequest :=
  { proof := req₀, snapshot := snap₀, context := "ctx",
    checks := [chk ("A1", "a1") "ctx" "ok", chk ("A2", "a2") "ctx" "ok"],
    attestations := [attRes impl₀ "sig-ok", attOrg impl₀ "release-manager" "sig-ok"] }

theorem rel₀_passes : releaseGate c₀ rel₀ = true := by decide

def relΔ : ReleaseRequest :=
  { proof := reqΔ, snapshot := snap₀, context := "ctx",
    checks := [chk ("A1", "a1") "ctx" "ok", chk ("A2", "a2") "ctx" "ok", chk ("A3", "a3") "ctx" "ok"],
    attestations := [attRes implΔ "sig-ok", attOrg implΔ "release-manager" "sig-ok"] }

theorem relΔ_passes : releaseGate c₀ relΔ = true := by decide

/-- Non-vacuity (F1-RV-02): legitimate baseline evidence — older tool versions, baseline
requirement revision — is usable: the delta gate accepts the request carrying it and the
evidence is PROVED for the baseline version. -/
theorem baseline_evidence_usable :
    evBase.binding ≠ genBinding specΔ implΔ ∧ evBase ∈ reqΔ.baselineEvidence ∧
      gate c₀ reqΔ = true ∧ evidenceVerdict c₀ specΔ base₀ p₁ evBase = .proved := by
  decide

/-- Non-vacuity: sound checkers exist for which the proof gate and the release gate accept
a request, in full and in delta mode. -/
theorem gates_satisfiable :
    ∃ (σ : Interp) (c : Checkers), CheckersSound σ c ∧
      (∃ rr : ReleaseRequest, rr.proof.spec.mode = .full ∧ gate c rr.proof = true ∧
        releaseGate c rr = true) ∧
      (∃ rr : ReleaseRequest, rr.proof.spec.mode = .delta ∧ gate c rr.proof = true ∧
        releaseGate c rr = true) :=
  ⟨σ₀, c₀, c₀_sound, ⟨rel₀, rfl, req₀_passes, rel₀_passes⟩, ⟨relΔ, rfl, reqΔ_passes, relΔ_passes⟩⟩

end Flowtract.Examples
