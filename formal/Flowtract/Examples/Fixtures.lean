import Flowtract.Equivalence
import Flowtract.Sql.CoreFns

/-!
# Flowtract.Examples.Fixtures — a small complete world in which the verifications are established

A two-node pipeline `raw.orders → stg.orders → mart.sales` in the exact fragment, a
stated library, a second version of the pipeline, and a checker set `c₀` that is
**proved sound** (`c₀_sound`) for the elaboration `E₀`.

Purpose: **non-vacuity** of the verification theorems. The general theorems of
`Flowtract.Verification` and `Flowtract.Equivalence` are implications from "the
verification accepts"; `verifications_satisfiable` shows that their hypotheses can hold
together (sound checkers, an accepted requirement verification and an accepted
equivalence verification). Rejections are covered by general theorems, not by examples.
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
    if a = ("A1", "a1") then some ⟨Conforms cat₀⟩
    else if a = ("A2", "a2") ∨ a = ("A9", "a9") then some ⟨fun _ => True⟩
    else if a = ("A3", "a3") then some ⟨fun _ => True⟩
    else none

def E₀ : Elab := ⟨env₀, core_consistent, res₀, lib₀⟩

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

def order₀ : List String := ["stg.orders", "mart.sales"]
def closure₀ : List (String × Digest) := [("stg.orders", "h0"), ("mart.sales", "h1")]

/-- The old version of the pipeline, for the equivalence verification. -/
def old₀ : VersionIdentity := ⟨"c0", "art0", closure₀, "cfg", supportedSemantics⟩

/-- Kernel fixture: proofs of post goals for `d1`/`d2`/`d1weak` (trivial postconditions)
whose version resolves, and preservation goals between versions that resolve to the same
pipeline. -/
def postOk (g : Goal) : Bool :=
  g.kind == .post && g.target == "mart.sales" && (pipelineNodes res₀ g.impl.closure).isSome

def presOk (g : Goal) : Bool :=
  g.kind == .preservation && g.statement == "ps" && g.target == "mart.sales" &&
    g.scope == some "scope" &&
    match g.old with
    | some b => (pipelineNodes res₀ g.impl.closure).isSome &&
        pipelineNodes res₀ g.impl.closure == pipelineNodes res₀ b.closure
    | none => false

def spec₀ : SpecIdentity :=
  { target := "mart.sales", specDigest := "r3", propositions := [p₁],
    commonAssumptions := [("A1", "a1")], unformalized := [] }

/-- The stated assumptions of the equivalence verification contain `A1`, which is
certified to imply conformance of the input to the catalog. -/
def equivSpec₀ : EquivSpec :=
  { target := "mart.sales", specDigest := "e1", assumptions := [("A1", "a1"), ("A3", "a3")],
    observationScope := "scope", statement := "ps" }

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
  config d := if d == "cfg" then some ⟨supportedSemantics, true, supportedDialect, supportedEngine⟩
    else if d == "cfgNA" then some ⟨supportedSemantics, false, supportedDialect, supportedEngine⟩
    else none
  conformance a _ := a == ("A1", "a1")
  spec d t := if d == "r3" && t == "mart.sales" then some spec₀ else none
  equivSpec d t := if d == "e1" && t == "mart.sales" then some equivSpec₀ else none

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

theorem c₀_sound : CheckersSound E₀ c₀ where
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
      exact ⟨_, dagSem (srcSem env₀) ns g.target, by simpa [E₀] using hreq, htgt.symm,
        by simp [versionSem, E₀, hns], fun _ _ _ _ => trivial⟩
    · simp only [presOk, Bool.and_eq_true, beq_iff_eq] at hpres
      obtain ⟨⟨⟨⟨hkind, hst⟩, htgt⟩, hsc⟩, hb⟩ := hpres
      cases hbase : g.old with
      | none => rw [hbase] at hb; cases hb
      | some b =>
        rw [hbase] at hb
        simp only [Bool.and_eq_true, beq_iff_eq, Option.isSome_iff_exists] at hb
        obtain ⟨⟨ns, hns⟩, heq⟩ := hb
        unfold Goal.denote
        rw [hkind]
        have hnb : pipelineNodes res₀ b.closure = some ns := heq ▸ hns
        refine ⟨⟨"mart.sales", "scope", [0]⟩, b, "scope", dagSem (srcSem env₀) ns g.target,
          dagSem (srcSem env₀) ns g.target, hbase, hsc, by simp [E₀, lib₀, hst],
          htgt.symm, rfl, by simp [versionSem, E₀, hns], by simp [versionSem, E₀, hnb],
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
  conformance := by
    intro a art h d hd db hp
    have ha : a = ("A1", "a1") := by simpa [c₀] using h
    subst ha
    have hd' : d = ⟨Conforms cat₀⟩ := by simpa [E₀, lib₀] using hd.symm
    subst hd'
    exact hp
/-! ## Requests -/

def impl₀ : ImplIdentity :=
  { implRevision := "c1", compiledArtifact := "art", closure := closure₀,
    configuration := "cfg", semanticsVersion := supportedSemantics, toolVersions := [("lean", "4.36.0")] }

def ev₀ : ProofEvidence :=
  { key := p₁.key, binding := genBinding spec₀ impl₀,
    goal := genGoal spec₀ impl₀.version p₁ [("A1", "a1")],
    artifact := .proof "π1" [("A1", "a1")], statedSat := .witness "w", usedSat := .witness "w" }

def req₀ : Request :=
  { target := "mart.sales", spec := spec₀, impl := impl₀, closureOrder := order₀,
    evidence := [ev₀] }

theorem req₀_passes : verify c₀ req₀ = true := by decide

def pres₀ : PreservationEvidence :=
  { binding := genEquivBinding equivSpec₀ impl₀.toolVersions,
    goal := genPresGoal equivSpec₀ impl₀.version old₀ [("A3", "a3")],
    artifact := .proof "πp" [("A3", "a3")], statedSat := .witness "w", usedSat := .witness "w" }

def equiv₀ : EquivRequest :=
  { target := "mart.sales", spec := equivSpec₀, old := old₀, new := impl₀.version,
    toolVersions := impl₀.toolVersions, oldClosureOrder := order₀, newClosureOrder := order₀,
    evidence := [pres₀] }

theorem equiv₀_passes : equivalent c₀ equiv₀ = true := by decide

/-- Non-vacuity: sound checkers exist for which a requirement verification and an
equivalence verification are established. -/
theorem verifications_satisfiable :
    ∃ (E : Elab) (c : Checkers), CheckersSound E c ∧
      (∃ r : Request, verify c r = true) ∧ (∃ q : EquivRequest, equivalent c q = true) :=
  ⟨E₀, c₀, c₀_sound, ⟨req₀, req₀_passes⟩, ⟨equiv₀, equiv₀_passes⟩⟩

end Flowtract.Examples
