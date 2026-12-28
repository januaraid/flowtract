import Flowtract.Verification
import Flowtract.Verify.Bridge

/-!
# Flowtract.Examples.Fixtures — a small complete world in which the verification is established

A two-node pipeline `raw.orders → stg.orders → mart.sales` in the core, a
stated library, and a checker set `c₀` that is **proved sound** (`c₀_sound`) for the
elaboration `E₀`.

Purpose: **non-vacuity** of the verification theorems. The general theorems of
`Flowtract.Verification` are implications from "the verification accepts";
`verification_satisfiable` shows that their hypotheses can hold together (sound checkers
and an accepted requirement verification). Rejections are covered by general theorems, not
by examples.
-/

namespace Flowtract.Examples

open Flowtract Flowtract.Pipeline
open Flowtract.Verify (Program)
open Flowtract.GoogleSql.Core (Database RunWorld Stage)

def qStg₀ : Stage := .table (.scan "raw.orders") [.int64]
def qMart₀ : Stage := .table (.scan "stg.orders") [.int64]

def res₀ : Digest → Option Stage := fun d =>
  if d = "h0" then some qStg₀ else if d = "h1" then some qMart₀ else none

def cat₀ : Catalog := fun x => if x = "raw.orders" then some [.int64] else none

def db₀ : Database := fun t => if t = "raw.orders" then some [] else none

/-- The model of the pipeline. -/
def P₀ : Program where
  target := "mart.sales"
  inputs := [⟨"raw.orders", [{ name := "amount", type := .int64, mode := .nullable }], .never, false⟩]
  nodes := [("stg.orders", qStg₀), ("mart.sales", qMart₀)]

/-- A run world in which no external call answers. -/
def world₀ : RunWorld := ⟨fun _ => .ofDay 0 (by decide), .plain, fun _ _ _ => .error .external, fun _ => .plain⟩

def lib₀ : ReqLib where
  req st :=
    if st = "d1" then some ⟨"mart.sales", [⟨"amount", .int64⟩], fun _ _ => True⟩ else none
  assume a :=
    if a = ("A1", "a1") then some ⟨.author, ["raw.orders"], .there, fun _ db => db "raw.orders" ≠ none⟩
    else if a = ("A2", "a2") then some ⟨.author, [], .there, fun _ _ => True⟩
    else none

/-- An elaboration in which every implementation means what the code of the model permits. -/
def E₀ : Elab where
  sem w _ _ := some (P₀.outcomes w)
  resolve := res₀
  lib := lib₀
  moment w := ⟨w.day "mart.sales", w.day⟩
  full _ := True

open Dependency in
def g₀ : Graph :=
  { nodes := [{ name := "mart.sales", kind := .table, aliases := [], declaredDeps := ["stg.orders"], sqlRefs := ["stg.orders"], sqlDigest := "h1" },
              { name := "stg.orders", kind := .view, aliases := [], declaredDeps := ["raw.orders"], sqlRefs := ["raw.orders"], sqlDigest := "h0" }],
    sources := ["raw.orders"] }

def p₁ : PropSpec := { id := "P1", kind := .post, statement := "d1", localAssumptions := [("A2", "a2")] }

def order₀ : List String := ["stg.orders", "mart.sales"]
def closure₀ : List (String × Digest) := [("stg.orders", "h0"), ("mart.sales", "h1")]

/-- Kernel fixture: proofs of post goals for `d1` (a trivial postcondition) whose version
resolves. -/
def postOk (g : Goal) : Bool :=
  g.kind == .post && g.target == "mart.sales" && (pipelineNodes res₀ g.impl.closure).isSome

def spec₀ : SpecIdentity :=
  { target := "mart.sales", specDigest := "r3", propositions := [p₁],
    commonAssumptions := [("A1", "a1")], unformalized := [] }

def c₀ : Checkers where
  kernel g prf :=
    prf == "π1" && g.statement == "d1" && postOk g
  audit _ := true
  counterexample _ _ := false
  satWitness as d := d == "w" && as.all fun a => (lib₀.assume a).isSome
  satRefutation _ _ := false
  resolve := res₀
  lib := lib₀
  contracts := []
  semantics := "semantics:example"
  catalog _ := cat₀
  graph d := if d == "art" then some g₀ else none
  outputColumns d t := if d == "art" && t == "mart.sales" then some [⟨"amount", .int64⟩] else none
  config d := if d == "cfg" then some ⟨true, supportedDialect, supportedEngine⟩
    else none
  spec d t := if d == "r3" && t == "mart.sales" then some spec₀ else none

theorem lib₀_assume_db₀ [RunMoment] (a : String × Digest) (d : Premise) (h : lib₀.assume a = some d) :
    d.holds world₀ db₀ := by
  simp only [lib₀] at h
  split at h
  · cases h
    exact ⟨by simp [db₀], by simp [restrictTo, db₀]⟩
  · split at h
    · cases h; exact ⟨nofun, trivial⟩
    · cases h

theorem c₀_sound : CheckersSound E₀ c₀ where
  kernel := by
    intro g prf hk _
    simp only [c₀, Bool.and_eq_true, beq_iff_eq] at hk
    obtain ⟨⟨_, hst⟩, hpost⟩ := hk
    simp only [postOk, Bool.and_eq_true, beq_iff_eq, Option.isSome_iff_exists] at hpost
    obtain ⟨⟨hkind, htgt⟩, -⟩ := hpost
    have hreq : lib₀.req g.statement = some ⟨"mart.sales", [⟨"amount", .int64⟩], fun _ _ => True⟩ := by
      simp [lib₀, hst]
    unfold Goal.denote
    rw [hkind]
    exact ⟨_, hreq, htgt.symm, fun w =>
      ⟨_, rfl, fun _ _ _ _ => trivial⟩⟩
  counterexample := by intro _ _ h; simp [c₀] at h
  satWitness := by
    intro as d h
    simp only [c₀, Bool.and_eq_true, List.all_eq_true, Option.isSome_iff_exists] at h
    refine ⟨world₀, db₀, trivial, fun a ha => ?_⟩
    obtain ⟨d', hd'⟩ := h.2 a ha
    exact ⟨d', hd', @lib₀_assume_db₀ (E₀.moment world₀) a d' hd'⟩
  satRefutation := by intro _ _ h; simp [c₀] at h
  resolve := rfl
  lib := rfl
  meaning _ _ _ _ _ := ⟨_, rfl⟩

/-! ## Requests -/

def impl₀ : ImplIdentity :=
  { implRevision := "c1", compiledArtifact := "art", closure := closure₀,
    configuration := "cfg", semanticsDigest := "semantics:example", toolVersions := [("lean", "4.36.0")] }

def ev₀ : ProofEvidence :=
  { key := p₁.key, binding := genBinding spec₀ impl₀,
    goal := genGoal spec₀ impl₀.version p₁ [("A1", "a1")],
    artifact := .proof "π1" [("A1", "a1")], statedSat := .witness "w", usedSat := .witness "w" }

def req₀ : Request :=
  { target := "mart.sales", spec := spec₀, impl := impl₀, closureOrder := order₀,
    evidence := [ev₀] }

theorem req₀_passes : verify c₀ req₀ = true := by decide

/-- 題名: 例: 検証が成立する依頼を持つ、健全な検査器が存在する（成立の条件は空でない）

Non-vacuity: sound checkers exist for which a requirement verification is
established. -/
theorem verification_satisfiable :
    ∃ (E : Elab) (c : Checkers), CheckersSound E c ∧ ∃ r : Request, verify c r = true :=
  ⟨E₀, c₀, c₀_sound, req₀, req₀_passes⟩

end Flowtract.Examples
