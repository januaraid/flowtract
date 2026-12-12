import Flowtract.Examples.Fixtures
import Flowtract.Report

/-!
# Flowtract.Examples.Refactoring — an equivalence verification of two different pipelines

An equivalence verification that is established for two versions whose pipelines are
**not the same**: the old version computes the target in two stages, the new version is
its inlined refactoring.

* **Old version** (two nodes): `stg := SELECT c0 FROM raw`, `mart := SELECT c0 FROM stg`.
* **New version** (one node): `mart := SELECT c0 FROM raw`.
* **Stated assumption**: the input conforms to the catalog (`raw` has one INT64 column).
* **Observation scope**: column 0 of `mart`.

The chain, every link a theorem of this file or of the specification:

1. `Pipeline.twoStage_equiv` — the two pipelines have the same observed result for every
   conforming input.
2. `goal` — the preservation goal is *generated* from the stated specification and the two
   version identities; the kernel checker of the example world accepts the proof artifact
   for exactly this goal, and that checker is proved sound (`c_sound`), using (1).
3. `refactoring_equivalent` — the equivalence verification is established, and the two
   versions have different closures and different resolved pipelines.

All fixtures (digests, identities, the checker world) are example data, not product
behaviour.
-/

namespace Flowtract.Examples.Refactoring

open Flowtract Flowtract.Sql Flowtract.Pipeline

def resolveR : Digest → Option Query := fun d =>
  if d = "sql:stg" then some qStg else if d = "sql:mart-old" then some qMartOld
  else if d = "sql:mart-new" then some qMartNew else none

/-- The stated assumption: the input conforms to the catalog. -/
def aConf : String × Digest := ("raw-conforms", "assume:raw-conforms")

/-- The preservation statement: column 0 of `mart` is observed. -/
def pd : PresDef := ⟨"mart", "scope:mart-all", [0]⟩

def lib : ReqLib where
  req _ := none
  pres st := if st = "pres:mart" then some pd else none
  assume a := if a = aConf then some ⟨Conforms Pipeline.cat₀⟩ else none

def E : Elab := ⟨env₀, core_consistent, resolveR, lib⟩

def closureOld : List (String × Digest) := [("stg", "sql:stg"), ("mart", "sql:mart-old")]
def closureNew : List (String × Digest) := [("mart", "sql:mart-new")]

open Dependency in
def graphOld : Graph :=
  { nodes := [{ name := "mart", kind := .table, aliases := [], declaredDeps := ["stg"],
                sqlRefs := ["stg"], sqlDigest := "sql:mart-old" },
              { name := "stg", kind := .view, aliases := [], declaredDeps := ["raw"],
                sqlRefs := ["raw"], sqlDigest := "sql:stg" }],
    sources := ["raw"] }

open Dependency in
def graphNew : Graph :=
  { nodes := [{ name := "mart", kind := .table, aliases := [], declaredDeps := ["raw"],
                sqlRefs := ["raw"], sqlDigest := "sql:mart-new" }],
    sources := ["raw"] }

def oldV : VersionIdentity :=
  ⟨"rev:old", "artifact:old", closureOld, "config:1", supportedSemantics⟩

def newV : VersionIdentity :=
  ⟨"rev:new", "artifact:new", closureNew, "config:1", supportedSemantics⟩

def spec : EquivSpec :=
  { target := "mart", specDigest := "equiv:1", assumptions := [aConf],
    observationScope := "scope:mart-all", statement := "pres:mart" }

/-- (2) The generated preservation goal. -/
def goal : Goal := genPresGoal spec newV oldV [aConf]

def c : Checkers where
  kernel g prf := prf == "proof:inlined" && g == goal
  audit _ := true
  counterexample _ _ := false
  satWitness as d := d == "witness:empty-raw" && as.all (· == aConf)
  satRefutation _ _ := false
  resolve := resolveR
  lib := lib
  registry := Registry.core
  catalog _ := Pipeline.cat₀
  graph d := if d == "artifact:old" then some graphOld
    else if d == "artifact:new" then some graphNew else none
  config d := if d == "config:1" then
    some ⟨supportedSemantics, true, supportedDialect, supportedEngine⟩ else none
  conformance a _ := a == aConf
  spec _ _ := none
  equivSpec d t := if d == "equiv:1" && t == "mart" then some spec else none

/-- An observation that is determined by another one is preserved with it. -/
theorem preserves_coarser {I S₁ S₂ O O' : Type} {adm adm' : I → Prop}
    {oldRun : Semantics I S₁} {newRun : Semantics I S₂} {o₁ : S₁ → O} {o₂ : S₂ → O}
    {o₁' : S₁ → O'} {o₂' : S₂ → O'} (hadm : ∀ i, adm' i → adm i)
    (hobs : ∀ s s', o₁ s = o₂ s' → o₁' s = o₂' s')
    (h : Preserves adm oldRun o₁ newRun o₂) : Preserves adm' oldRun o₁' newRun o₂' := by
  intro i hi o
  constructor
  · rintro ⟨os, hr, rfl⟩
    obtain ⟨os', hr', hm⟩ := (h i (hadm i hi) (os.map o₁)).1 ⟨os, hr, rfl⟩
    refine ⟨os', hr', ?_⟩
    cases os <;> cases os' <;> simp only [Outcome.map, Outcome.success.injEq, reduceCtorEq] at hm ⊢
    exact (hobs _ _ hm.symm).symm
  · rintro ⟨os', hr', rfl⟩
    obtain ⟨os, hr, hm⟩ := (h i (hadm i hi) (os'.map o₂)).2 ⟨os', hr', rfl⟩
    refine ⟨os, hr, ?_⟩
    cases os <;> cases os' <;> simp only [Outcome.map, Outcome.success.injEq, reduceCtorEq] at hm ⊢
    exact hobs _ _ hm

/-- Tables with the same rows as bags have the same observation of the stated columns. -/
theorem presObs_of_bagObs (t t' : Table) (h : bagObs t = bagObs t') :
    presObs pd t = presObs pd t' :=
  presObs_permInv pd t t' (List.perm_iff_count.2 fun r => congrFun h r)

theorem asDenote_conforms (db : Database) (h : asDenote E [aConf] db) :
    Conforms Pipeline.cat₀ db := by
  obtain ⟨d, hd, hp⟩ := h aConf (by simp)
  have hd' : d = ⟨Conforms Pipeline.cat₀⟩ := by simpa [E, lib] using hd.symm
  subst hd'
  exact hp

theorem nodes_old : pipelineNodes resolveR closureOld = some oldDag := by decide

theorem nodes_new : pipelineNodes resolveR closureNew = some newDag := by decide

/-- The checkers of the example world are sound: the kernel checker accepts a proof only
for the generated goal, whose meaning is established by `Pipeline.twoStage_equiv`. -/
theorem c_sound : CheckersSound E c where
  kernel := by
    intro g prf hk _
    simp only [c, Bool.and_eq_true, beq_iff_eq] at hk
    obtain ⟨_, rfl⟩ := hk
    show Goal.denote E goal
    simp only [Goal.denote, goal, genPresGoal]
    refine ⟨pd, oldV, "scope:mart-all", dagSem (srcSem env₀) newDag "mart",
      dagSem (srcSem env₀) oldDag "mart", rfl, rfl, by simp [E, lib, spec], rfl, rfl,
      by simp [versionSem, E, newV, spec, nodes_new],
      by simp [versionSem, E, oldV, spec, nodes_old], ?_⟩
    exact preserves_coarser asDenote_conforms presObs_of_bagObs
      (twoStage_equiv env₀ core_consistent)
  counterexample := by intro _ _ h; simp [c] at h
  satWitness := by
    intro as d h
    simp only [c, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
    refine ⟨fun t => if t = "raw" then some [] else none, fun a ha => ?_⟩
    rw [h.2 a ha]
    refine ⟨⟨Conforms Pipeline.cat₀⟩, by simp [E, lib], ?_⟩
    intro t s hs
    simp only [Pipeline.cat₀] at hs
    split at hs
    · rename_i ht
      subst ht
      exact ⟨[], by simp, fun _ hr => by cases hr⟩
    · cases hs
  satRefutation := by intro _ _ h; simp [c] at h
  resolve := rfl
  lib := rfl
  registry := rfl
  conformance := by
    intro a art h d hd db hp
    have ha : a = aConf := by simpa [c] using h
    subst ha
    have hd' : d = ⟨Conforms Pipeline.cat₀⟩ := by simpa [E, lib] using hd.symm
    subst hd'
    exact hp

def evidence : PreservationEvidence :=
  { binding := genEquivBinding spec [("lean", "4.36.0")],
    goal := goal, artifact := .proof "proof:inlined" [aConf],
    statedSat := .witness "witness:empty-raw", usedSat := .witness "witness:empty-raw" }

def request : EquivRequest :=
  { target := "mart", spec := spec, old := oldV, new := newV,
    toolVersions := [("lean", "4.36.0")], oldClosureOrder := ["stg", "mart"],
    newClosureOrder := ["mart"], evidence := [evidence] }

/-- (3) **The equivalence verification of the two-stage pipeline and its inlined
refactoring is established**, by checkers that are sound, and the two versions are
different pipelines: their closures and their resolved queries differ. -/
theorem refactoring_equivalent :
    CheckersSound E c ∧ equivalent c request = true ∧
    (mkEquivReport c request).observedColumns = some [0] ∧
    oldV.closure ≠ newV.closure ∧
    pipelineNodes resolveR oldV.closure = some oldDag ∧
    pipelineNodes resolveR newV.closure = some newDag ∧ oldDag ≠ newDag :=
  ⟨c_sound, by decide, by decide, by decide, by decide, by decide, by decide⟩

end Flowtract.Examples.Refactoring
