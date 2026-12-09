import Flowtract.Sql.Lowering
import Flowtract.Gate
import Flowtract.Delta

/-!
# Flowtract.Pipeline — from implementation identity to pipeline semantics (N-02, RV-09)

* `RunDag`: composed semantics of a dependency closure executed in its topological
  order. Each node reads the current database and writes its output under its own name.
  An incremental node that reads its own name sees the **previous state** of its target
  (RV-06 state reference) because the write happens after the read. A failing or
  diverging node aborts the run (no partial result is observable).
* `pipelineNodes`: the closure recorded in `ImplIdentity.closure` (node names and
  compiled-SQL digests, bound to the checked compiled graph by the gate, RV-09) mapped
  to resolved queries by a trusted `Resolver` (GoogleSQL resolution of the compiled
  SQL; external obligation).
* `implSemantics`: the source semantics of the implementation identity for a target.
* `runDag_lower` / `dagLowering_sound`: lowering every node preserves the composed
  semantics (proved from `Sql.lowerQ_sound`).
* `runDag_mono`: node-level conformance implies pipeline-level conformance.
* `pipelineInterp`: an `Interp` whose `holds` is correctness of exactly this semantics,
  so `Gate.gate_semantic_sound` speaks about the pipeline denoted by the identity.
-/

namespace Flowtract.Pipeline

open Flowtract Flowtract.Sql

def setTable (db : Database) (n : String) (t : Table) : Database :=
  fun x => if x = n then some t else db x

inductive RunDag {α : Type} (sem : α → Semantics Database Table) :
    List (String × α) → Database → Outcome Database → Prop
  | nil (db : Database) : RunDag sem [] db (.success db)
  | step {n : String} {a : α} {rest : List (String × α)} {db : Database} {t : Table}
      {o : Outcome Database} :
      sem a db (.success t) → RunDag sem rest (setTable db n t) o → RunDag sem ((n, a) :: rest) db o
  | fail {n : String} {a : α} {rest : List (String × α)} {db : Database} :
      sem a db .failure → RunDag sem ((n, a) :: rest) db .failure
  | diverge {n : String} {a : α} {rest : List (String × α)} {db : Database} :
      sem a db .divergence → RunDag sem ((n, a) :: rest) db .divergence

/-- Observable result for a target table. -/
def output (target : String) : Outcome Database → Outcome Table
  | .success db =>
    match db target with
    | some t => .success t
    | none => .failure
  | .failure => .failure
  | .divergence => .divergence

def dagSem {α : Type} (sem : α → Semantics Database Table) (nodes : List (String × α))
    (target : String) : Semantics Database Table :=
  fun db o => ∃ o', RunDag sem nodes db o' ∧ output target o' = o

def lowerDag : List (String × Query) → Option (List (String × IR.Plan))
  | [] => some []
  | (n, q) :: rest =>
    match lowerQ q, lowerDag rest with
    | some p, some ps => some ((n, p) :: ps)
    | _, _ => none

theorem runDag_lower (fnSem : FnSem) :
    ∀ (nodes : List (String × Query)) (plans : List (String × IR.Plan)),
      lowerDag nodes = some plans →
      ∀ db o, RunDag (srcSem fnSem) nodes db o ↔ RunDag IR.irSem plans db o
  | [], plans, h, db, o => by
    simp only [lowerDag, Option.some.injEq] at h
    subst h
    constructor <;> intro hr <;> cases hr <;> exact .nil _
  | (n, q) :: rest, plans, h, db, o => by
    cases hq : lowerQ q with
    | none => simp [lowerDag, hq] at h
    | some p =>
      cases hr : lowerDag rest with
      | none => simp [lowerDag, hq, hr] at h
      | some ps =>
        simp only [lowerDag, hq, hr, Option.some.injEq] at h
        subst h
        have hs := lowerQ_sound fnSem q p hq
        have ih := runDag_lower fnSem rest ps hr
        constructor
        · intro hrun
          cases hrun with
          | step hsem hrest => exact .step ((hs _ _).1 hsem) ((ih _ _).1 hrest)
          | fail hsem => exact .fail ((hs _ _).1 hsem)
          | diverge hsem => exact .diverge ((hs _ _).1 hsem)
        · intro hrun
          cases hrun with
          | step hsem hrest => exact .step ((hs _ _).2 hsem) ((ih _ _).2 hrest)
          | fail hsem => exact .fail ((hs _ _).2 hsem)
          | diverge hsem => exact .diverge ((hs _ _).2 hsem)

/-- Composition preserves the lowering theorem: the IR pipeline has exactly the
outcomes of the source pipeline. -/
theorem dagLowering_sound (fnSem : FnSem) (nodes : List (String × Query))
    (plans : List (String × IR.Plan)) (h : lowerDag nodes = some plans) (target : String) :
    ∀ db o, dagSem (srcSem fnSem) nodes target db o ↔ dagSem IR.irSem plans target db o := by
  intro db o
  constructor
  · rintro ⟨o', hr, ho⟩
    exact ⟨o', (runDag_lower fnSem nodes plans h db o').1 hr, ho⟩
  · rintro ⟨o', hr, ho⟩
    exact ⟨o', (runDag_lower fnSem nodes plans h db o').2 hr, ho⟩

/-- Node-level conformance lifts to pipeline-level conformance. -/
theorem runDag_mono {α : Type} {s₁ s₂ : α → Semantics Database Table}
    (h : ∀ a db o, s₁ a db o → s₂ a db o) :
    ∀ {nodes : List (String × α)} {db : Database} {o : Outcome Database},
      RunDag s₁ nodes db o → RunDag s₂ nodes db o := by
  intro nodes db o hr
  induction hr with
  | nil db => exact .nil db
  | step hsem _ ih => exact .step (h _ _ _ hsem) ih
  | fail hsem => exact .fail (h _ _ _ hsem)
  | diverge hsem => exact .diverge (h _ _ _ hsem)

/-! ## From implementation identity to semantics -/

/-- Trusted resolution of compiled SQL (by digest) to a resolved query. -/
structure Resolver where
  query : Digest → Option Query

def pipelineNodes (res : Resolver) (i : ImplIdentity) : Option (List (String × Query)) :=
  i.closure.mapM fun nd => (res.query nd.2).map fun q => (nd.1, q)

def implSemantics (fnSem : FnSem) (res : Resolver) (i : ImplIdentity) (target : String) :
    Option (Semantics Database Table) :=
  (pipelineNodes res i).map fun nodes => dagSem (srcSem fnSem) nodes target

/-- The meaning of a statement for an implementation identity: correctness of the
pipeline denoted by that identity. Assumptions are predicates on input databases; an
assumption set is their conjunction. Unresolvable identities make every statement false
(fail closed). -/
def pipelineInterp (fnSem : FnSem) (res : Resolver) (target : String)
    (assumption : String × Digest → Database → Prop)
    (post : Digest → Database → Table → Prop) (requireSuccess : Digest → Bool)
    (baselineSem : Digest → Option (Semantics Database Table)) (obs : Digest → Table → Table)
    (exact : ImplIdentity → Digest → Prop) (holdsOn : Digest → (String × Digest) → Prop)
    (attested : Attestation → Prop) : Interp where
  holds i st as := ∃ sem, implSemantics fnSem res i target = some sem ∧
    Correct sem ⟨fun x => ∀ a ∈ as, assumption a x, post st, requireSuccess st⟩
  sat _ as := ∃ x, ∀ a ∈ as, assumption a x
  weaken := by
    intro i st a b hab ⟨sem, hsem, hc⟩
    exact ⟨sem, hsem, correct_of_stronger_assumptions
      (c := ⟨fun x => ∀ y ∈ a, assumption y x, post st, requireSuccess st⟩)
      (fun x hx y hy => hx y (hab y hy)) rfl rfl hc⟩
  preservedModel i b sc _ as := ∃ sem old, implSemantics fnSem res i target = some sem ∧
    baselineSem b = some old ∧
    Preserves (fun x => ∀ a ∈ as, assumption a x) old (obs sc) sem (obs sc)
  presWeaken := by
    intro i b sc st a a' hab ⟨sem, old, hs, ho, hp⟩
    exact ⟨sem, old, hs, ho, fun x hx => hp x (fun y hy => hx y (hab y hy))⟩
  exact := exact
  holdsOn := holdsOn
  attested := attested

/-! ## Examples -/

def qStg : Query := { source := "raw", select := [.col 0], filter := Cond.not (Cond.isNull (Expr.col 1)) }
def qMart : Query := { source := "stg", select := [.col 0], filter := .const .T }

def res₀ : Resolver := ⟨fun d => if d = "h0" then some qStg else if d = "h1" then some qMart else none⟩

def impl₀ : ImplIdentity :=
  { implCommit := "c1", compiledArtifact := "art", baselineCommit := none,
    closure := [("stg", "h0"), ("mart", "h1")], configuration := "cfg",
    semanticsVersion := "sem", toolVersions := [] }

/-- The identity resolves to a two-node pipeline in closure order. -/
example : pipelineNodes res₀ impl₀ = some [("stg", qStg), ("mart", qMart)] := by decide

/-- An identity whose closure mentions unresolvable SQL has no semantics (fail closed). -/
example : pipelineNodes res₀ { impl₀ with closure := [("stg", "hX")] } = none := by decide

/-- Every node of the example lowers, so the IR pipeline has the same outcomes. -/
example : (lowerDag [("stg", qStg), ("mart", qMart)]).isSome = true := by decide

end Flowtract.Pipeline
