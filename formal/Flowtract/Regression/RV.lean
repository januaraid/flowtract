import Flowtract.Regression.Fixtures
import Flowtract.Dependency
import Flowtract.Repository
import Flowtract.Delta
import Flowtract.Regression.V03

/-!
# Flowtract.Regression.RV — first independent review, RV-01 .. RV-07

For each finding: a **before** example evaluated on the frozen v0.3 definitions
(`Flowtract.V03`, review target `2d47d36`) showing the defect, and an **after** example /
theorem on the current definitions showing the rejection. All machine-checked.
-/

namespace Flowtract.Regression

open Flowtract

/-- RV-02 non-vacuity (fixtures in `Regression.Fixtures`): from the passing gate and the
proved-sound checkers, the generated goal for `P1` under its approved assumptions
(table-wide `A1` ∪ proposition-specific `A2`, Q-05) denotes a true statement. -/
example : (genGoal spec₀ impl₀.version p₁ [("A1", "a1"), ("A2", "a2")]).denote σ₀.E :=
  ((gate_semantic_sound σ₀ c₀ c₀_sound (gate c₀) (gate_isSound c₀) req₀ req₀_passes).2.1 p₁
    (List.mem_singleton.2 rfl)).1

/-! ## RV-01 — preservation is a mandatory gate condition in delta / equivalence -/

def deltaSpecV03 : V03.SpecIdentity := { V03.exSpec with mode := .delta }

/-- Before: v0.3 accepts a delta-mode request with no baseline and no preservation. -/
def rv01ReqV03 : V03.Request := { V03.exRequest with spec := deltaSpecV03, approval := some ⟨"owner", deltaSpecV03⟩ }

theorem rv01_before : V03.gate rv01ReqV03 = true := by decide

/-- After: with baseline, scope, statement, exactness and preservation proof it passes ... -/
theorem rv01_after_complete : gate c₀ reqΔ = true := reqΔ_passes

def specΔnoStmt : SpecIdentity := { specΔ with preservationStatement := none }
def reqΔnoPres : Request := { reqΔ with preservation := [] }
def reqΔnoBase : Request := { reqΔ with impl := impl₀, evidence := [ev₀] }
def reqΔnoStmt : Request := { reqΔ with spec := specΔnoStmt, approval := some ⟨"owner", specΔnoStmt⟩ }

/-- ... and fails without the preservation proof, without baseline, without statement. -/
theorem rv01_after :
    gate c₀ reqΔnoPres = false ∧ gate c₀ reqΔnoBase = false ∧ gate c₀ reqΔnoStmt = false := by
  decide

/-- Equivalence mode with no required propositions still requires preservation. -/
def specEq : SpecIdentity := { specΔ with mode := .equivalence, baseReqCommit := some "r1", propositions := [] }

def reqEq : Request := { reqΔ with spec := specEq, approval := some ⟨"owner", specEq⟩, evidence := [] }

theorem rv01_equivalence :
    gate c₀ reqEq = true ∧ gate c₀ { reqEq with preservation := [] } = false := by decide

/-! ## RV-02 — verdicts are recomputed from artifacts by checkers -/

/-- Before: v0.3 trusts the reported audit flags; a "proof" `"forged"` passes. -/
def forgedV03 : V03.ProofEvidence := { V03.exEvidence with attempt := .proof "d1" [("A1", "a1")] ⟨true, true, true, true⟩ }

theorem rv02_before : V03.gate { V03.exRequest with evidence := [forgedV03] } = true := by decide

/-- After: the same claim with an artifact the kernel checker does not accept fails, and
a proof that fails the axiom audit fails too. -/
def forged : ProofEvidence := { ev₀ with artifact := .proof "forged" [("A1", "a1")] }

theorem rv02_after :
    gate c₀ { req₀ with evidence := [forged] } = false ∧
    evidenceVerdict c₀ spec₀ impl₀.version p₁ { ev₀ with artifact := .proof "πunaudited" [("A1", "a1")] } = .error := by
  decide

/-! ## RV-03 — satisfiability of the used set vs. the approved set -/

/-- Before: v0.3 has one satisfiability flag; a witness for the (empty) used set makes a
proof PROVED although the approved set `A1, A2` was never shown satisfiable. -/
theorem rv03_before :
    V03.classify "d1" [("A1", "a1"), ("A2", "a2")] .witnessed (.proof "d1" [] V03.okAudit)
      = .proved := by decide

/-- After: approved-set satisfiability is separate; unchecked → UNKNOWN, contradictory →
INVALID_ASSUMPTIONS, and the gate rejects both. -/
theorem rv03_after :
    classify (.proof true true true .unchecked .witnessed) = .unknown ∧
    classify (.proof true true true .contradictory .witnessed) = .invalidAssumptions ∧
    gate c₀ { req₀ with evidence := [{ ev₀ with approvedSat := .none }] } = false := by decide

/-- After: an unapproved but satisfiable assumption gives CONDITIONAL (Q-10), never PROVED. -/
def evA9 : ProofEvidence := { ev₀ with goal := genGoal spec₀ impl₀.version p₁ [("A9", "a9")], artifact := .proof "π1" [("A9", "a9")] }

example : evidenceVerdict c₀ spec₀ impl₀.version p₁ evA9 = .conditional := by decide

/-! ## RV-04 — change vs. retirement -/

/-- Before: v0.3 accepts deleting `P2` with a *modify* record, and ignores a record
(`add P3`) that has no effect on the transition. -/
theorem rv04_before :
    V03.Repository.checkTransition [V03.Repository.p1, V03.Repository.p2] [V03.Repository.p1]
      [⟨.modify, "P2", some "d2'", "owner"⟩] = true ∧
    V03.Repository.checkTransition [V03.Repository.p1] [V03.Repository.p1]
      [⟨.add, "P3", some "d3", "owner"⟩] = true := by decide

def e2' : PropSpec := { Repository.e2 with statement := "d2'" }

open Repository in
/-- After: both are rejected; so are records of another table or base version. -/
theorem rv04_after :
    checkTransition (tr [e1, e2] [e1] [chg .modify e2 (some e2) (some e2')]) = false ∧
    checkTransition (tr [e1] [e1] [chg .add e3 none (some e3)]) = false ∧
    checkTransition (tr [e1, e2] [e1] [{ chg .retire e2 (some e2) none with table := "mart.other" }]) = false ∧
    checkTransition (tr [e1, e2] [e1] [chg .retire e2 (some e2) none]) = true := by decide

/-! ## RV-05 — over-approximation and equivalence -/

/-- Before: v0.3 accepts equivalence mode without any condition on semantic exactness
(indeed without any preservation evidence at all). -/
def eqSpecV03 : V03.SpecIdentity := { V03.exSpec with mode := .equivalence }

theorem rv05_before :
    V03.gate { V03.exRequest with spec := eqSpecV03, approval := some ⟨"owner", eqSpecV03⟩ } = true := by
  decide

def implInexact : ImplIdentity := { implΔ with compiledArtifact := "artBad", closure := [("stg.orders", "h0"), ("mart.sales", "hBad")] }
def reqInexact : Request := { reqΔ with impl := implInexact, evidence := [{ evΔ with goal := genGoal specΔ implInexact.version p₁ [("A1", "a1")] }], preservation := [{ presΔ with goal := genPresGoal specΔ implInexact.version base₀ "scope" "ps" [("A3", "a3")] }] }

/-- The semantic reason: equal over-approximating models, conforming engines, different
engine behaviour (`Delta.overapprox_equiv_not_real`). After (v0.6): delta / equivalence
requires both DAGs in the exact fragment (rejected here: the new `mart.sales` uses checked
addition), and preservation then transfers to conforming, live engines
(`Pipeline.dag_preservation_transfer`, `Gate.gate_real_preservation`). -/
theorem rv05_after :
    (Preserves (fun _ => True) overModel id overModel id ∧
      ¬ Preserves (fun _ => True) engineOld id engineNew id) ∧
    gate c₀ reqInexact = false :=
  ⟨⟨overapprox_equiv_not_real.1, overapprox_equiv_not_real.2.2.2.1⟩, by decide⟩

/-! ## RV-06 — cycles, duplicates, ambiguous references, self-reference -/

def cycA : V03.Dependency.Node := { name := "a", declaredDeps := ["b"], sqlRefs := ["b"] }
def cycB : V03.Dependency.Node := { name := "b", declaredDeps := ["a"], sqlRefs := ["a"] }
def dupStg1 : V03.Dependency.Node :=
  { name := "stg", declaredDeps := ["raw"], sqlRefs := ["raw"] }
def dupStg2 : V03.Dependency.Node :=
  { name := "stg", declaredDeps := ["secret"], sqlRefs := ["secret"] }
def martV03 : V03.Dependency.Node := { name := "mart", declaredDeps := ["stg"], sqlRefs := ["stg"] }
def selfV03 : V03.Dependency.Node :=
  { name := "mart", declaredDeps := ["mart"], sqlRefs := ["mart"] }

def dupSpecV03 : V03.SpecIdentity := { V03.exSpec with propositions := [("P1", "d1"), ("P1", "d1")] }
def gCycV03 : V03.Dependency.Graph := { nodes := [cycA, cycB], sources := [] }
def gDupV03 : V03.Dependency.Graph := { nodes := [martV03, dupStg1, dupStg2], sources := ["raw"] }
def gSelfV03 : V03.Dependency.Graph := { nodes := [selfV03], sources := [] }

/-- Before: v0.3 accepts a cycle, a duplicated node name hiding an undeclared dependency
(`secret` is neither node nor source), a self-dependency of a plain table, and duplicate
proposition ids. -/
theorem rv06_before :
    V03.Dependency.checkClosure gCycV03 "a" ["a", "b"] = true ∧
    V03.Dependency.checkClosure gDupV03 "mart" ["mart", "stg"] = true ∧
    V03.Dependency.checkClosure gSelfV03 "mart" ["mart"] = true ∧
    V03.gate { V03.exRequest with spec := dupSpecV03, approval := some ⟨"owner", dupSpecV03⟩ } = true := by
  decide

open Dependency in
def nd (n : String) (k : NodeKind) (al deps refs : List String) : Node :=
  { name := n, kind := k, aliases := al, declaredDeps := deps, sqlRefs := refs, sqlDigest := "h" }

open Dependency in
def gCyc : Graph := { nodes := [nd "a" .table [] ["b"] ["b"], nd "b" .table [] ["a"] ["a"]], sources := [] }
open Dependency in
def gDup : Graph := { nodes := [nd "mart" .table [] ["stg"] ["stg"], nd "stg" .view [] ["raw"] ["raw"], nd "stg" .view [] ["secret"] ["secret"]], sources := ["raw"] }
open Dependency in
def gSelf : Graph := { nodes := [nd "mart" .table [] ["mart"] ["mart"]], sources := [] }
open Dependency in
def gAmb : Graph := { nodes := [nd "mart" .table [] ["stg.orders"] ["orders"], nd "stg.orders" .view ["orders"] ["raw"] ["raw"], nd "int.orders" .view ["orders"] ["raw"] ["raw"]], sources := ["raw"] }
open Dependency in
def gInc : Graph := { nodes := [nd "mart" .incremental [] ["stg"] ["stg", "mart"], nd "stg" .view [] ["raw"] ["raw"]], sources := ["raw"] }
def dupSpec : SpecIdentity := { spec₀ with propositions := [p₁, p₁] }

open Dependency in
/-- After: all are rejected, including an ambiguous alias (`orders` denotes two nodes);
an incremental self-reference as state is accepted. -/
theorem rv06_after :
    checkClosure gCyc "a" ["b", "a"] = false ∧
    checkClosure gCyc "a" ["a", "b"] = false ∧
    checkClosure gDup "mart" ["stg", "mart"] = false ∧
    checkClosure gSelf "mart" ["mart"] = false ∧
    checkClosure gAmb "mart" ["stg.orders", "int.orders", "mart"] = false ∧
    checkClosure gInc "mart" ["stg", "mart"] = true ∧
    gate c₀ { req₀ with spec := dupSpec, approval := some ⟨"owner", dupSpec⟩ } = false := by decide

/-! ## RV-07 — conflicting evidence -/

def cexV03 : V03.ProofEvidence := { V03.exEvidence with attempt := .counterexample true }

/-- Before: v0.3 accepts a request whose evidence contains both a checked proof and a
validated counterexample, and a release whose checks for the same assumption and
snapshot both pass and fail. -/
theorem rv07_before :
    V03.gate { V03.exRequest with evidence := [V03.exEvidence, cexV03] } = true ∧
    V03.releaseGate { V03.exRelease with checks := [⟨"A1", "a1", "s1", true⟩, ⟨"A1", "a1", "s1", false⟩] } = true := by
  decide

/-- A checker set that (wrongly) validates a counterexample to `d1` and a failing data
check: exactly the situation conflict detection must survive. -/
def cBad : Checkers :=
  { c₀ with
    counterexample := fun g w => w == "cex" && g.statement == "d1"
    dataCheck := fun _ _ _ d => if d == "ok" then some true else if d == "ng" then some false else none }

def cexEv : ProofEvidence := { ev₀ with artifact := .counterexample "cex", goal := genGoal spec₀ impl₀.version p₁ (spec₀.approvedFor p₁) }
def conflictChecks : List CheckRecord := [chk ("A1", "a1") "ctx" "ok", chk ("A1", "a1") "ctx" "ng", chk ("A2", "a2") "ctx" "ok"]

/-- After: both conflicts are rejected. -/
theorem rv07_after :
    gate cBad { req₀ with evidence := [ev₀, cexEv] } = false ∧
    releaseGate c₀ { rel₀ with checks := conflictChecks } = false ∧
    releaseGate cBad { rel₀ with checks := conflictChecks } = false := by decide

/-- And such a checker set cannot be sound for any interpretation. -/
theorem rv07_conflict_unsound (σ : Interp) : ¬ CheckersSound σ cBad := by
  have h₁ : evidenceVerdict cBad spec₀ impl₀.version p₁ ev₀ = .proved := by decide
  have h₂ : evidenceVerdict cBad spec₀ impl₀.version p₁ cexEv = .refuted := by decide
  exact conflict_implies_unsound σ cBad h₁ h₂

end Flowtract.Regression
