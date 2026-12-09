import Flowtract.Gate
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

/-! ## Fixtures: a sound checker set and its interpretation (non-vacuity of RV-02) -/

def c₀ : Checkers where
  kernel _ st _ prf := (st == "d1" && prf == "π1") || (st == "d2" && prf == "π2")
  audit prf := prf != "πunaudited"
  counterexample _ st _ w := w == "cex" && st == "bad"
  satWitness _ _ d := d == "w"
  satRefutation _ _ _ := false
  preservation _ _ _ st prf := st == "ps" && prf == "πp"
  preservationCex _ _ _ _ _ := false
  exact _ b := b == "base"
  dataCheck s _ d :=
    if s == "s1" then (if d == "ok" then some true else none)
    else (if d == "ng" then some false else none)

def σ₀ : Interp where
  holds _ st _ := st = "d1" ∨ st = "d2"
  sat _ _ := True
  weaken _ _ _ _ _ h := h
  preservedModel _ _ _ st := st = "ps"
  exact _ b := b = "base"
  holdsOn s _ := s = "s1"

theorem c₀_sound : CheckersSound σ₀ c₀ where
  kernel := by
    intro _ st _ prf hk _
    simp only [c₀, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hk
    rcases hk with ⟨h, _⟩ | ⟨h, _⟩
    · exact Or.inl h
    · exact Or.inr h
  counterexample := by
    intro _ st _ w h hh
    simp only [c₀, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.2] at hh
    rcases hh with hh | hh <;> exact absurd hh (by decide)
  satWitness := fun _ _ _ _ => trivial
  satRefutation := by intro _ _ _ h; simp [c₀] at h
  preservation := by
    intro _ _ _ st prf h _
    simp only [c₀, Bool.and_eq_true, beq_iff_eq] at h
    exact h.1
  preservationCex := by intro _ _ _ _ _ h; simp [c₀] at h
  exact := by intro _ b h; show b = "base"; simpa [c₀] using h
  dataPass := by
    intro s a d h
    show s = "s1"
    by_cases hs : s = "s1"
    · exact hs
    · simp [c₀, hs] at h
  dataFail := by
    intro s a d h hh
    have hh' : s = "s1" := hh
    subst hh'
    simp [c₀] at h

def impl₀ : ImplIdentity :=
  { implCommit := "c1", baselineCommit := none, closure := [("mart.sales", "h1")],
    configuration := "cfg", semanticsVersion := "sem-0.4", toolVersions := [("lean", "4.36.0")] }

def p₁ : PropSpec :=
  { id := "P1", kind := .post, statement := "d1", localAssumptions := [("A2", "a2")] }

def spec₀ : SpecIdentity :=
  { target := "mart.sales", reqCommit := "r1", mode := .full, propositions := [p₁],
    commonAssumptions := [("A1", "a1")], observationScope := none, preservationStatement := none }

def ev₀ : ProofEvidence :=
  { key := ("P1", .post), statement := "d1", impl := impl₀,
    artifact := .proof "π1" [("A1", "a1")], approvedSat := .witness "w", usedSat := .witness "w" }

def req₀ : Request :=
  { target := "mart.sales", spec := spec₀, approval := some ⟨"owner", spec₀⟩, impl := impl₀,
    evidence := [ev₀], preservation := [] }

/-- Non-vacuity: the proof gate can pass. -/
theorem req₀_passes : gate c₀ req₀ = true := by decide

/-- RV-02: from the passing gate and sound checkers, the mathematical statement and the
satisfiability of the approved assumptions (table-wide `A1` ∪ proposition-specific `A2`,
Q-05) follow. -/
example : σ₀.holds impl₀ "d1" [("A1", "a1"), ("A2", "a2")] ∧
    σ₀.sat impl₀ [("A1", "a1"), ("A2", "a2")] :=
  (gate_semantic_sound σ₀ c₀ c₀_sound (gate c₀) (gate_isSound c₀) req₀ req₀_passes).2.1 p₁
    (List.mem_singleton.2 rfl)

def rel₀ : ReleaseRequest :=
  { proof := req₀, snapshot := "s1",
    checks := [⟨("A1", "a1"), "s1", "ok"⟩, ⟨("A2", "a2"), "s1", "ok"⟩],
    residualChecksPassed := true, orgPolicyApproved := true }

theorem rel₀_passes : releaseGate c₀ rel₀ = true := by decide

/-! ## RV-01 — preservation is a mandatory gate condition in delta / equivalence -/

def deltaSpecV03 : V03.SpecIdentity := { V03.exSpec with mode := .delta }

/-- Before: v0.3 accepts a delta-mode request with no baseline and no preservation. -/
def rv01ReqV03 : V03.Request := { V03.exRequest with spec := deltaSpecV03, approval := some ⟨"owner", deltaSpecV03⟩ }

theorem rv01_before : V03.gate rv01ReqV03 = true := by decide

def implΔ : ImplIdentity := { impl₀ with baselineCommit := some "base" }
def specΔ : SpecIdentity :=
  { spec₀ with mode := .delta, observationScope := some "scope", preservationStatement := some "ps" }
def presΔ : PreservationEvidence :=
  { impl := implΔ, baseline := "base", scope := "scope", statement := "ps",
    artifact := .proof "πp" [] }
def reqΔ : Request :=
  { target := "mart.sales", spec := specΔ, approval := some ⟨"owner", specΔ⟩, impl := implΔ,
    evidence := [{ ev₀ with impl := implΔ }], preservation := [presΔ] }

/-- After: with baseline, scope, statement, exactness and preservation proof it passes ... -/
theorem rv01_after_complete : gate c₀ reqΔ = true := by decide

def specΔnoStmt : SpecIdentity := { specΔ with preservationStatement := none }
def reqΔnoPres : Request := { reqΔ with preservation := [] }
def reqΔnoBase : Request := { reqΔ with impl := impl₀, evidence := [ev₀] }
def reqΔnoStmt : Request := { reqΔ with spec := specΔnoStmt, approval := some ⟨"owner", specΔnoStmt⟩ }

/-- ... and fails without the preservation proof, without baseline, without statement. -/
theorem rv01_after :
    gate c₀ reqΔnoPres = false ∧ gate c₀ reqΔnoBase = false ∧ gate c₀ reqΔnoStmt = false := by
  decide

/-- Equivalence mode with no required propositions still requires preservation. -/
def specEq : SpecIdentity := { specΔ with mode := .equivalence, propositions := [] }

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
    evidenceVerdict c₀ impl₀ spec₀ p₁ { ev₀ with artifact := .proof "πunaudited" [] } = .error := by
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
example : evidenceVerdict c₀ impl₀ spec₀ p₁
    { ev₀ with artifact := .proof "π1" [("A9", "a9")] } = .conditional := by decide

/-! ## RV-04 — change vs. retirement -/

/-- Before: v0.3 accepts deleting `P2` with a *modify* record, and ignores a record
(`add P3`) that has no effect on the transition. -/
theorem rv04_before :
    V03.Repository.checkTransition [V03.Repository.p1, V03.Repository.p2] [V03.Repository.p1]
      [⟨.modify, "P2", some "d2'", "owner"⟩] = true ∧
    V03.Repository.checkTransition [V03.Repository.p1] [V03.Repository.p1]
      [⟨.add, "P3", some "d3", "owner"⟩] = true := by decide

open Repository in
/-- After: both are rejected; so are records of another table or base version. -/
theorem rv04_after :
    checkTransition (tr [p1, p2] [p1] [chg .modify "P2" (some "d2") (some "d2'")]) = false ∧
    checkTransition (tr [p1] [p1] [chg .add "P3" none (some "d3")]) = false ∧
    checkTransition (tr [p1, p2] [p1] [{ chg .retire "P2" (some "d2") none with
      table := "mart.other" }]) = false ∧
    checkTransition (tr [p1, p2] [p1] [chg .retire "P2" (some "d2") none]) = true := by decide

/-! ## RV-05 — over-approximation and equivalence -/

/-- Before: v0.3 accepts equivalence mode without any condition on semantic exactness
(indeed without any preservation evidence at all). -/
def eqSpecV03 : V03.SpecIdentity := { V03.exSpec with mode := .equivalence }

theorem rv05_before :
    V03.gate { V03.exRequest with spec := eqSpecV03, approval := some ⟨"owner", eqSpecV03⟩ } = true := by
  decide

def implOther : ImplIdentity := { implΔ with baselineCommit := some "other" }
def reqInexact : Request := { reqΔ with impl := implOther, evidence := [{ ev₀ with impl := implOther }], preservation := [{ presΔ with impl := implOther, baseline := "other" }] }

/-- The semantic reason: equal over-approximating models, conforming engines, different
engine behaviour (`Delta.overapprox_equiv_not_real`). After: delta / equivalence needs an
exactness certificate (rejected here for a baseline outside the exactness table), and
preservation transfers to the engine under exactness (`preserves_real_of_exact`). -/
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
  { name := n, kind := k, aliases := al, declaredDeps := deps, sqlRefs := refs }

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
    counterexample := fun _ st _ w => w == "cex" && st == "d1"
    dataCheck := fun _ _ d => if d == "ok" then some true else if d == "ng" then some false else none }

def cexEv : ProofEvidence := { ev₀ with artifact := .counterexample "cex" }
def conflictChecks : List CheckRecord := [⟨("A1", "a1"), "s1", "ok"⟩, ⟨("A1", "a1"), "s1", "ng"⟩, ⟨("A2", "a2"), "s1", "ok"⟩]

/-- After: both conflicts are rejected. -/
theorem rv07_after :
    gate cBad { req₀ with evidence := [ev₀, cexEv] } = false ∧
    releaseGate c₀ { rel₀ with checks := conflictChecks } = false ∧
    releaseGate cBad { rel₀ with checks := conflictChecks } = false := by decide

/-- And such a checker set cannot be sound for any interpretation. -/
theorem rv07_conflict_unsound (σ : Interp) : ¬ CheckersSound σ cBad := by
  have h₁ : evidenceVerdict cBad impl₀ spec₀ p₁ ev₀ = .proved := by decide
  have h₂ : evidenceVerdict cBad impl₀ spec₀ p₁ cexEv = .refuted := by decide
  exact conflict_implies_unsound σ cBad h₁ h₂

end Flowtract.Regression
