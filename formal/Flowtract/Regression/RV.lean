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

def p₁ : PropSpec :=
  { id := "P1", kind := .post, statement := "d1", localAssumptions := [("A2", "a2")] }
def p₂ : PropSpec :=
  { id := "P2", kind := .success, statement := "d2", localAssumptions := [] }

open Dependency in
def g₀ : Graph :=
  { nodes := [{ name := "mart.sales", kind := .table, aliases := [], declaredDeps := ["stg.orders"], sqlRefs := ["stg.orders"], sqlDigest := "h1" },
              { name := "stg.orders", kind := .view, aliases := [], declaredDeps := ["raw.orders"], sqlRefs := ["raw.orders"], sqlDigest := "h0" }],
    sources := ["raw.orders"] }

def addP₁ : Repository.Change :=
  { table := "mart.sales", baseVersion := "r0", kind := .add, key := p₁.key, old := none, new := some p₁, approver := "owner" }

def c₀ : Checkers where
  kernel _ st _ prf := (st == "d1" && prf == "π1") || (st == "d2" && prf == "π2")
  audit prf := prf != "πunaudited"
  counterexample _ st _ w := w == "cex" && st == "bad"
  satWitness _ _ d := d == "w"
  satRefutation _ _ _ := false
  preservation _ _ _ st _ prf := st == "ps" && prf == "πp"
  preservationCex _ _ _ _ _ _ := false
  exact _ b := b == "base"
  dataCheck s _ d :=
    if s == "s1" then (if d == "ok" then some true else none)
    else (if d == "ng" then some false else none)
  graph d := if d == "art" then some g₀ else none
  reqStore cm t :=
    if t != "mart.sales" then none
    else if cm == "r0" then some ⟨[], [("A1", "a1")]⟩
    else if cm == "r1" then some ⟨[p₁], [("A1", "a1")]⟩
    else if cm == "r2" then some ⟨[p₁, p₂], [("A1", "a1")]⟩
    else none
  reqLog b h t := if b == "r0" && h == "r1" && t == "mart.sales" then some [addP₁] else none
  policy t := if t == "mart.sales" then some ⟨["regression-suite"], ["release-manager"]⟩ else none
  attestation a := if a.record == "sig-ok" then some true else if a.record == "sig-ng" then some false else none

def σ₀ : Interp where
  holds _ st _ := st = "d1" ∨ st = "d2"
  sat _ _ := True
  weaken _ _ _ _ _ h := h
  preservedModel _ _ _ st _ := st = "ps"
  presWeaken _ _ _ _ _ _ _ h := h
  exact _ b := b = "base"
  holdsOn s _ := s = "s1"
  attested a := a.record = "sig-ok"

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
    intro _ _ _ st _ prf h _
    simp only [c₀, Bool.and_eq_true, beq_iff_eq] at h
    exact h.1
  preservationCex := by intro _ _ _ _ _ _ h; simp [c₀] at h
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

def impl₀ : ImplIdentity :=
  { implCommit := "c1", compiledArtifact := "art", baselineCommit := none,
    closure := [("stg.orders", "h0"), ("mart.sales", "h1")],
    configuration := "cfg", semanticsVersion := "sem-0.5", toolVersions := [("lean", "4.36.0")] }

def spec₀ : SpecIdentity :=
  { target := "mart.sales", reqCommit := "r1", baseReqCommit := none, mode := .full,
    propositions := [p₁], commonAssumptions := [("A1", "a1")], observationScope := none,
    preservationStatement := none, preservationAssumptions := [] }

def ev₀ : ProofEvidence :=
  { key := ("P1", .post), statement := "d1", impl := impl₀,
    artifact := .proof "π1" [("A1", "a1")], approvedSat := .witness "w", usedSat := .witness "w" }

def order₀ : List String := ["stg.orders", "mart.sales"]

def req₀ : Request :=
  { target := "mart.sales", spec := spec₀, approval := some ⟨"owner", spec₀⟩, impl := impl₀,
    closureOrder := order₀, evidence := [ev₀], preservation := [] }

/-- Non-vacuity: the proof gate can pass. -/
theorem req₀_passes : gate c₀ req₀ = true := by decide

/-- RV-02: from the passing gate and sound checkers, the mathematical statement and the
satisfiability of the approved assumptions (table-wide `A1` ∪ proposition-specific `A2`,
Q-05) follow. -/
example : σ₀.holds impl₀ "d1" [("A1", "a1"), ("A2", "a2")] ∧
    σ₀.sat impl₀ [("A1", "a1"), ("A2", "a2")] :=
  (gate_semantic_sound σ₀ c₀ c₀_sound (gate c₀) (gate_isSound c₀) req₀ req₀_passes).2.1 p₁
    (List.mem_singleton.2 rfl)

def attRes (i : ImplIdentity) (sig : Digest) : Attestation :=
  { kind := .residual "regression-suite", issuer := "ci", subject := i, snapshot := "s1", context := "ctx", record := sig }
def attOrg (i : ImplIdentity) (issuer sig : String) : Attestation :=
  { kind := .orgApproval, issuer := issuer, subject := i, snapshot := "s1", context := "ctx", record := sig }

def rel₀ : ReleaseRequest :=
  { proof := req₀, snapshot := "s1", context := "ctx",
    checks := [⟨("A1", "a1"), "s1", "ok"⟩, ⟨("A2", "a2"), "s1", "ok"⟩],
    attestations := [attRes impl₀ "sig-ok", attOrg impl₀ "release-manager" "sig-ok"] }

theorem rel₀_passes : releaseGate c₀ rel₀ = true := by decide

/-! ## RV-01 — preservation is a mandatory gate condition in delta / equivalence -/

def deltaSpecV03 : V03.SpecIdentity := { V03.exSpec with mode := .delta }

/-- Before: v0.3 accepts a delta-mode request with no baseline and no preservation. -/
def rv01ReqV03 : V03.Request := { V03.exRequest with spec := deltaSpecV03, approval := some ⟨"owner", deltaSpecV03⟩ }

theorem rv01_before : V03.gate rv01ReqV03 = true := by decide

def implΔ : ImplIdentity := { impl₀ with baselineCommit := some "base" }
def specΔ : SpecIdentity := { spec₀ with mode := .delta, baseReqCommit := some "r0", observationScope := some "scope", preservationStatement := some "ps", preservationAssumptions := [("A3", "a3")] }
def presΔ : PreservationEvidence :=
  { impl := implΔ, baseline := "base", scope := "scope", statement := "ps",
    artifact := .proof "πp" [("A3", "a3")], approvedSat := .witness "w", usedSat := .witness "w" }
def reqΔ : Request :=
  { target := "mart.sales", spec := specΔ, approval := some ⟨"owner", specΔ⟩, impl := implΔ,
    closureOrder := order₀, evidence := [{ ev₀ with impl := implΔ }], preservation := [presΔ] }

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
