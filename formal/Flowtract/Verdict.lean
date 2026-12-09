/-!
# Flowtract.Verdict — verdict classification (REQ-12, REQ-13, REQ-25, REQ-28, REQ-29)

`classify` maps the *re-validated* result of one obligation attempt to one of the six
verdicts. Inputs are produced by the trusted re-checker (kernel re-check, axiom audit,
counterexample re-evaluation), never copied from an untrusted report (REQ-18, REQ-30).

Owner decision I-01 (2026-12-09): the formal verdict and the satisfaction of assumptions
on real data are independent axes. PROVED means the approved proposition holds for all
admissible inputs under the approved assumptions; data checks of those assumptions are
a condition of the release gate (`Flowtract.Gate.ReleaseValid`), not of the verdict.
Accordingly `classify` takes no data-check input.

CONDITIONAL (re-organized after I-01; proposal Q-10): a kernel-checked proof of the
approved statement whose validity still depends on a condition not yet established as
part of the approved specification, namely
* it uses an assumption outside the approved set (candidate assumption awaiting
  approval, REQ-09 / REQ-29), or
* satisfiability of the assumptions it uses has not been witnessed (REQ-25).

Other rules (proposal; formal-review Q-01..Q-03):
* tool failure → ERROR; construct without formal semantics → UNSUPPORTED;
* timeout or exhausted search → UNKNOWN (a failed search is never a refutation);
* re-validated counterexample → REFUTED; a claimed but invalid counterexample → ERROR;
* proof of a statement other than the approved one → ERROR (REQ-29); audit failure →
  ERROR (REQ-13); contradictory assumptions → ERROR (specification defect, REQ-25).
-/

namespace Flowtract

abbrev Digest := String

inductive Verdict where
  | proved
  | conditional
  | refuted
  | unknown
  | unsupported
  | error
  deriving DecidableEq, Repr

/-- Result of the independent proof audit. -/
structure Audit where
  kernelChecked : Bool
  noSorryOrAdmit : Bool
  onlyAllowedAxioms : Bool
  independentRecheck : Bool
  deriving DecidableEq, Repr

def Audit.ok (a : Audit) : Bool :=
  a.kernelChecked && a.noSorryOrAdmit && a.onlyAllowedAxioms && a.independentRecheck

abbrev AssumptionSet := List (String × Digest)

inductive Attempt where
  /-- `used`: assumptions the checked proof actually depends on. -/
  | proof (statement : Digest) (used : AssumptionSet) (audit : Audit)
  /-- `validated`: admissibility and violation re-evaluated by the trusted evaluator. -/
  | counterexample (validated : Bool)
  | timeout
  | exhausted
  | unsupported
  | toolFailure
  deriving DecidableEq, Repr

inductive SatStatus where
  | witnessed
  | contradictory
  | unchecked
  deriving DecidableEq, Repr

/-- Every assumption used by the proof is an approved one. Using fewer assumptions than
approved is allowed (`Core.Outcome.correct_of_stronger_assumptions`). -/
def withinApproved (approved used : AssumptionSet) : Bool := used.all approved.contains

def classify (approvedStmt : Digest) (approvedAs : AssumptionSet) (sat : SatStatus) :
    Attempt → Verdict
  | .toolFailure => .error
  | .unsupported => .unsupported
  | .timeout => .unknown
  | .exhausted => .unknown
  | .counterexample v => if v then .refuted else .error
  | .proof st used au =>
    if st ≠ approvedStmt then .error
    else if au.ok = false then .error
    else if sat = .contradictory then .error
    else if withinApproved approvedAs used = true ∧ sat = .witnessed then .proved
    else .conditional

theorem classify_proved_iff (stmt : Digest) (as : AssumptionSet) (sat : SatStatus)
    (a : Attempt) :
    classify stmt as sat a = .proved ↔
      ∃ used au, a = .proof stmt used au ∧ au.ok = true ∧
        withinApproved as used = true ∧ sat = .witnessed := by
  cases a with
  | proof st used au =>
    by_cases hst : st = stmt
    · subst hst
      cases hau : au.ok <;> cases hw : withinApproved as used <;> cases sat <;>
        simp [classify, hau, hw] <;>
        first
        | exact ⟨_, _, ⟨rfl, rfl⟩, hau, hw⟩
        | exact ⟨_, _, ⟨rfl, rfl⟩, hau⟩
    · simp [classify, hst]
  | counterexample v => cases v <;> simp [classify]
  | timeout | exhausted | unsupported | toolFailure => simp [classify]

theorem classify_conditional_iff (stmt : Digest) (as : AssumptionSet) (sat : SatStatus)
    (a : Attempt) :
    classify stmt as sat a = .conditional ↔
      ∃ used au, a = .proof stmt used au ∧ au.ok = true ∧ sat ≠ .contradictory ∧
        (withinApproved as used = false ∨ sat = .unchecked) := by
  cases a with
  | proof st used au =>
    by_cases hst : st = stmt
    · subst hst
      cases hau : au.ok <;> cases hw : withinApproved as used <;> cases sat <;>
        simp [classify, hau, hw] <;>
        first
        | exact ⟨_, _, ⟨rfl, rfl⟩, hau, hw⟩
        | exact ⟨_, _, ⟨rfl, rfl⟩, hau⟩
    · simp [classify, hst]
  | counterexample v => cases v <;> simp [classify]
  | timeout | exhausted | unsupported | toolFailure => simp [classify]

theorem classify_refuted_iff (stmt : Digest) (as : AssumptionSet) (sat : SatStatus)
    (a : Attempt) :
    classify stmt as sat a = .refuted ↔ a = .counterexample true := by
  cases a with
  | proof st used au =>
    by_cases hst : st = stmt <;> cases hau : au.ok <;> cases hw : withinApproved as used <;>
      cases sat <;> simp [classify, hst, hau, hw]
  | counterexample v => cases v <;> simp [classify]
  | timeout | exhausted | unsupported | toolFailure => simp [classify]

/-- REQ-28: timeouts and exhausted searches are UNKNOWN, never REFUTED or PROVED. -/
theorem search_failure_unknown (stmt : Digest) (as : AssumptionSet) (sat : SatStatus) :
    classify stmt as sat .timeout = .unknown ∧ classify stmt as sat .exhausted = .unknown :=
  ⟨rfl, rfl⟩

/-- REQ-29: a proof of an altered statement is never PROVED. -/
theorem altered_statement_not_proved (stmt st : Digest) (h : st ≠ stmt) (as : AssumptionSet)
    (sat : SatStatus) (used : AssumptionSet) (au : Audit) :
    classify stmt as sat (.proof st used au) ≠ .proved := by
  simp [classify, h]

/-- REQ-09: a proof that needs an unapproved assumption is at best CONDITIONAL. -/
theorem unapproved_assumption_not_proved (stmt : Digest) (as : AssumptionSet)
    (sat : SatStatus) (used : AssumptionSet) (au : Audit)
    (h : withinApproved as used = false) :
    classify stmt as sat (.proof stmt used au) ≠ .proved := by
  intro hp
  obtain ⟨_, _, he, _, hw, _⟩ := (classify_proved_iff _ _ _ _).1 hp
  cases he
  rw [h] at hw
  cases hw

theorem unwitnessed_not_proved (stmt : Digest) (as : AssumptionSet) (a : Attempt) :
    classify stmt as .unchecked a ≠ .proved ∧ classify stmt as .contradictory a ≠ .proved := by
  constructor <;> intro h <;> obtain ⟨_, _, _, _, _, hs⟩ := (classify_proved_iff _ _ _ _).1 h <;>
    cases hs

/-! ### Examples -/

def okAudit : Audit := ⟨true, true, true, true⟩

/-- Non-vacuity: PROVED is reachable, with no reference to any data snapshot. -/
example : classify "p" [("A1", "a1")] .witnessed (.proof "p" [("A1", "a1")] okAudit) = .proved :=
  by decide

/-- Using fewer assumptions than approved is still PROVED. -/
example : classify "p" [("A1", "a1")] .witnessed (.proof "p" [] okAudit) = .proved := by decide

/-- A candidate assumption awaiting approval yields CONDITIONAL. -/
example : classify "p" [("A1", "a1")] .witnessed
    (.proof "p" [("A1", "a1"), ("A2", "a2")] okAudit) = .conditional := by decide

/-- A modified approved assumption (other digest) is not an approved assumption. -/
example : classify "p" [("A1", "a1")] .witnessed (.proof "p" [("A1", "a1'")] okAudit)
    = .conditional := by decide

/-- Satisfiability not yet witnessed yields CONDITIONAL. -/
example : classify "p" [] .unchecked (.proof "p" [] okAudit) = .conditional := by decide

end Flowtract
