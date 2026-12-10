/-!
# Flowtract.Verdict — verdict classification
(REQ-12, REQ-13, REQ-25, REQ-28, REQ-29; I-01, Q-01, Q-02, Q-03, Q-07, Q-10; RV-03)

`classify` maps an `Observation` to a verdict. An observation is **computed by the
trusted checkers from stored artifacts** (`Flowtract.Gate.observe`), never copied from an
untrusted report (REQ-18, REQ-30, RV-02). The link between checker results and the
mathematical propositions is established in `Flowtract.Gate` (`gate_semantic_sound`).

Rules (I-01 decided; Q-01..Q-03, Q-10 per owner direction of 2026-12-09):
* tool failure → ERROR; construct without formal semantics → UNSUPPORTED;
* timeout / exhausted search → UNKNOWN (Q-02: a failed search is never a refutation);
* counterexample re-validated under the *stated* assumptions → REFUTED;
  a submitted counterexample that fails validation → ERROR (Q-02);
* proof: statement differs from the stated one → ERROR (REQ-29); the kernel re-check
  or the audit of axiom dependencies fails → ERROR (Q-01);
* the stated assumption set *or* the set the proof uses is shown contradictory →
  INVALID_ASSUMPTIONS (Q-03, RV-03);
* proof uses only stated assumptions and the **stated set** is witnessed
  satisfiable → PROVED (I-01: no data snapshot involved);
* proof uses an assumption that is not stated, and both the stated set and the used set are
  witnessed satisfiable → CONDITIONAL (Q-10);
* otherwise (a satisfiability witness is missing) → UNKNOWN (Q-10), while the fact that
  the proof was kernel-checked is recorded separately (`kernelChecked`).

Q-07: the postcondition guarantee and the success guarantee are separate obligations
(`ObligationKind`), each classified on its own.
-/

namespace Flowtract

abbrev Digest := String

/-- Assumption references: id and digest of the stated definition. -/
abbrev AssumptionSet := List (String × Digest)

inductive Verdict where
  | proved
  | conditional
  | refuted
  | unknown
  | unsupported
  | invalidAssumptions
  | error
  deriving DecidableEq, Repr

/-- Q-07: postcondition (partial correctness) and success guarantee are judged apart. -/
inductive ObligationKind where
  | post
  | success
  deriving DecidableEq, Repr

/-- Result of a satisfiability checker on a stored witness / refutation artifact. -/
inductive SatResult where
  | witnessed
  | contradictory
  | unchecked
  deriving DecidableEq, Repr

/-- What the trusted checkers established about one attempt. -/
inductive Observation where
  | proof (statementMatches : Bool) (kernelAndAuditOk : Bool) (withinStated : Bool)
      (statedSat : SatResult) (usedSat : SatResult)
  | counterexample (valid : Bool)
  | timeout
  | exhausted
  | unsupported
  | toolFailure
  deriving DecidableEq, Repr

/-- Every assumption used by the proof is a stated one (same id and digest). -/
def withinStated (stated used : AssumptionSet) : Bool := used.all stated.contains

def classify : Observation → Verdict
  | .toolFailure => .error
  | .unsupported => .unsupported
  | .timeout => .unknown
  | .exhausted => .unknown
  | .counterexample v => if v then .refuted else .error
  | .proof sm ok w aS uS =>
    if sm = false then .error
    else if ok = false then .error
    else if aS = .contradictory ∨ uS = .contradictory then .invalidAssumptions
    else if w = true then (if aS = .witnessed then .proved else .unknown)
    else if aS = .witnessed ∧ uS = .witnessed then .conditional
    else .unknown

/-- Recorded separately from the verdict (Q-10). -/
def kernelChecked : Observation → Bool
  | .proof sm ok _ _ _ => sm && ok
  | _ => false

theorem classify_proved_iff (o : Observation) :
    classify o = .proved ↔
      ∃ uS, o = .proof true true true .witnessed uS ∧ uS ≠ .contradictory := by
  cases o with
  | proof sm ok w aS uS =>
    cases sm <;> cases ok <;> cases w <;> cases aS <;> cases uS <;> simp [classify]
  | counterexample v => cases v <;> simp [classify]
  | timeout | exhausted | unsupported | toolFailure => simp [classify]

theorem classify_conditional_iff (o : Observation) :
    classify o = .conditional ↔ o = .proof true true false .witnessed .witnessed := by
  cases o with
  | proof sm ok w aS uS =>
    cases sm <;> cases ok <;> cases w <;> cases aS <;> cases uS <;> simp [classify]
  | counterexample v => cases v <;> simp [classify]
  | timeout | exhausted | unsupported | toolFailure => simp [classify]

theorem classify_refuted_iff (o : Observation) :
    classify o = .refuted ↔ o = .counterexample true := by
  cases o with
  | proof sm ok w aS uS =>
    cases sm <;> cases ok <;> cases w <;> cases aS <;> cases uS <;> simp [classify]
  | counterexample v => cases v <;> simp [classify]
  | timeout | exhausted | unsupported | toolFailure => simp [classify]

/-- Q-03 / RV-03: a contradiction in the stated set or in the used set is reported as
INVALID_ASSUMPTIONS whenever the proof itself checks. -/
theorem contradiction_invalid (w : Bool) (aS uS : SatResult)
    (h : aS = .contradictory ∨ uS = .contradictory) :
    classify (.proof true true w aS uS) = .invalidAssumptions := by
  cases w <;> cases aS <;> cases uS <;> simp_all [classify]

/-- RV-03: without a satisfiability witness for the *stated* set, never PROVED or
CONDITIONAL, even if the used set is witnessed. -/
theorem stated_unwitnessed_not_accepted (sm ok w : Bool) (aS uS : SatResult)
    (h : aS ≠ .witnessed) :
    classify (.proof sm ok w aS uS) ≠ .proved ∧ classify (.proof sm ok w aS uS) ≠ .conditional := by
  cases sm <;> cases ok <;> cases w <;> cases aS <;> cases uS <;> simp_all [classify]

/-- Q-10: missing satisfiability evidence yields UNKNOWN, while the kernel check is
still recorded. -/
example : classify (.proof true true true .unchecked .witnessed) = .unknown ∧
    kernelChecked (.proof true true true .unchecked .witnessed) = true := by decide

/-- Q-02 / REQ-28. -/
theorem search_failure_unknown : classify .timeout = .unknown ∧ classify .exhausted = .unknown :=
  ⟨rfl, rfl⟩

example : classify (.counterexample false) = .error := rfl

/-- REQ-29 / Q-01. -/
theorem mismatch_or_audit_failure_error (ok w : Bool) (aS uS : SatResult) :
    classify (.proof false ok w aS uS) = .error ∧ classify (.proof true false w aS uS) = .error := by
  constructor <;> simp [classify]

/-- REQ-09: an assumption that the specification does not state never yields PROVED. -/
theorem unstated_assumption_not_proved (sm ok : Bool) (aS uS : SatResult) :
    classify (.proof sm ok false aS uS) ≠ .proved := by
  intro h
  obtain ⟨_, he, _⟩ := (classify_proved_iff _).1 h
  cases he

end Flowtract
