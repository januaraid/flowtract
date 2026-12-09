/-!
# Flowtract.Verdict — verdict classification (REQ-12, REQ-13, REQ-25, REQ-28, REQ-29)

`classify` maps the *re-validated* result of one obligation attempt to one of the six
verdicts. Inputs are produced by the trusted re-checker (kernel re-check, axiom audit,
counterexample re-evaluation), never copied from an untrusted report (REQ-18, REQ-30).

Classification rules (proposal; see formal-review Q-01..Q-03):
* tool failure → ERROR; construct without formal semantics → UNSUPPORTED;
* timeout or exhausted search → UNKNOWN (a failed search is never a refutation);
* re-validated counterexample → REFUTED; a claimed but invalid counterexample → ERROR;
* proof: statement differs from the approved one → ERROR (REQ-29); audit failure →
  ERROR (REQ-13); assumptions contradictory → ERROR (specification defect, REQ-25);
  satisfiability witnessed and all assumptions confirmed on the run's snapshot → PROVED;
  otherwise → CONDITIONAL.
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

inductive Attempt where
  | proof (statement : Digest) (audit : Audit)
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

def classify (approved : Digest) (sat : SatStatus) (confirmed : Bool) : Attempt → Verdict
  | .toolFailure => .error
  | .unsupported => .unsupported
  | .timeout => .unknown
  | .exhausted => .unknown
  | .counterexample v => if v then .refuted else .error
  | .proof st au =>
    if st ≠ approved then .error
    else if au.ok = false then .error
    else if sat = .contradictory then .error
    else if sat = .witnessed ∧ confirmed = true then .proved
    else .conditional

theorem classify_proved_iff (approved : Digest) (sat : SatStatus) (confirmed : Bool)
    (a : Attempt) :
    classify approved sat confirmed a = .proved ↔
      ∃ au, a = .proof approved au ∧ au.ok = true ∧ sat = .witnessed ∧ confirmed = true := by
  cases a with
  | proof st au =>
    by_cases hst : st = approved
    · subst hst
      cases hau : au.ok <;> cases sat <;> cases confirmed <;> simp [classify, hau]
    · simp [classify, hst]
  | counterexample v => cases v <;> simp [classify]
  | timeout | exhausted | unsupported | toolFailure => simp [classify]

theorem classify_refuted_iff (approved : Digest) (sat : SatStatus) (confirmed : Bool)
    (a : Attempt) :
    classify approved sat confirmed a = .refuted ↔ a = .counterexample true := by
  cases a with
  | proof st au =>
    by_cases hst : st = approved <;> cases hau : au.ok <;> cases sat <;> cases confirmed <;>
      simp [classify, hst, hau]
  | counterexample v => cases v <;> simp [classify]
  | timeout | exhausted | unsupported | toolFailure => simp [classify]

/-- REQ-28: timeouts and exhausted searches are UNKNOWN, never REFUTED or PROVED. -/
theorem search_failure_unknown (approved : Digest) (sat : SatStatus) (confirmed : Bool) :
    classify approved sat confirmed .timeout = .unknown ∧
    classify approved sat confirmed .exhausted = .unknown := ⟨rfl, rfl⟩

/-- REQ-29: a proof of an altered statement is never PROVED. -/
theorem altered_statement_not_proved (approved st : Digest) (h : st ≠ approved)
    (sat : SatStatus) (confirmed : Bool) (au : Audit) :
    classify approved sat confirmed (.proof st au) ≠ .proved := by
  simp [classify, h]

/-- Unconfirmed assumptions give at best CONDITIONAL. -/
theorem unconfirmed_not_proved (approved : Digest) (sat : SatStatus) (a : Attempt) :
    classify approved sat false a ≠ .proved := by
  intro h
  obtain ⟨_, _, _, _, hc⟩ := (classify_proved_iff _ _ _ _).1 h
  cases hc

theorem contradictory_not_proved (approved : Digest) (confirmed : Bool) (a : Attempt) :
    classify approved .contradictory confirmed a ≠ .proved := by
  intro h
  obtain ⟨_, _, _, hs, _⟩ := (classify_proved_iff _ _ _ _).1 h
  cases hs

/-- Non-vacuity: PROVED is reachable. -/
example : classify "p" .witnessed true (.proof "p" ⟨true, true, true, true⟩) = .proved := rfl

example : classify "p" .unchecked true (.proof "p" ⟨true, true, true, true⟩) = .conditional := rfl

end Flowtract
