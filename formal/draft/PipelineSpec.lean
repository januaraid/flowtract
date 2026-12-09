import Lean

namespace PipelineSpec

-- Draft: abstract interfaces, not a verified implementation.
universe u v
inductive Outcome (State : Type u) where
  | success (state : State)
  | failure
  | divergence

structure Contract (Input : Type u) (State : Type v) where
  admissible : Input → Prop
  post : Input → State → Prop
  requireTermination : Bool

def PartialCorrect {I S : Type} (run : I → Outcome S → Prop)
    (c : Contract I S) : Prop :=
  ∀ i s, c.admissible i → run i (.success s) → c.post i s

def TotalSuccess {I S : Type} (run : I → Outcome S → Prop)
    (c : Contract I S) : Prop :=
  ∀ i, c.admissible i →
    (∃ s, run i (.success s)) ∧
    (∀ o, run i o → ∃ s, o = .success s)

def Satisfiable {I S : Type} (c : Contract I S) : Prop :=
  ∃ i, c.admissible i

def Correct {I S : Type} (run : I → Outcome S → Prop)
    (c : Contract I S) : Prop :=
  PartialCorrect run c ∧ (c.requireTermination = true → TotalSuccess run c)

def Counterexample {I S : Type} (run : I → Outcome S → Prop)
    (c : Contract I S) : Prop :=
  ∃ i s, c.admissible i ∧ run i (.success s) ∧ ¬ c.post i s

theorem noCounterexample {I S : Type} {run : I → Outcome S → Prop}
    {c : Contract I S} (h : Correct run c) : ¬ Counterexample run c := by
  intro bad
  obtain ⟨i, s, ha, hr, hn⟩ := bad
  exact hn (h.1 i s ha hr)

-- Independent source and IR semantics must be supplied and justified.
def LoweringSound {A B I S : Type}
    (lower : A → Option B)
    (source : A → I → Outcome S → Prop)
    (target : B → I → Outcome S → Prop) : Prop :=
  ∀ a b, lower a = some b → ∀ i o, source a i o ↔ target b i o

def CheckSound {I Q : Type} (predicate : I → Prop)
    (query : Q) (passes : Q → I → Prop) : Prop :=
  ∀ i, passes query i → predicate i

inductive Verdict where
  | proved | conditional | refuted | unknown | unsupported | error
  deriving DecidableEq

structure Identity where
  target : String
  specification : String
  dependencies : String
  semantics : String
  configuration : String
  deriving DecidableEq

-- Each proposition is supplied by an independent evidence validator.
-- Boolean flags from an untrusted report are not evidence.
structure Obligation where
  id : String
  approved : Prop
  proofChecked : Prop
  assumptionsChecked : Prop
  satisfiable : Prop
  semanticsMatched : Prop
  trustPolicySatisfied : Prop

def ObligationValid (o : Obligation) : Prop :=
  o.approved ∧ o.proofChecked ∧ o.assumptionsChecked ∧
  o.satisfiable ∧ o.semanticsMatched ∧ o.trustPolicySatisfied

structure Request where
  identity : Identity
  required : List Obligation

def GateValid (r : Request) : Prop :=
  r.required ≠ [] ∧ ∀ o ∈ r.required, ObligationValid o

def GateSound (gate : Request → Bool) : Prop :=
  ∀ r, gate r = true → GateValid r

theorem emptyRejected (gate : Request → Bool) (h : GateSound gate)
    (r : Request) (he : r.required = []) : gate r ≠ true := by
  intro hp
  exact (h r hp).1 he

def ReuseSound (reuse : Identity → Identity → Bool) : Prop :=
  ∀ old current, reuse old current = true → old = current

def TestReplacementSound {I S : Type}
    (c : Contract I S) (testProperty : I → S → Prop) : Prop :=
  ∀ i s, c.admissible i → c.post i s → testProperty i s

-- External validation obligations: identity authenticity, complete dependency
-- closure, actual snapshot binding, approval identity, proof auditing, and
-- SQL engine conformance are not established by this abstract specification.
end PipelineSpec
