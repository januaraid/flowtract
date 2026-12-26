/-!
# Definitions whose evaluation has no bound of its own

Cases for the tables of the catalog (`Generator.Views`), checked by `scripts/check_generator_work.py`:
each declaration says in its comment what is expected. What makes them hard is ordinary: a text put
together from two constants leads the kernel to the bytes of the text and the proofs about them.
-/

namespace ReadbackCases.Work

def advice : String := "Then take up the change: remove the link first, and then run the two commands in the project"

/-- A table: the texts put together. -/
def say : Bool → String
  | true => "fine"
  | false => "a warning. " ++ advice

/-- A table: a text inside another value. -/
def sayMaybe : Bool → Option String
  | true => none
  | false => some ("x" ++ advice ++ "y")

/-- A table: the proof inside the value is not looked into. -/
def small : Bool → { n : Nat // n < 1000000 }
  | true => ⟨1, by decide⟩
  | false => ⟨999999, by decide⟩

def count : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc => count n (acc + 1)

/-- No table: the work to evaluate it reaches the bound. -/
def slow : Bool → Nat
  | true => 0
  | false => count 100000000 0

/-- No table: as `slow`, for a value that is no number. -/
def slowly : Bool → Bool
  | true => true
  | false => count 100000000 0 == 5

/-- No table: the value is too long to be printed. -/
def long : Bool → List Bool
  | true => []
  | false => List.replicate 20000 true

/-! The catalog makes tables only for what a requirement leads to, so one requirement names all of them. -/

structure Requirement where
  id : String
  title : String
  statements : List Lean.Name

/-- Mentions every case above; its proof evaluates none of them. -/
theorem leads : say = say ∧ sayMaybe = sayMaybe ∧ small = small ∧ slow = slow ∧ slowly = slowly ∧ long = long :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

def requirements : List Requirement :=
  [{ id := "W-01", title := "The cases of this module are shown with their content", statements := [``leads] }]

end ReadbackCases.Work
