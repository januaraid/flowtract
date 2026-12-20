import Lean

/-!
# A bound for every question to Lean

The terms a catalog asks Lean about come from a project, and evaluating one of them need not end
in any time a person waits: a text put together from two constants already makes the kernel work
through the bytes and the proofs behind it. So no question is asked without a bound. The bounds
count steps of work and never time, so that a catalog does not depend on the speed of the machine.

* Lean's elaborator (`whnf`, `isDefEq`, printing) counts allocations (`maxHeartbeats`):
  `bounded`, with a budget of its own for each question.
* The Lean kernel: `Kernel.isDefEq` and `Kernel.whnf` take no bound and cannot be interrupted, so
  they are not used. What the kernel takes with a bound is a declaration to check
  (`Environment.addDeclCore`). `Kernel.accepts` gives it a theorem and throws the result away. The
  kernel counts in a counter of the thread, which nothing sets back: the bound is one for all
  questions of a thread, and `alone` starts a thread for each piece of work that is to have its own.

Not bounded is the size of a number: one step of either can ask for a number the machine has no memory
for, and the program then ends (a failure of the processing, no catalog). `Views.workingOn` lets the
command line name the definition.
-/

open Lean Meta

namespace Generator

/-- Work one question to the elaborator may take (in the unit of Lean's `maxHeartbeats`, which counts
allocations and not time, so that the limit does not depend on the machine). -/
def partBudget : Nat := 100000000

/-- `act` with a budget of its own (`partBudget`), counted from now. If it runs out of it, or
ends with any other error, the result is the message, and the state of Lean is put back as it
was before it. The second component: whether a limit was reached. -/
def bounded {α : Type} (act : MetaM α) (budget : Nat := partBudget) : MetaM (Except (String × Bool) α) := do
  let s ← saveState
  tryCatchRuntimeEx
    (do
      let r ← withCurrHeartbeats <|
        withTheReader Core.Context (fun c => { c with maxHeartbeats := budget }) act
      pure (.ok r))
    fun ex => do
      let m ← ex.toMessageData.toString
      s.restore
      pure (.error (m, ex.isRuntime))

/-- `bounded`, or nothing. -/
def bounded? {α : Type} (act : MetaM α) : MetaM (Option α) := do
  match ← bounded act with
  | .ok a => return some a
  | .error _ => return none

/-- `act` in a thread of its own, so that the work of the kernel is counted from zero. -/
def alone {α : Type} (act : IO α) : IO α := do
  IO.ofExcept (← IO.asTask act (prio := .dedicated)).get

/-- Work the kernel may take for all questions of one thread (steps of the kernel, not time). -/
def kernelBudget : USize := 4000000

inductive Answer where
  | yes
  | no
  /-- The bound was reached; every later question of the thread ends this way too. -/
  | tooMuch
  deriving BEq

/-- Whether the kernel accepts `proof` as a proof of `statement` (both closed, without universe
parameters). Nothing is added to the environment. -/
def kernelAccepts (env : Environment) (statement proof : Expr) : Answer :=
  match env.addDeclCore kernelBudget 0
      (.thmDecl { name := `_flowtract_question, levelParams := [], type := statement, value := proof }) none with
  | .ok _ => .yes
  | .error .deterministicTimeout | .error .deepRecursion | .error .excessiveMemory => .tooMuch
  | .error _ => .no

end Generator
