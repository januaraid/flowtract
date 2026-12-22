import Flowtract.Verify.Refutation
import Lean.Elab.Tactic.ElabTerm
import Lean.Meta.Tactic.Intro

/-!
# Flowtract.Verify.Counterexample — what the author of a counterexample imports

`Flowtract.Verify.Refutation` has the data, the propositions and their lemmas; this module adds the tactic. It
is apart because a tactic needs Lean's own library, which nothing that runs as a definition may import: the
screen of the catalog is compiled from these definitions to WebAssembly (docs/ui-design.md).
-/

namespace Flowtract.Verify

open Lean Meta Elab Tactic in
/-- **Two computations with the same result.** Closes `∀ …, a = b` where the kernel computes both sides
to the same term. The elaborator does not try (it may take very long where the kernel is quick): if
the sides differ, the kernel rejects the theorem. -/
elab "same_run" : tactic => do
  let (_, g) ← (← getMainGoal).intros
  g.withContext do
    let some (_, a, _) := (← whnfR (← g.getType)).eq? | throwError "same_run: the goal is not an equation"
    g.assign (← mkEqRefl a)
  replaceMainGoal []

end Flowtract.Verify
