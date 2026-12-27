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

open Lean Meta in
/-- Whether the kernel computes the proposition to be false. -/
private def computedFalse (p : Expr) : MetaM Bool := do
  let d ← instantiateMVars (← mkDecide p)
  match Kernel.whnf (← getEnv) (← getLCtx) d with
  | .ok r => return r.isConstOf ``Bool.false
  | .error _ => return false

open Lean Meta Elab Tactic in
/-- What a run shows differently from the data, if the goal is that of `postRefutes_of` and `runRefutes_of`. -/
private def whyOther (a : Expr) (refused : MessageData) : MetaM MessageData := do
  if ((← refused.toString).splitOn "deep recursion").length > 1 then
    return m!"The run is computed deeper than Lean's limit allows (a long text, many rows). Write `set_option maxRecDepth 1000000` above the theorem, or use shorter values."
  let hint := m!"To see the run: `#eval (<Goals>.model.run (<data>.world plainWorld) <data>.db fun _ => \{})`."
  unless a.isAppOfArity ``Counterexample.showsB 4 do return m!"The kernel does not compute the two sides to the same value."
  let #[m, cx, st, E] := a.getAppArgs | return hint
  let world ← mkAppM ``Counterexample.world #[cx, E]
  let db ← mkAppM ``Counterexample.db #[cx]
  if ← computedFalse (← mkAppM ``Shown.Of #[← mkAppM ``Model.run #[m, world, db, st], ← mkAppM ``Counterexample.shown #[cx]]) then
    return m!"The run on these inputs has another result than `shown` says (other rows, another error, or an error instead of rows and the reverse). {hint}"
  if ← computedFalse (← mkAppM ``Counterexample.CauseHolds #[m, cx, world, st]) then
    return m!"The run has the result `shown` says, but `cause` is not a reason of it. The reasons: \
      `#eval Closure.causes (<data>.world plainWorld) <Goals>.model.nodes <Goals>.model.target (fun _ => \{}) <data>.db`."
  if ← computedFalse (← mkAppM ``Counterexample.WrittenShows #[m, cx, world, st]) then
    return m!"The run has the result `shown` says, but the evaluation of the SQL as it is written does not show it. Write `reference := .early` if the \
      violation is meant to need an evaluation the engine may make early; the report then says so."
  return m!"The kernel could not compute the run to a result: a value may depend on what the data do not list (an external call, the current time). {hint}"

open Lean Meta Elab Tactic in
/-- **Two computations with the same result.** Closes `∀ …, a = b` where the kernel computes both sides
to the same term. The elaborator does not try (it may take very long where the kernel is quick); if the kernel
refuses, the message says which part of the data the run does not show. -/
elab "same_run" : tactic => do
  let (_, g) ← (← getMainGoal).intros
  g.withContext do
    let t ← instantiateMVars (← g.getType)
    let some (_, a, _) := (← whnfR t).eq? | throwError "same_run: the goal is not an equation"
    let p ← mkEqRefl a
    if t.hasExprMVar then g.assign p
    else
      let known ← try Except.ok <$> withOptions (Elab.async.set · false) (mkAuxTheorem t p) catch e => pure (.error e.toMessageData)
      match known with
      | .ok q => g.assign q
      | .error e => throwError "same_run: {← whyOther a e}"
  replaceMainGoal []

end Flowtract.Verify
