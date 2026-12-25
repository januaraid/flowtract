import Lean

/-!
# Whether the program runs a definition itself

A theorem speaks of the definition. The program can run something else in its place: another function proved equal
(`@[csimp]`) or only said to be (`@[implemented_by]`), or code of another language (`@[extern]`). Equal results are not equal cost, so
a bound is about the program only if `#runs f` passes for the functions it speaks of. It looks at `f` itself and not at what `f` calls.
-/

namespace Cost
open Lean Elab

/-- What the program runs in the place of `f`. -/
def replacedBy? (f : Name) : CoreM (Option Name) := do
  let env ← getEnv
  if let some g := Compiler.getImplementedBy? env f then return some g
  let us := (← getConstInfo f).levelParams.map mkLevelParam
  return (← Compiler.CSimp.replaceConstant? env (.const f us)).bind (·.constName?)

def runs (f : Name) : CoreM Unit := do
  if let some g ← replacedBy? f then throwError "in the place of {f} the program runs {g}"
  if isExtern (← getEnv) f then throwError "in the place of {f} the program runs code of another language"

elab "#runs " fs:ident+ : command => Command.liftCoreM do
  for f in fs do runs (← realizeGlobalConstNoOverloadWithInfo f)

end Cost
