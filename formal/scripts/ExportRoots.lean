import Flowtract

/-!
# What the second proof checker reads

`leanexport Flowtract` writes everything the library imports. One module of it holds a tactic
(`Flowtract.Verify.Counterexample`) and imports Lean's own elaborator, and with it libraries no statement or proof
here uses; nanoda does not finish on one definition of them (`Std.Time.Week.Offset.ofMilliseconds`: its memory
keeps growing). `leanexport` can also write named constants with all they use. So this module names them: `Roots.all`
refers to every constant of every module of `Flowtract`, and `verify.sh` exports `Roots.all`.

Left out: the constants of that one module (one tactic and what Lean generates for it; this file fails if the
module gets a theorem), and constants marked `unsafe` or `partial`: copies the compiler makes of ordinary
definitions, which no proof can use. The export of the whole library did not have them either.
`leanchecker --fresh Flowtract` replays everything, these included.
-/

open Lean Elab Command

run_cmd liftCoreM do
  let env ← getEnv
  let tactic := `Flowtract.Verify.Counterexample
  let mut roots : Array ConstantInfo := #[]
  for (m, d) in env.header.moduleNames.zip env.header.moduleData do
    unless `Flowtract |>.isPrefixOf m do continue
    for n in d.constNames do
      let some c := env.find? n | throwError "{n} is not in the environment"
      if m == tactic then
        if c matches .thmInfo _ then throwError "{tactic} has the theorem {n}: nanoda would not see it"
      else unless c.isUnsafe || c.isPartial do roots := roots.push c
  let trivial := mkConst ``True.intro
  let add (n : Name) (cs : Array (Expr × Expr)) : CoreM Unit := addDecl <| .defnDecl {
    name := n, levelParams := [], type := mkConst ``True, hints := .opaque, safety := .safe
    value := cs.foldl (fun v (c, t) => .app (.lam `x t v .default) c) trivial }
  let mut parts : Array (Expr × Expr) := #[]
  for i in [0:roots.size:200] do
    let n := (`Roots.part).num i
    add n <| (roots.extract i (i + 200)).map fun c =>
      let us := c.levelParams.map fun _ => Level.zero
      (mkConst c.name us, c.type.instantiateLevelParams c.levelParams us)
    parts := parts.push (mkConst n, mkConst ``True)
  add `Roots.all parts
  let thms := roots.filter (· matches .thmInfo _)
  if thms.isEmpty then throwError "no theorem of Flowtract was found: nothing would be checked"
  logInfo m!"{roots.size} constants of Flowtract, {thms.size} of them theorems"
