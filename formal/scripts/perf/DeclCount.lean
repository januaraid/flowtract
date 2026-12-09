import Lean
import Flowtract
import FlowtractRegression

/-! OPT-03: declaration counts per part of the specification (current vs frozen vs regression).
Usage (in formal/): `lake env lean scripts/perf/DeclCount.lean`. Counts every constant declared
in a module under `Flowtract` (including compiler-generated ones; `user` excludes internal
names). Groups by the declaring module. -/

open Lean Elab Command

def groupOf (m : Name) : String :=
  match m.components.map toString with
  | ["Flowtract", "Regression", v] =>
      if v.startsWith "V" && (v.drop 1).all Char.isDigit then s!"frozen {v}" else "regression"
  | "Flowtract" :: _ => "current"
  | _ => "other"

#eval show CommandElabM Unit from do
  let env ← getEnv
  let mut acc : Std.HashMap String (Nat × Nat × Nat) := {}
  for (n, ci) in env.constants.toList do
    let some i := env.getModuleIdxFor? n | continue
    let some m := env.header.moduleNames[i.toNat]? | continue
    unless (`Flowtract).isPrefixOf m do continue
    let g := groupOf m
    let (a, u, t) := acc.getD g (0, 0, 0)
    acc := acc.insert g (a + 1, u + (if n.isInternal then 0 else 1), t + (if ci matches .thmInfo _ then 1 else 0))
  let mut mods : Std.HashMap String Nat := {}
  for m in env.header.moduleNames do
    if (`Flowtract).isPrefixOf m then mods := mods.insert (groupOf m) (mods.getD (groupOf m) 0 + 1)
  for (g, (a, u, t)) in acc.toList.toArray.qsort (fun x y => x.1 < y.1) do
    IO.println s!"{g}\tmodules {mods.getD g 0}\tconstants {a}\tuser {u}\ttheorems {t}"
