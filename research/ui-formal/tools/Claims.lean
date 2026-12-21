import Lean
import UiStudy.Reqs

/-! Prints the requirements of the page with the statements of their theorems and the axioms these rest on, for the
comparison with the kept list. `lake env lean --run ../tools/Claims.lean` in `lean/`. -/

open Lean Meta

def main : IO UInt32 := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `UiStudy.Reqs }] {}
  let act : MetaM Unit := do
    for r in UiStudy.requirements do
      IO.println s!"{r.id} {r.text}"
      for t in r.theorems do
        let info ← getConstInfo t
        let kind := match info with | .thmInfo _ => "theorem" | _ => "NOT A THEOREM"
        let ax ← collectAxioms t
        let odd := ax.filter fun a => !#[``propext, ``Classical.choice, ``Quot.sound].contains a
        IO.println s!"  {kind} {t} : {(← ppExpr info.type).pretty 110}"
        unless odd.isEmpty do IO.println s!"  AXIOMS {odd}"
  let _ ← act.toIO { fileName := "", fileMap := default } { env }
  return 0
