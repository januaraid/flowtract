import Lean
import UiStudy.Reqs

/-! Prints the requirements of the page with the statements of their theorems, the axioms these rest on, and every
definition the statements refer to, directly or through another: a statement means what its definitions mean. Definitions of
the study are printed, those of the product are given by a hash of their term. The walk stops at `program`, the functions
the statements are about: they are the implementation, and are expected to change. For the comparison with the kept list.
`lake env lean --run ../tools/Claims.lean` in `lean/`. -/

open Lean Meta

/-- The implementation the statements are about. -/
def program : List Name := [``UiStudy.view, ``UiStudy.mainView, ``UiStudy.update, ``UiStudy.step, ``UiStudy.start]

def ours (n : Name) : Bool := (`UiStudy).isPrefixOf n
def followed (n : Name) : Bool := ours n || (`Flowtract).isPrefixOf n

/-- What a declaration refers to: for a theorem its statement only. -/
def uses : ConstantInfo → Array Name
  | .defnInfo v => v.type.getUsedConstants ++ v.value.getUsedConstants
  | .inductInfo v => v.type.getUsedConstants ++ v.ctors.toArray
  | i => i.type.getUsedConstants

partial def walk (env : Environment) (todo : List Name) (seen : NameSet) : NameSet :=
  match todo with
  | [] => seen
  | n :: rest =>
    if seen.contains n || program.contains n || !followed n then walk env rest seen
    else match env.find? n with
      | none => walk env rest seen
      | some i => walk env ((uses i).toList ++ rest) (seen.insert n)

def main : IO UInt32 := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `UiStudy.Reqs }] {}
  let act : MetaM Unit := do
    let mut roots : List Name := []
    for r in UiStudy.requirements do
      IO.println s!"{r.id} {r.text}"
      for t in r.theorems do
        let info ← getConstInfo t
        roots := info.type.getUsedConstants.toList ++ roots
        let kind := match info with | .thmInfo _ => "theorem" | _ => "NOT A THEOREM"
        let ax ← collectAxioms t
        let odd := ax.filter fun a => !#[``propext, ``Classical.choice, ``Quot.sound].contains a
        IO.println s!"  {kind} {t} : {(← ppExpr info.type).pretty 110}"
        unless odd.isEmpty do IO.println s!"  AXIOMS {odd}"
    IO.println "\nDefinitions the statements refer to"
    for n in (walk env roots {}).toArray.qsort Name.lt do
      let i ← getConstInfo n
      if ours n && !n.isInternalDetail then
        match i with
        | .defnInfo v => IO.println s!"  def {n} : {(← ppExpr v.type).pretty 110} :=\n    {(← ppExpr v.value).pretty 110}"
        | .inductInfo v => IO.println s!"  inductive {n} : {(← ppExpr v.type).pretty 110}, constructors {v.ctors}"
        | _ => IO.println s!"  {n} : {(← ppExpr i.type).pretty 110}"
      else
        let h := match i with | .defnInfo v => mixHash v.type.hash v.value.hash | _ => i.type.hash
        IO.println s!"  hash {n} {h}"
  let _ ← act.toIO { fileName := "", fileMap := default, maxRecDepth := 4000 } { env }
  return 0
