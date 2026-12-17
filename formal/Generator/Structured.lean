import Verifier.Project

/-!
# Requirement systems as an index of the catalog

A constant of type `List Flowtract.Spec.System` is read with the reader the verifier uses
(`Verifier.Project.readSystems`), so that the catalog shows the requirements a verification
reads, and is turned into entries of the index by the specification
(`Flowtract.Describe.Check.systemItems`).
-/

open Lean

namespace Generator.Structured

def systemsOf (env : Environment) (constant : Name) :
    Option (Except String (List Flowtract.Spec.System)) := do
  let ci ← env.find? constant
  let t := ci.type
  if t.isAppOfArity ``List 1 && t.appArg!.isConstOf ``Flowtract.Spec.System then
    some (Verifier.Project.readSystems env constant)
  else none

end Generator.Structured
