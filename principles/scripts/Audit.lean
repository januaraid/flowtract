import Lean
import Principles

/-!
Audit of the development principles (`lake env lean scripts/Audit.lean`, non-zero exit on any
violation): every declaration of `Principles` depends on the permitted axioms only, and every
proposition a condition or a principle lists is a theorem. Prints the counts of this project; they are kept
apart from those of the product (`formal/scripts/Audit.lean`).
-/

open Lean Elab Command

#eval show CommandElabM Unit from do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut bad : Array String := #[]
  let mut theorems := 0
  for (n, ci) in env.constants.toList do
    unless (`Principles).isPrefixOf n do continue
    if ci.isTheorem then theorems := theorems + 1
    for a in ← Lean.collectAxioms n do
      unless allowed.contains a do bad := bad.push s!"{n} uses {a}"
  let conditions := Principles.requirements.flatMap (·.conditions)
  for c in conditions do
    for t in c.statements do
      unless (env.find? t).any (·.isTheorem) do bad := bad.push s!"{t} is not a theorem ({c.title})"
  for r in Principles.requirements do
    for t in r.theorems do
      unless (env.find? t).any (·.isTheorem) do bad := bad.push s!"{t} is not a theorem ({r.id})"
  for r in Principles.Decision.rows do
    let c := (Principles.requirements.find? (·.id == r.principle)).bind (·.conditions[r.number - 1]?)
    unless c.any (·.title.startsWith r.start) do
      bad := bad.push s!"row {r.principle} {r.number} quotes another condition: {r.start}"
  let stated := (conditions.filter (!·.statements.isEmpty)).length
  IO.println s!"principles: {Principles.requirements.length}, conditions: {conditions.length}, with formal propositions: {stated}, without: {conditions.length - stated}; theorems: {theorems}, violations: {bad.size}"
  unless bad.isEmpty do throwError "AUDIT FAILED:\n{"\n".intercalate bad.toList}"
