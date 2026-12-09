import Lean
import Flowtract

/-!
Audit of the current specification (`lake env lean scripts/Audit.lean`, non-zero exit on
any violation).

1. **Axioms.** Every declaration in the `Flowtract` namespace must depend only on
   {propext, Classical.choice, Quot.sound} (this rejects `sorryAx`, `Lean.ofReduceBool`
   from `native_decide`, `Lean.trustCompiler` and any project axiom) and must not be
   `unsafe`, `opaque` or an axiom.
2. **Required theorems.** Every name in `Flowtract.Traceability` is a theorem, and every
   requirement with status `C` has at least one.
3. **Report.** Requirement status, Rust proof obligations (all open until a Rust
   implementation is translated and proved) — the unproven part of the product.
-/

open Lean Elab Command

#eval show CommandElabM Unit from do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut checked := 0
  let mut theorems := 0
  let mut bad : Array String := #[]
  for (n, ci) in env.constants.toList do
    unless (`Flowtract).isPrefixOf n do continue
    if n.isInternal then continue
    checked := checked + 1
    if ci.isUnsafe then bad := bad.push s!"unsafe: {n}"
    match ci with
    | .axiomInfo _ => bad := bad.push s!"project axiom: {n}"
    | .opaqueInfo _ => bad := bad.push s!"opaque: {n}"
    | .thmInfo _ => theorems := theorems + 1
    | _ => pure ()
    for a in ← Lean.collectAxioms n do
      unless allowed.contains a do bad := bad.push s!"{n} uses {a}"
  -- required theorems
  let reqs := Flowtract.Traceability.requirements
  let finds := Flowtract.Traceability.findings
  let mut required := 0
  let gaps := Flowtract.Traceability.gaps
  for e in reqs ++ finds ++ gaps do
    if e.theorems.isEmpty && e.status == "C" then
      bad := bad.push s!"{e.id}: status {e.status} without a theorem"
    for t in e.theorems do
      required := required + 1
      match env.find? t with
      | some (.thmInfo _) => pure ()
      | _ => bad := bad.push s!"{e.id}: {t} is not a theorem"
  IO.println "== requirements (status: C complete, P partial, D definitions only, U not formalized)"
  for e in reqs do IO.println s!"{e.id}\t{e.status}\t{e.theorems.length} theorems"
  let count := fun (s : String) => (reqs.filter (·.status == s)).length
  IO.println s!"requirements: {reqs.length} (C {count "C"}, P {count "P"}, D {count "D"}, U {count "U"})"
  IO.println "== review findings excluded by general theorems"
  for e in finds do IO.println s!"{e.id}\t{e.theorems.length} theorems"
  IO.println "== connection gaps closed by theorems"
  for e in gaps do IO.println s!"{e.id}	{e.theorems.length} theorems"
  IO.println "== Rust proof obligations (open: no Rust implementation has been proved yet)"
  for o in Flowtract.Obligations.catalog do IO.println s!"{o.id}\t{o.rustItem}\t{o.leanRef}\topen"
  IO.println s!"declarations checked: {checked}, theorems: {theorems}, required theorem references: {required}, violations: {bad.size}"
  unless bad.isEmpty do
    throwError s!"AUDIT FAILED:\n{String.intercalate "\n" bad.toList}"
