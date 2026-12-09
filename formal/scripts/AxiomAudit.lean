import Lean
import Flowtract
import FlowtractRegression

/-!
Axiom audit for every declaration in the `Flowtract` namespace: the current specification
(`Flowtract` library) and the regression library (`FlowtractRegression`, modules
`Flowtract.Regression.*`, F0.1), counted separately.

Fails (non-zero exit of `lake env lean scripts/AxiomAudit.lean`) if any declaration
* depends on an axiom outside {propext, Classical.choice, Quot.sound}
  (this rejects `sorryAx`, `Lean.ofReduceBool` from `native_decide`, `Lean.trustCompiler`
  and any user-declared axiom), or
* is `unsafe`, or is an `opaque`/`axiom` declaration of the project itself.
-/

open Lean Elab Command

#eval show CommandElabM Unit from do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut checked := 0
  let mut regression := 0
  let mut theorems := 0
  let mut bad : Array String := #[]
  let mut usage : Array String := #[]
  for (n, ci) in env.constants.toList do
    unless (`Flowtract).isPrefixOf n do continue
    if n.isInternal then continue
    checked := checked + 1
    if ((env.getModuleIdxFor? n).bind (fun i => env.header.moduleNames[i.toNat]?)).any
        (`Flowtract.Regression).isPrefixOf then regression := regression + 1
    if ci.isUnsafe then bad := bad.push s!"unsafe: {n}"
    match ci with
    | .axiomInfo _ => bad := bad.push s!"project axiom: {n}"
    | .opaqueInfo _ => bad := bad.push s!"opaque: {n}"
    | .thmInfo _ => theorems := theorems + 1
    | _ => pure ()
    let axs ← Lean.collectAxioms n
    for a in axs do
      unless allowed.contains a do bad := bad.push s!"{n} uses {a}"
    if ci matches .thmInfo _ then
      usage := usage.push s!"{n}: {axs.toList}"
  for u in usage.qsort (· < ·) do
    logInfo u
  if checked == regression || regression == 0 then
    throwError "AXIOM AUDIT FAILED: current specification or regression library missing from the audit"
  logInfo s!"declarations checked: {checked} (current specification {checked - regression}, regression library {regression}), theorems: {theorems}, violations: {bad.size}"
  unless bad.isEmpty do
    throwError s!"AXIOM AUDIT FAILED:\n{String.intercalate "\n" bad.toList}"
