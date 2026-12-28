import Lean
import Flowtract

/-!
Audit of the current specification (`lake env lean scripts/Audit.lean`, non-zero exit on
any violation).

1. **Axioms.** Every declaration in the `Flowtract` namespace must depend only on
   {propext, Classical.choice, Quot.sound} (this rejects `sorryAx`, `Lean.ofReduceBool`
   from `native_decide`, `Lean.trustCompiler` and any project axiom) and must not be
   `unsafe`, `opaque` or an axiom.
2. **Required theorems.** Every name cited by a requirement of
   `Flowtract.Traceability.requirements` — under a condition or as a supporting theorem —
   is a theorem.
3. **Report.** Per requirement the facts: the number of its conditions, the number of
   conditions with formal propositions attached, and the number of theorems listed. These
   are counts, not a rating: no status of a requirement is computed, and a condition
   without a proposition is never counted as formalized or proved. Then the Rust proof
   obligations (all open until a Rust implementation is translated and proved) — the
   unproven part of the product.
4. **Every module is reached.** Each file below `Flowtract/` is imported, directly or not, by `Flowtract`. A module that no
   root imports is compiled by no build and seen by none of the checks above, so an error in it stays unnoticed.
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
  -- modules that no root imports
  let mut found : Array Name := #[`Flowtract]
  for f in ← System.FilePath.walkDir "Flowtract" do
    if f.extension == some "lean" then found := found.push ((f.withExtension "").components.foldl (fun n c => Name.str n c) .anonymous)
  for m in found do
    unless env.header.moduleNames.contains m do bad := bad.push s!"no root imports {m}"
  -- required theorems
  let reqs := Flowtract.Traceability.requirements
  let mut required := 0
  for e in reqs do
    for t in e.all do
      required := required + 1
      match env.find? t with
      | some (.thmInfo _) => pure ()
      | _ => bad := bad.push s!"{e.id}: {t} is not a theorem"
  IO.println "== requirements (facts: conditions, conditions with formal propositions attached, theorems listed; no rating)"
  let withProp := fun (e : Flowtract.Traceability.Entry) =>
    (e.guarantees.filter (!·.statements.isEmpty)).length
  for e in reqs do
    IO.println s!"{e.id}\t{e.guarantees.length} conditions\t{withProp e} with propositions\t{e.all.length} theorems"
  let conds := (reqs.map (·.guarantees.length)).foldl (· + ·) 0
  let formal := (reqs.map withProp).foldl (· + ·) 0
  IO.println s!"requirements: {reqs.length}, conditions: {conds}, with formal propositions: {formal}, without: {conds - formal}"
  IO.println "== Rust proof obligations (open: no Rust implementation has been proved yet)"
  for o in Flowtract.Obligations.catalog do IO.println s!"{o.id}\t{o.rustItem}\t{o.leanRef}\topen"
  IO.println s!"declarations checked: {checked}, theorems: {theorems}, required theorem references: {required}, modules: {found.size}, violations: {bad.size}"
  unless bad.isEmpty do
    throwError s!"AUDIT FAILED:\n{String.intercalate "\n" bad.toList}"
