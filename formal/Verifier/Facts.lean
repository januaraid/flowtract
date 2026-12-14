import Verifier.Kernel
import Verifier.Digest
import Verifier.Project
import Verifier.Quote

/-!
# Verifier.Facts — the input of a verification, from the compiled project

Builds what `Flowtract.Verify.Input` needs from the project: the named constants with
their content identities and shapes (`consts`), the identification of the requirement
system (`specDigest`), the semantics digest of the project environment, and the table of
facts about the theorems the evidence names (`facts`). The questions are those of
`Verifier.Kernel`; the identities are those of `Verifier.Digest`. Program code: a trust
boundary.

**The fact of one theorem**, for the goal `g` of this run:

1. `present`: the project environment has a constant of that name.
2. The declarations outside the Lean distribution that the theorem and the goal term
   reach are added to the re-checked environment through the kernel (only those not yet
   added by an earlier theorem of the run; they come from the same project environment).
   `replayed` is `yes` if the kernel accepted all of them, `no` if it rejected one,
   `failed` if it gave no answer.
3. `typeMatches`: asked in the re-checked environment only. A theorem the kernel did not
   accept has no accepted type: the answer is `no`.
4. `axioms`: collected from the re-checked environment (from the project environment when
   the kernel did not accept the theorem; the theorem is then not accepted anyway).
5. `digest`: the closure digest of the theorem's declaration. When it cannot be computed,
   `replayed` is `failed`: nothing is established with a theorem that has no identity.
-/

open Lean

namespace Verifier.Facts

open Flowtract

/-- The names a system and the evidence refer to as statements and assumptions. -/
def namedConstants (s : Spec.System) (es : List Spec.Evidence) : List Name :=
  (s.statements ++ s.assumptions ++ es.flatMap (·.used)).eraseDups

/-- The theorems the evidence names. -/
def theoremNames (es : List Spec.Evidence) : List Name :=
  (es.flatMap fun e => [e.proof, e.witness] ++ e.usedWitness.toList).eraseDups

/-- What is read from the project for one run. -/
structure Read where
  consts : List Spec.ConstInfo
  specDigest : Option Digest
  projectSemantics : Option Digest
  extraction : Catalog.Extraction

/-- Reads the declarations the run identifies and computes the identities. -/
def read (l : Kernel.Loaded) (systemsConst : Name) (s : Spec.System) (es : List Spec.Evidence) :
    IO Read := do
  let named := (namedConstants s es).filter l.env.contains
  let theorems := (theoremNames es).filter l.env.contains
  let x ← Digest.extraction l.env l.own {}
    (SemanticsDigest.roots ++ systemsConst :: named ++ theorems)
  let consts := named.filterMap fun n => do
    let digest ← Digest.closureDigest x [n]
    let shape ← Project.shapeOfConst l.env n
    pure { name := n, digest, shape }
  let present (ns : List Name) := ns.filter l.env.contains
  let specDigest := SemanticsDigest.closureDigest Digest.hash Digest.limit x
    (SemanticsDigest.specRoots systemsConst (present s.statements) (present s.assumptions))
  return { consts, specDigest
           projectSemantics := SemanticsDigest.digest Digest.hash Digest.limit x
           extraction := x }

/-- The state of the re-check: the environment re-checked so far. -/
structure Checked where
  env : Environment

/-- The fact of one theorem for one goal (see the head of this file). -/
def theoremFact (l : Kernel.Loaded) (x : Catalog.Extraction) (model : Expr) (name : Name)
    (g : Verify.GoalTerm) : StateT Checked IO Verify.TheoremFact := do
  let absent : Verify.TheoremFact :=
    { name, present := false, digest := "", goal := g, typeMatches := .no, replayed := .no, axioms := [] }
  let some ci := l.env.find? name | return absent
  let cur := (← get).env
  let goal := Kernel.goalExpr model g
  let wanted := Kernel.closure l (name :: Kernel.goalConsts model g) {}
  let todo := wanted.fold (init := ({} : Std.HashMap Name ConstantInfo)) fun acc n c =>
    if cur.contains n then acc else acc.insert n c
  let digest := Digest.closureDigest x [name]
  match ← Kernel.replay cur todo with
  | .ok env =>
    set ({ env } : Checked)
    let type := ((env.find? name).map (·.type)).getD ci.type
    return { name, present := true, digest := digest.getD "", goal := g
             typeMatches := if env.contains name then Kernel.typeMatches env type goal else .no
             replayed := if !env.contains name then .no
               else if digest.isNone then
                 .failed ("the content identity of the theorem " ++ name.toString ++ " could not be computed")
               else .yes
             axioms := Kernel.axiomsOf env name }
  | .error message =>
    let unanswered ← Kernel.noAnswer message
    return { name, present := true, digest := digest.getD "", goal := g
             typeMatches := .no
             replayed := if unanswered then
                 .failed ("the kernel gave no answer for " ++ name.toString ++ ": " ++
                   (message.splitOn "\n").getLast!)
               else .no
             axioms := Kernel.axiomsOf l.env name }

/-- **The table of facts**: one entry per item of evidence, in the same order; `none`
where the evidence names no proposition of the system (`Verify.expected`). -/
def facts (l : Kernel.Loaded) (base : Environment) (x : Catalog.Extraction) (model : Verify.Model)
    (s : Spec.System) (es : List Spec.Evidence) : IO (List (Option Verify.EvidenceFact)) := do
  let modelExpr := toExpr model
  let act : StateT Checked IO (List (Option Verify.EvidenceFact)) :=
    es.mapM fun e =>
      match Verify.expected s e with
      | none => pure none
      | some want => do
        let proof ← theoremFact l x modelExpr e.proof want.proof
        let witness ← theoremFact l x modelExpr e.witness want.witness
        let usedWitness ← match e.usedWitness, want.usedWitness with
          | some n, some g => do pure (some (← theoremFact l x modelExpr n g))
          | _, _ => pure none
        pure (some { proof, witness, usedWitness })
  (·.1) <$> act.run { env := base }

end Verifier.Facts
