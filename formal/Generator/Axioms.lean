import Lean
import Flowtract.AxiomWalk

/-!
# Generator.Axioms — what an environment tells the definitions that list axioms

`Flowtract.AxiomWalk` decides which axioms a declaration rests on. Here is only what it is handed: this stays trusted.
-/

open Lean

namespace Generator

/-- What a declaration refers to: the constants of its type and body, and what belongs to
it (an inductive type with the types defined with it and its constructors, a constructor
with its type, a recursor with its types). -/
def referred (ci : ConstantInfo) : List Name :=
  ci.getUsedConstantsAsSet.toList ++
    match ci with
    | .inductInfo v => v.all ++ v.ctors
    | .ctorInfo v => [v.induct]
    | .recInfo v => v.all
    | _ => []

/-- What the environment holds of a constant: whether it is an axiom, and what it refers to.
A declaration of an environment never changes when others are added, so what was told stays right while the environment grows. -/
def constantOf (env : Environment) (n : Name) : Option Flowtract.Verify.Constant :=
  (env.find? n).map fun ci => (ci matches .axiomInfo _, referred ci)

/-- What the declarations `roots` reach, mostly with what a declaration refers to before it. The order decides only how soon the table is ready;
a declaration left out would be a table that is not made. -/
partial def reachedFrom (env : Environment) (roots : List Name) : List (Name × Flowtract.Verify.Constant) :=
  let rec go : List (Name × Option Flowtract.Verify.Constant) → Std.HashSet Name → Array (Name × Flowtract.Verify.Constant) → Array (Name × Flowtract.Verify.Constant)
    | [], _, out => out
    | (n, some c) :: rest, seen, out => go rest seen (out.push (n, c))
    | (n, none) :: rest, seen, out =>
      if seen.contains n then go rest seen out else
        match constantOf env n with
        | none => go rest (seen.insert n) out
        | some c => go (c.2.foldl (fun l m => if seen.contains m then l else (m, none) :: l) ((n, some c) :: rest)) (seen.insert n) out
  (go (roots.map (·, none)) {} #[]).toList

/-- The axioms of the declarations `roots` and of all they reach (`Flowtract.Verify.axiomTable_exact`). -/
def axiomTableOf (env : Environment) (roots : List Name) : Option Flowtract.Verify.AxiomTable :=
  Flowtract.Verify.axiomTable (reachedFrom env roots) 1000000

end Generator
