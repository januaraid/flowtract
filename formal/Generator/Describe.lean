import Generator.Literal
import Flowtract.Describe

/-!
# Reading structured descriptions from a compiled Lean project

The values of `Flowtract.Describe` (`OverviewText`, `OutlineText`, `RequirementText`,
`ConditionText`) as they are written in a compiled module, read like the declared schemas
(`Generator.Literal`): as literals, without evaluating any code of the project. That the
project was compiled against declarations of the same shape is checked before anything is
read (`shapeFault?`). Used by the catalog (`Generator.Read`) and by the verifier
(`Verifier.Project`).
-/

open Lean

namespace Generator.Describe

open Flowtract.Describe
open Generator.Schemas (ctorApp text list signature notLiteral)

/-- The types whose shape the reading relies on. -/
def shapeTypes : List Name :=
  [``Block, ``Scene, ``Confirm, ``OverviewText, ``OutlineText, ``RequirementText, ``ConditionText]

/-- Per type its constructors in order, each with its signature. -/
def shapeOf (env : Environment) : List (String × List (String × List (String × String))) :=
  shapeTypes.map fun t =>
    (t.toString,
      match env.find? t with
      | some (.inductInfo v) =>
        v.ctors.map fun c =>
          (c.toString, ((env.find? c).map fun ci => signature ci.type).getD [])
      | _ => [])

open Lean Elab Term in
/-- The shape of the types in the environment this program is compiled in, as a literal. -/
elab "describe_shape%" : term => do
  return toExpr (shapeOf (← getEnv))

def expectedShape : List (String × List (String × List (String × String))) := describe_shape%

/-- The first type whose shape in the loaded environment is not the one this program was
compiled with. -/
def shapeFault? (env : Environment) : Option String :=
  ((shapeOf env).zip expectedShape).findSome? fun (actual, expected) =>
    if actual = expected then none else some expected.1

def block (what : String) (e : Expr) : Except String Block :=
  match ctorApp e with
  | some (``Block.heading, #[t]) => return .heading (← text what t)
  | some (``Block.paragraph, #[t]) => return .paragraph (← text what t)
  | some (``Block.list, #[xs]) => do return .list (← (← list what xs).mapM (text what))
  | _ => notLiteral (what ++ ": a heading, a paragraph or a list") e

def blocks (what : String) (e : Expr) : Except String Text := do
  (← list what e).mapM (block what)

def scene (what : String) (e : Expr) : Except String (Option Scene) :=
  match ctorApp e with
  | some (``Option.none, #[_]) => pure none
  | some (``Option.some, #[_, s]) =>
    match ctorApp s with
    | some (``Scene.mk, #[w, u, v]) => do
      return some { who := ← text what w, situation := ← text what u, wants := ← text what v }
    | _ => notLiteral (what ++ ": a usage scene") s
  | _ => notLiteral (what ++ ": an optional usage scene") e

def confirms (what : String) (e : Expr) : Except String (List Confirm) := do
  (← list what e).mapM fun c =>
    match ctorApp c with
    | some (``Confirm.mk, #[w, h]) => do return { what := ← text what w, how := ← text what h }
    | _ => notLiteral (what ++ ": something to confirm outside") c

def overviewText (what : String) (e : Expr) : Except String OverviewText :=
  let w := what ++ ": description"
  match ctorApp e with
  | some (``OverviewText.mk, #[su, sc, oos, cf, li, no, st]) => do
    return { summary := ← blocks w su, scope := ← blocks w sc, outOfScope := ← blocks w oos
             confirm := ← confirms w cf, limits := ← blocks w li, notes := ← blocks w no
             state := ← blocks w st }
  | _ => notLiteral w e

def outlineText (what : String) (e : Expr) : Except String OutlineText :=
  let w := what ++ ": description"
  match ctorApp e with
  | some (``OutlineText.mk, #[su, sc, oos, no, st]) => do
    return { summary := ← blocks w su, scope := ← blocks w sc, outOfScope := ← blocks w oos
             notes := ← blocks w no, state := ← blocks w st }
  | _ => notLiteral w e

def requirementText (what : String) (e : Expr) : Except String RequirementText :=
  let w := what ++ ": description"
  match ctorApp e with
  | some (``RequirementText.mk, #[su, sc, oos, cf, te, li, tr, no, st]) => do
    return { summary := ← blocks w su, scope := ← blocks w sc, outOfScope := ← blocks w oos
             confirm := ← confirms w cf, technical := ← blocks w te, limits := ← blocks w li
             trust := ← blocks w tr, notes := ← blocks w no, state := ← blocks w st }
  | _ => notLiteral w e

def conditionText (what : String) (e : Expr) : Except String ConditionText :=
  let w := what ++ ": description"
  match ctorApp e with
  | some (``ConditionText.mk, #[su, sn, sc, oos, cf, te, me, li, tr, im, no, st, nf]) => do
    return { summary := ← blocks w su, scene := ← scene w sn, scope := ← blocks w sc
             outOfScope := ← blocks w oos, confirm := ← confirms w cf, technical := ← blocks w te
             method := ← blocks w me, limits := ← blocks w li, trust := ← blocks w tr
             implementation := ← blocks w im, notes := ← blocks w no, state := ← blocks w st
             notFormal := ← blocks w nf }
  | _ => notLiteral w e

/-- Whether a field holds a structured description: the constructor of one of the four
structures. -/
def isDescription (e : Expr) : Bool :=
  match ctorApp e with
  | some (n, _) =>
    [``OverviewText.mk, ``OutlineText.mk, ``RequirementText.mk, ``ConditionText.mk].contains n
  | none => false

/-- A description read with the reader of its kind, after the check of the shapes. -/
def checked {α : Type} (env : Environment) (reader : String → Expr → Except String α)
    (what : String) (e : Expr) : Except String α := do
  if let some t := shapeFault? env then
    throw s!"{what}: the project was built with a declaration of {t} that is not the one this program reads (another version of the formal package)"
  reader what e

end Generator.Describe
