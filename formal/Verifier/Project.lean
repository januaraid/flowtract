import Lean
import Flowtract.Spec
import Generator.Schemas

/-!
# Verifier.Project — reading a compiled Lean project

What the verifier reads from the compiled modules of the user's project, and how:

* **The modules are loaded as data.** `Lean.importModules` maps the compiled files into
  memory and builds the table of constants. Extension states are not built and no
  initializer of a module is run, so **no code of the project is evaluated by this
  program**. (The build that produced the files — `lake build`, started by the shell — did
  run the code of the project: its lakefile, its macros and elaborators. And a compiled
  file is read as the Lean runtime wrote it: a file that is not what Lean wrote can make
  this program fail in any way. Neither is restricted here.)
* **The requirement systems and the evidence are read as literals**: the value of the
  constant is walked as a term built from list constructors, the constructors of the types
  of `Flowtract.Spec`, text literals and name literals. Local definitions Lean introduces
  inside one value (`let`) are substituted and annotations are skipped; anything else — a
  reference to another constant, a function application, a computation — is an error (the
  constant "is not a literal").
* **The shape of a named constant** (`Flowtract.Spec.ConstShape`) is read the same way: a
  constant whose type is `Flowtract.ReqDef`, written as a structure instance whose
  `target` and `columns` are literals, is a statement; a constant of type
  `Flowtract.AssumptionDef` whose `tables` and `absent` are literals is an assumption;
  everything else is `other`.

The constructors are recognised by name and their arguments are taken by position, in the
order of the declarations this program was compiled with. That the project was compiled
against declarations of the same shape is checked before anything is read (`shapeFault?`,
as `Generator.Schemas` does for the declared schemas).

All of this is program code: a trust boundary, not specification.
-/

open Lean

namespace Verifier.Project

open Flowtract
open Generator.Schemas (peel ctorApp text list signature)

/-- The types whose shape the reading relies on. -/
def shapeTypes : List Name :=
  [``ObligationKind, ``Spec.Proposition, ``Spec.Condition, ``Spec.Requirement, ``Spec.System,
    ``Spec.Evidence, ``ReqDef, ``AssumptionDef, ``Sql.SqlType]

/-- Per type its constructors in order, each with its signature (`Generator.Schemas.signature`). -/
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
elab "spec_shape%" : term => do
  return toExpr (shapeOf (← getEnv))

/-- The shape this program was compiled with. -/
def expectedShape : List (String × List (String × List (String × String))) := spec_shape%

/-- The first type whose shape in the loaded environment is not the one this program was
compiled with. -/
def shapeFault? (env : Environment) : Option String :=
  ((shapeOf env).zip expectedShape).findSome? fun (actual, expected) =>
    if actual = expected then none else some expected.1

def notLiteral {α : Type} (what : String) (e : Expr) : Except String α :=
  .error s!"{what}: not a literal (found {(toString (peel e)).take 80})"

/-- A name literal (`` `a.b `` or ``` ``a.b ```). -/
def name (what : String) (e : Expr) : Except String Name :=
  match Generator.litName (peel e) with
  | some n => .ok n
  | none => notLiteral (what ++ ": a name") e

def names (what : String) (e : Expr) : Except String (List Name) := do
  (← list what e).mapM (name what)

def kind (what : String) (e : Expr) : Except String ObligationKind :=
  match ctorApp e with
  | some (``ObligationKind.post, #[]) => .ok .post
  | some (``ObligationKind.success, #[]) => .ok .success
  | _ => notLiteral (what ++ ": a kind of proposition") e

def proposition (what : String) (e : Expr) : Except String Spec.Proposition :=
  match ctorApp e with
  | some (``Spec.Proposition.mk, #[i, k, s, as]) => do
    let id ← text (what ++ ": the identifier of a proposition") i
    let what := what ++ ": proposition " ++ id
    return { id, kind := ← kind what k, statement := ← name what s, assumptions := ← names what as }
  | _ => notLiteral (what ++ ": a proposition") e

def condition (what : String) (e : Expr) : Except String Spec.Condition :=
  match ctorApp e with
  | some (``Spec.Condition.mk, #[t, ps]) => do
    return { text := ← text (what ++ ": the text of a condition") t
             propositions := ← (← list what ps).mapM (proposition what) }
  | _ => notLiteral (what ++ ": a condition") e

def requirement (what : String) (e : Expr) : Except String Spec.Requirement :=
  match ctorApp e with
  | some (``Spec.Requirement.mk, #[i, t, p, cs]) => do
    let id ← text (what ++ ": the identifier of a requirement") i
    let what := what ++ ": requirement " ++ id
    return { id, title := ← text what t, purpose := ← text what p
             conditions := ← (← list what cs).mapM (condition what) }
  | _ => notLiteral (what ++ ": a requirement") e

def system (what : String) (e : Expr) : Except String Spec.System :=
  match ctorApp e with
  | some (``Spec.System.mk, #[tg, t, p, rs, cas]) => do
    let target ← text (what ++ ": the target of a requirement system") tg
    let what := what ++ ": " ++ target
    return { target, title := ← text what t, purpose := ← text what p
             requirements := ← (← list what rs).mapM (requirement what)
             commonAssumptions := ← names what cas }
  | _ => notLiteral (what ++ ": a requirement system") e

def evidence (what : String) (e : Expr) : Except String Spec.Evidence :=
  match ctorApp e with
  | some (``Spec.Evidence.mk, #[p, k, prf, used, w, uw]) => do
    let proposition ← text (what ++ ": the proposition of an item of evidence") p
    let what := what ++ ": evidence for " ++ proposition
    let usedWitness ← match ctorApp uw with
      | some (``Option.none, #[_]) => pure none
      | some (``Option.some, #[_, n]) => do pure (some (← name what n))
      | _ => notLiteral (what ++ ": an optional name") uw
    return { proposition, kind := ← kind what k, proof := ← name what prf
             used := ← names what used, witness := ← name what w, usedWitness }
  | _ => notLiteral (what ++ ": an item of evidence") e

/-- The value of a constant whose type is `List T`, written as such, as the list of its elements. -/
def listConstant (env : Environment) (constant element : Name) : Except String (List Expr) := do
  let c := constant.toString
  if let some t := shapeFault? env then
    throw s!"{c}: the project was built with a declaration of {t} that is not the one this program reads (another version of the formal package); nothing was read"
  let some ci := env.find? constant
    | throw s!"{c}: no such constant in the compiled project"
  let typeOk := match peel ci.type with
    | .app (.const ``List _) (.const t _) => t == element
    | _ => false
  if !typeOk then throw s!"{c}: the type of the constant is not List {element}"
  let some value := ci.value? | throw s!"{c}: the constant has no value"
  list c value

/-- The requirement systems the constant states. -/
def readSystems (env : Environment) (constant : Name) : Except String (List Spec.System) := do
  (← listConstant env constant ``Spec.System).mapM (system constant.toString)

/-- The evidence the constant states. -/
def readEvidence (env : Environment) (constant : Name) : Except String (List Spec.Evidence) := do
  (← listConstant env constant ``Spec.Evidence).mapM (evidence constant.toString)

def sqlType (e : Expr) : Option Sql.SqlType :=
  match ctorApp e with
  | some (``Sql.SqlType.bool, #[]) => some .bool
  | some (``Sql.SqlType.int64, #[]) => some .int64
  | _ => none

def texts (e : Expr) : Option (List String) :=
  match list "" e with
  | .ok xs => xs.mapM fun x => (text "" x).toOption
  | .error _ => none

/-- **What a named constant is** (`Flowtract.Spec.ConstShape`), read from its type and from
its value as written. `none`: no constant of that name. -/
def shapeOfConst (env : Environment) (n : Name) : Option Spec.ConstShape := do
  let ci ← env.find? n
  let head := match peel ci.type with
    | .const t _ => some t
    | _ => none
  let value := ci.value?.bind fun v => ctorApp v
  match head, value with
  | some ``ReqDef, some (``ReqDef.mk, #[tg, cols, _]) =>
    let columns := match list "" cols with
      | .ok xs => xs.mapM sqlType
      | .error _ => none
    match (text "" tg).toOption, columns with
    | some target, some columns => pure (.statement target columns)
    | _, _ => pure .other
  | some ``AssumptionDef, some (``AssumptionDef.mk, #[ts, ab, _]) =>
    match texts ts, texts ab with
    | some tables, some absent => pure (.assumption tables absent)
    | _, _ => pure .other
  | _, _ => pure .other

end Verifier.Project
