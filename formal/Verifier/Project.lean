import Lean
import Flowtract.Spec
import Flowtract.Verify.Counterexample
import Generator.Describe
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
* **The texts for people are display data and are not certified.** The field `description`
  of a system, of a requirement and of a condition (`Flowtract.Describe`) is skipped: whatever
  it holds it is read as the empty description — but for one field: why a condition has no formal
  proposition (`notFormal`), which the report prints beside the condition. The title and the purpose of a system and of
  a requirement and the words of a condition are read only for the report and the work
  package (`displayText`): a text literal as it is, anything else — a shared constant, a
  computed text — as `Spec.notReadText`, never by evaluating it. The certified tree leaves
  all of these out (`Spec.systemsTree`), so they can neither change the verdict nor end the
  run (`Verify.outcome_of_systemTree`). The catalog reads them, leniently
  (`Generator.Structured`).
* **The shape of a named constant** (`Flowtract.Spec.ConstShape`) is read the same way: a
  constant whose type is `Flowtract.ReqDef`, written as a structure instance whose
  `target` and `columns` are literals, is a statement; a constant of type
  `Flowtract.AssumptionDef` whose `tables` and `absent` are literals is an assumption;
  everything else is `other`.
* **The data of a counterexample** (`Flowtract.Verify.Counterexample`) are read the same
  way (`counterexample`): the tables, rows and values written out — `Value.int n`,
  `Value.bool b`, `none`, `some (.int n)`, `some (.bool b)`, integer numerals with or
  without a minus sign —, the outcome, the note and the stated cause of a failure (node,
  part of the query, row, kind of error, optionally a function and its argument values).
  What is read here is checked by the
  kernel against the constant itself before it counts (`Verify.certPostRefutes_intro`:
  the tree of the constant must be the tree of what was read), so a defect of this reader
  makes a candidate not confirmed and never confirms one.

The constructors are recognised by name and their arguments are taken by position, in the
order of the declarations this program was compiled with. That the project was compiled
against declarations of the same shape is checked before anything is read (`shapeFault?`,
as `Generator.Schemas` does for the declared schemas).

All of this is program code: a trust boundary, not specification.
-/

open Lean

namespace Verifier.Project

open Flowtract
open Generator.Schemas (peel ctorApp text list signature number notLiteral)

/-- The types whose shape the reading relies on. -/
def shapeTypes : List Name :=
  [``ObligationKind, ``Spec.Proposition, ``Spec.Condition, ``Spec.Requirement, ``Spec.System,
    ``Spec.Evidence, ``ReqDef, ``OutputColumn, ``AssumptionDef, ``GoogleSql.SqlType, ``GoogleSql.Datum, ``Outcome,
    ``Verify.Counterexample, ``Verify.Cause, ``GoogleSql.ErrorPart, ``GoogleSql.SqlError, ``GoogleSql.FnRef]

/-- Per type its constructors in order, each with its signature (`Generator.Schemas.signature`). -/
def shapeOf (env : Environment) : List (String × List (String × List (String × String))) :=
  shapeTypes.map fun t =>
    (if env.contains t then t.toString else "",
      match env.find? t with
      | some (.inductInfo v) =>
        v.ctors.map fun c =>
          (c.toString, ((env.find? c).map fun ci => signature ci.type).getD [])
      | _ => [])

/-- The module each type is declared in (empty: not declared). -/
def modulesOf (env : Environment) : List String :=
  shapeTypes.map fun t => ((Generator.moduleOf env t).map toString).getD ""

open Lean Elab Term in
/-- The shape of the types in the environment this program is compiled in, as a literal. -/
elab "spec_shape%" : term => do
  return toExpr (shapeOf (← getEnv))

open Lean Elab Term in
/-- The modules of the types in that environment, as a literal. -/
elab "spec_modules%" : term => do
  return toExpr (modulesOf (← getEnv))

/-- The modules the types are declared in, as this program was compiled. -/
def expectedModules : List String := spec_modules%

/-- The shape this program was compiled with. -/
def expectedShape : List (String × List (String × List (String × String))) := spec_shape%

/-- The first type whose shape in the loaded environment is not the one this program was
compiled with. A type is excused only if the module that declares it is not loaded at all: no value
the project states has it (a project of requirements alone loads no type of evidence). A module
that is loaded and does not declare the type is another formal package. -/
def shapeFault? (env : Environment) : Option String :=
  let loaded := env.header.moduleNames.toList.map toString
  (((shapeOf env).zip expectedShape).zip expectedModules).findSome? fun ((actual, expected), module) =>
    if (actual.1 = "" && !loaded.contains module) || actual = expected then none else some expected.1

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

/-- A text for people (a title, a purpose, the words of a condition): the text where it is a
text literal, `Spec.notReadText` otherwise. Never a reason to refuse: these texts are display
data (`Spec.System.withoutDisplay`). -/
def displayText (e : Expr) : String :=
  match text "" e with
  | .ok t => t
  | .error _ => Spec.notReadText

/-- Why a condition is not formalized, as its author wrote it: for the report only. Text literals as they
are, anything else as `Spec.notReadText`; never a reason to refuse. -/
def notFormal (env : Environment) (e : Expr) : Describe.Text :=
  match (Generator.Describe.checked env (fun w e => match ctorApp e with
      | some (``Describe.ConditionText.mk, xs) =>
        match xs.back? with
        | some x => Generator.Describe.blocks w x
        | none => notLiteral w e
      | _ => notLiteral w e) "" e) with
  | .ok t => t
  | .error _ => [.paragraph Spec.notReadText]

def condition (env : Environment) (what : String) (e : Expr) : Except String Spec.Condition :=
  match ctorApp e with
  | some (``Spec.Condition.mk, #[t, ps, d]) => do
    let propositions ← (← list what ps).mapM (proposition what)
    return { text := displayText t, propositions
             description := { notFormal := if propositions.isEmpty then notFormal env d else [] } }
  | _ => notLiteral (what ++ ": a condition") e

def requirement (env : Environment) (what : String) (e : Expr) : Except String Spec.Requirement :=
  match ctorApp e with
  | some (``Spec.Requirement.mk, #[i, t, p, cs, _]) => do
    let id ← text (what ++ ": the identifier of a requirement") i
    let what := what ++ ": requirement " ++ id
    return { id, title := displayText t, purpose := displayText p
             conditions := ← (← list what cs).zipIdx.mapM fun (c, k) =>
               condition env (what ++ ": condition " ++ toString (k + 1)) c }
  | _ => notLiteral (what ++ ": a requirement") e

def system (env : Environment) (what : String) (e : Expr) : Except String Spec.System :=
  match ctorApp e with
  | some (``Spec.System.mk, #[tg, t, p, rs, cas, _]) => do
    let target ← text (what ++ ": the target of a requirement system") tg
    let what := what ++ ": " ++ target
    return { target, title := displayText t, purpose := displayText p
             requirements := ← (← list what rs).mapM (requirement env what)
             commonAssumptions := ← names what cas }
  | _ => notLiteral (what ++ ": a requirement system") e

def evidence (what : String) (e : Expr) : Except String Spec.Evidence :=
  match ctorApp e with
  | some (``Spec.Evidence.mk, #[p, k, prf, used, w, uw, cx]) => do
    let proposition ← text (what ++ ": the proposition of an item of evidence") p
    let what := what ++ ": evidence for " ++ proposition
    let optName (e : Expr) : Except String (Option Name) :=
      match ctorApp e with
      | some (``Option.none, #[_]) => pure none
      | some (``Option.some, #[_, n]) => do pure (some (← name what n))
      | _ => notLiteral (what ++ ": an optional name") e
    return { proposition, kind := ← kind what k, proof := ← name what prf
             used := ← names what used, witness := ← name what w, usedWitness := ← optName uw
             counterexample := ← optName cx }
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
  (← listConstant env constant ``Spec.System).mapM (system env constant.toString)

/-- The evidence the constant states. -/
def readEvidence (env : Environment) (constant : Name) : Except String (List Spec.Evidence) := do
  (← listConstant env constant ``Spec.Evidence).mapM (evidence constant.toString)

/-- An integer written as a numeral, with or without a minus sign. -/
partial def int (what : String) (e : Expr) : Except String Int :=
  let e := peel e
  match e.nat? with
  | some n => .ok n
  | none =>
    match e.getAppFn, e.getAppArgs with
    | .const ``OfNat.ofNat _, #[_, n, _] => do return Int.ofNat (← number what n)
    | .const ``Int.ofNat _, #[n] => do return Int.ofNat (← number what n)
    | .const ``Int.negSucc _, #[n] => do return Int.negSucc (← number what n)
    | .const ``Neg.neg _, #[_, _, x] => do return - (← int what x)
    | _, _ => notLiteral (what ++ ": an integer") e

def bool (what : String) (e : Expr) : Except String Bool :=
  match ctorApp e with
  | some (``Bool.true, #[]) => .ok true
  | some (``Bool.false, #[]) => .ok false
  | _ => notLiteral (what ++ ": TRUE or FALSE") e

def datum (what : String) (e : Expr) : Except String GoogleSql.Datum :=
  match ctorApp e with
  | some (``GoogleSql.Datum.int, #[n]) => do return .int (← int what n)
  | some (``GoogleSql.Datum.bool, #[b]) => do return .bool (← bool what b)
  | _ => notLiteral (what ++ ": a value") e

/-- A value of the value model: `Value.int n`, `Value.bool b`, `none`, `some d`. -/
def value (what : String) (e : Expr) : Except String GoogleSql.Value :=
  match ctorApp e with
  | some (``GoogleSql.Value.int, #[n]) => do return some (.int (← int what n))
  | some (``GoogleSql.Value.bool, #[b]) => do return some (.bool (← bool what b))
  | some (``Option.none, #[_]) => .ok none
  | some (``Option.some, #[_, d]) => do return some (← datum what d)
  | _ => notLiteral (what ++ ": a value (Value.int n, Value.bool b or none)") e

def rows (what : String) (e : Expr) : Except String GoogleSql.Table := do
  (← list what e).mapM fun r => do (← list what r).mapM (value what)

def errorPart (what : String) (e : Expr) : Except String GoogleSql.ErrorPart :=
  match ctorApp e with
  | some (``GoogleSql.ErrorPart.filter, #[]) => .ok .filter
  | some (``GoogleSql.ErrorPart.filterNotBool, #[]) => .ok .filterNotBool
  | some (``GoogleSql.ErrorPart.select, #[i]) => do return .select (← number what i)
  | _ => notLiteral (what ++ ": a part of a query (.filter, .filterNotBool or .select i)") e

def sqlError (what : String) (e : Expr) : Except String GoogleSql.SqlError :=
  match ctorApp e with
  | some (``GoogleSql.SqlError.overflow, #[]) => .ok .overflow
  | some (``GoogleSql.SqlError.unknownColumn, #[]) => .ok .unknownColumn
  | some (``GoogleSql.SqlError.unknownTable, #[]) => .ok .unknownTable
  | some (``GoogleSql.SqlError.typeMismatch, #[]) => .ok .typeMismatch
  | some (``GoogleSql.SqlError.unformalized, #[]) => .ok .unformalized
  | _ => notLiteral (what ++ ": a kind of error") e

/-- The stated cause of a failure, written as a structure instance of literals. -/
def cause (what : String) (e : Expr) : Except String Verify.Cause :=
  match ctorApp e with
  | some (``Verify.Cause.mk, #[n, p, r, er, call]) => do
    let call ← match ctorApp call with
      | some (``Option.none, #[_]) => pure none
      | some (``Option.some, #[_, x]) =>
        match ctorApp x with
        | some (``Prod.mk, #[_, _, f, vs]) =>
          match ctorApp f with
          | some (``GoogleSql.FnRef.mk, #[i, sf]) => do
            pure (some (({ id := ← text (what ++ ": the name of a function") i, safe := ← bool what sf } : GoogleSql.FnRef),
              ← (← list what vs).mapM (value what)))
          | _ => notLiteral (what ++ ": a function (⟨\"name\", false⟩)") f
        | _ => notLiteral (what ++ ": a pair of a function and its argument values") x
      | _ => notLiteral (what ++ ": an optional call") call
    return { node := ← text (what ++ ": the name of a node") n, part := ← errorPart what p,
             row := ← (← list what r).mapM (value what), error := ← sqlError what er, call }
  | _ => notLiteral (what ++ ": a stated cause") e

/-- **The data of a counterexample**, read from the value of the constant as a literal. -/
def counterexample (env : Environment) (constant : Name) : Except String Verify.Counterexample := do
  let c := constant.toString
  if let some t := shapeFault? env then
    throw s!"{c}: the project was built with a declaration of {t} that is not the one this program reads"
  let some ci := env.find? constant | throw s!"{c}: no such constant in the compiled project"
  let typeOk := match peel ci.type with
    | .const t _ => t == ``Verify.Counterexample
    | _ => false
  if !typeOk then throw s!"{c}: the type of the constant is not Flowtract.Verify.Counterexample"
  let some v := ci.value? | throw s!"{c}: the constant has no value"
  match ctorApp v with
  | some (``Verify.Counterexample.mk, #[ins, out, note, cs]) =>
    let inputs ← (← list c ins).mapM fun x =>
      match ctorApp x with
      | some (``Prod.mk, #[_, _, n, t]) => do
        return ((← text (c ++ ": the name of an input table") n), (← rows c t))
      | _ => notLiteral (c ++ ": a pair of a table name and its rows") x
    let outcome ← match ctorApp out with
      | some (``Outcome.success, #[_, t]) => do pure (Outcome.success (← rows c t))
      | some (``Outcome.failure, #[_]) => pure Outcome.failure
      | some (``Outcome.divergence, #[_]) => pure Outcome.divergence
      | _ => notLiteral (c ++ ": an outcome (.success rows or .failure)") out
    let cause ← match ctorApp cs with
      | some (``Option.none, #[_]) => pure none
      | some (``Option.some, #[_, x]) => do pure (some (← cause c x))
      | _ => notLiteral (c ++ ": an optional stated cause") cs
    return { inputs, outcome, note := ← text (c ++ ": the note") note, cause }
  | _ => notLiteral (c ++ ": the data of a counterexample") v

def sqlType (e : Expr) : Option GoogleSql.SqlType :=
  match ctorApp e with
  | some (``GoogleSql.SqlType.bool, #[]) => some .bool
  | some (``GoogleSql.SqlType.int64, #[]) => some .int64
  | _ => none

/-- A term with the definitions it is named by replaced by their values: a list of columns that
several statements share is a constant of the project. Only definitions are unfolded, nothing is
evaluated. -/
partial def named (env : Environment) (e : Expr) (fuel : Nat := 16) : Expr :=
  match peel e, fuel with
  | .const n _, fuel + 1 =>
    match env.find? n with
    | some (.defnInfo d) => named env d.value fuel
    | _ => peel e
  | e, _ => e

/-- The columns a statement states, each by its name and type. -/
def outputColumns (env : Environment) (e : Expr) : Option (List OutputColumn) :=
  match list "" (named env e) with
  | .ok xs => xs.mapM fun x =>
    match ctorApp (named env x) with
    | some (``OutputColumn.mk, #[n, t]) =>
      match (text "" (named env n)).toOption, sqlType (named env t) with
      | some n, some t => some ⟨n, t⟩
      | _, _ => none
    | _ => none
  | .error _ => none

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
    match (text "" tg).toOption, outputColumns env cols with
    | some target, some columns => pure (.statement target columns)
    | _, _ => pure .other
  | some ``AssumptionDef, some (``AssumptionDef.mk, #[ts, ab, _]) =>
    match texts ts, texts ab with
    | some tables, some absent => pure (.assumption tables absent)
    | _, _ => pure .other
  | _, _ => pure .other

end Verifier.Project
