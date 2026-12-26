import Lean
import Flowtract.Spec
import Flowtract.Verify.Counterexample
import Flowtract.Verify.Records
import Flowtract.Verify.Reads
import Generator.Describe
import Generator.Schemas
import Generator.Types
import Verifier.Quote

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
  `Flowtract.AssumptionDef` whose `tables` is a literal, or which is written
  with one of the definitions `assumptionForms` and the names as literals, is an assumption;
  everything else is `other`.
* **The data of a counterexample** (`Flowtract.Verify.Counterexample`) are read the same
  way (`counterexample`): the tables, rows and values written out — `none`, `Value.int n`,
  `Value.bool b`, `Value.str s`, `some d` for a value `d` of any type of the value model, integer
  numerals with or without a minus sign —, the days on which nodes run, the answers assumed for external
  calls, what the run shows, the note and the stated cause of a failure (node, position of the operator in
  the plan, number of the expression, row, kind of error).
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
    ``Spec.Evidence, ``ReqDef, ``OutputColumn, ``AssumptionDef, ``GoogleSql.Core.SqlType, ``GoogleSql.Core.Datum,
    ``Verify.Counterexample, ``Verify.ExternalAnswer, ``Verify.Shown, ``GoogleSql.Core.Callee,
    ``Verify.Reference, ``GoogleSql.Core.BuiltinValue, ``GoogleSql.Core.BuiltinFn, ``GoogleSql.Core.NodeCause, ``GoogleSql.Core.Cause, ``GoogleSql.Core.Err, ``GoogleSql.Core.SizeKind]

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
  | some (``Spec.Evidence.mk, #[p, k, prf, used, w, uw, cx, tg]) => do
    let proposition ← text (what ++ ": the proposition of an item of evidence") p
    let what := what ++ ": evidence for " ++ proposition
    let optName (e : Expr) : Except String (Option Name) :=
      match ctorApp e with
      | some (``Option.none, #[_]) => pure none
      | some (``Option.some, #[_, n]) => do pure (some (← name what n))
      | _ => notLiteral (what ++ ": an optional name") e
    return { proposition, kind := ← kind what k, proof := ← name what prf
             used := ← names what used, witness := ← name what w, usedWitness := ← optName uw
             counterexample := ← optName cx
             target := ← match ctorApp tg with
               | some (``Option.none, #[_]) => pure none
               | some (``Option.some, #[_, t]) => do pure (some (← text what t))
               | _ => notLiteral (what ++ ": the target") tg }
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

open GoogleSql.Core (Datum Value Table Callee Err SizeKind Cause NodeCause)

def option {α : Type} (what : String) (read : Expr → Except String α) (e : Expr) : Except String (Option α) :=
  match ctorApp e with
  | some (``Option.none, #[_]) => .ok none
  | some (``Option.some, #[_, x]) => (read x).map some
  | _ => notLiteral what e

mutual
partial def datum (what : String) (e : Expr) : Except String Datum :=
  match ctorApp e with
  | some (``Datum.int, #[n]) => do return .int (← int what n)
  | some (``Datum.bool, #[b]) => do return .bool (← bool what b)
  | some (``Datum.str, #[s]) => do return .str (← text what s)
  | some (``Datum.date, #[n]) => do return .date (← int what n)
  | some (``Datum.timestamp, #[n]) => do return .timestamp (← int what n)
  | some (``Datum.json, #[s]) => do return .json (← text what s)
  | some (``Datum.numeric, #[n]) => do return .numeric (← int what n)
  | some (``Datum.bignumeric, #[n]) => do return .bignumeric (← int what n)
  | some (``Datum.bytes, #[bs]) => do
    return .bytes (← (← list what bs).mapM fun b => do
      let (.const ``OfNat.ofNat _, #[_, k, _]) := ((peel b).getAppFn, (peel b).getAppArgs) | notLiteral (what ++ ": a byte (a number up to 255)") b
      let k ← number what k
      if k < 256 then return UInt8.ofNat k else notLiteral (what ++ ": a byte (a number up to 255)") b)
  | some (``Datum.time, #[n]) => do return .time (← int what n)
  | some (``Datum.datetime, #[n]) => do return .datetime (← int what n)
  | some (``Datum.interval, #[m, d, u]) => do return .interval (← int what m) (← int what d) (← int what u)
  | some (``Datum.geography, #[s]) => do return .geography (← text what s)
  | some (``Datum.range, #[a, b]) => do return .range (← option what (int what) a) (← option what (int what) b)
  | some (``Datum.arr, #[xs]) => do return .arr (← (← list what xs).mapM (value what))
  | some (``Datum.struct, #[xs]) => do return .struct (← (← list what xs).mapM (value what))
  | some (``Datum.float, #[x]) =>
    match (peel x).getAppFn, (peel x).getAppArgs with
    | .const ``Float.Model.ofBits _, #[n] => do
      match (peel n).getAppFn, (peel n).getAppArgs with
      | .const ``OfNat.ofNat _, #[_, k, _] => return .float (.ofBits (UInt64.ofNat (← number what k)))
      | .const ``UInt64.ofNat _, #[k] => return .float (.ofBits (UInt64.ofNat (← number what k)))
      | _, _ => notLiteral (what ++ ": the bits of a FLOAT64") n
    | _, _ => notLiteral (what ++ ": a FLOAT64 (.ofBits n)") x
  | _ => notLiteral (what ++ ": a value") e
/-- A value of the value model: `none` (NULL), `some d`, `Value.int n`, `Value.bool b`, `Value.str s`. -/
partial def value (what : String) (e : Expr) : Except String Value :=
  match ctorApp e with
  | some (``Value.int, #[n]) => do return some (.int (← int what n))
  | some (``Value.bool, #[b]) => do return some (.bool (← bool what b))
  | some (``Value.str, #[s]) => do return some (.str (← text what s))
  | some (``Value.null, #[]) => .ok none
  | some (``Option.none, #[_]) => .ok none
  | some (``Option.some, #[_, d]) => do return some (← datum what d)
  | _ => notLiteral (what ++ ": a value (none, some d, Value.int n, Value.bool b or Value.str s)") e
end

def row (what : String) (e : Expr) : Except String (List Value) := do (← list what e).mapM (value what)

def rows (what : String) (e : Expr) : Except String Table := do (← list what e).mapM (row what)

def err (what : String) (e : Expr) : Except String Err :=
  match ctorApp e with
  | some (``Err.overflow, #[]) => .ok .overflow
  | some (``Err.divByZero, #[]) => .ok .divByZero
  | some (``Err.outOfRange, #[]) => .ok .outOfRange
  | some (``Err.argument, #[]) => .ok .argument
  | some (``Err.manyRows, #[]) => .ok .manyRows
  | some (``Err.nullElement, #[]) => .ok .nullElement
  | some (``Err.external, #[]) => .ok .external
  | some (``Err.iterations, #[]) => .ok .iterations
  | some (``Err.unknownColumn, #[]) => .ok .unknownColumn
  | some (``Err.unknownTable, #[]) => .ok .unknownTable
  | some (``Err.typeMismatch, #[]) => .ok .typeMismatch
  | some (``Err.size, #[k]) =>
    match ctorApp k with
    | some (``SizeKind.count, #[]) => .ok (.size .count)
    | some (``SizeKind.rowNumber, #[]) => .ok (.size .rowNumber)
    | some (``SizeKind.length, #[]) => .ok (.size .length)
    | _ => notLiteral (what ++ ": a kind of size") k
  | _ => notLiteral (what ++ ": a kind of error") e

/-- A cell of the row of a stated cause. Without `some` Lean lifts `Value.int 0` into the outer `Option`, and the constant holds no literal. -/
def cell (what : String) (e : Expr) : Except String (Option Value) :=
  match ctorApp e with
  | some (``Bind.bind, _) => .error (what ++ ": a value in the row of the stated cause is written without `some`. What to do: write `some (Value.int 0)` for a value, `some none` for a NULL, and `none` for a column that is not computed yet")
  | _ => option (what ++ ": a value of the row of the stated cause (`some (Value.int 0)`, `some none` for a NULL, `none` for a column that is not computed yet)") (value what) e

/-- The stated cause of a failure, written as a structure instance of literals. -/
def cause (what : String) (e : Expr) : Except String NodeCause :=
  match ctorApp e with
  | some (``NodeCause.mk, #[n, c]) =>
    match ctorApp c with
    | some (``Cause.mk, #[p, x, s, r, er]) => do
      return { node := ← text (what ++ ": the name of a node") n
               at_ := { path := ← (← list what p).mapM (number (what ++ ": a position in the plan"))
                        expr := ← option (what ++ ": the number of an expression") (number what) x
                        sub := ← (← list what s).mapM (number (what ++ ": a position in the expression"))
                        row := ← (← list what r).mapM (cell what)
                        err := ← err what er } }
    | _ => notLiteral (what ++ ": a stated cause") c
  | _ => notLiteral (what ++ ": a stated cause") e

def callee (what : String) (e : Expr) : Except String Callee :=
  match ctorApp e with
  | some (``Callee.mk, #[f, m, v]) => do return ⟨← text what f, ← option (what ++ ": a model") (text what) m, ← text what v⟩
  | _ => notLiteral (what ++ ": an external function ({ fn := \"name\" })") e

/-- A type of values written as a literal. -/
partial def valueType (what : String) (e : Expr) : Except String GoogleSql.Core.SqlType := do
  let simple : List GoogleSql.Core.SqlType := [.bool, .int64, .float64, .string, .date, .timestamp, .json, .numeric, .bignumeric, .bytes,
    .time, .datetime, .interval, .geography]
  match ctorApp e with
  | some (``GoogleSql.Core.SqlType.array, #[t]) => return .array (← valueType what t)
  | some (``GoogleSql.Core.SqlType.struct, #[fs]) =>
    return .struct (← (← list (what ++ ": the fields") fs).mapM fun f => match ctorApp f with
      | some (``Prod.mk, #[_, _, n, t]) => do return (← text what n, ← valueType what t)
      | _ => notLiteral (what ++ ": a field (name, type)") f)
  | some (``GoogleSql.Core.SqlType.range, #[r]) => match ctorApp r with
    | some (``GoogleSql.Core.RangeOf.date, #[]) => return .range .date
    | some (``GoogleSql.Core.RangeOf.datetime, #[]) => return .range .datetime
    | some (``GoogleSql.Core.RangeOf.timestamp, #[]) => return .range .timestamp
    | _ => notLiteral (what ++ ": the type of a range") r
  | some (c, #[]) => match simple.find? (fun t => (toExpr t).constName? == some c) with
    | some t => return t
    | none => notLiteral (what ++ ": a type") e
  | _ => notLiteral (what ++ ": a type") e

/-- Whether an expression is the constructors a `Ctor` tells, each with the last part of its name. -/
partial def isCtor (e : Expr) : GoogleSql.Core.Ctor → Bool
  | .nat n => e.nat? == some n || e.rawNatLit? == some n
  | .str s => (text "" e).toOption == some s
  | .type t => (valueType "" e).toOption == some t
  | .types ts => ((list "" e).bind (·.mapM (valueType ""))).toOption == some ts
  | .mk k as => match ctorApp e with
    | some (c, xs) => c.getString! == k && xs.size == as.length && (xs.toList.zip as).all fun x => isCtor x.1 x.2
    | none => false

/-- The functions of which only some facts are known, apart from those that exist once per type. -/
def untypedFns : List GoogleSql.Core.BuiltinFn :=
  let all (α : Type) [GoogleSql.Core.Partly α] : List α := GoogleSql.Core.Partly.all
  (all GoogleSql.Core.TextFact).map .text ++ (all GoogleSql.Core.NumberFact).map .number ++ (all GoogleSql.Core.ArrFact).map .arr ++
    (all GoogleSql.Core.TimeFact).map .time ++ (all GoogleSql.Core.CastFact).map .cast ++ (all GoogleSql.Core.JsonFact).map .json ++
    (all GoogleSql.Core.OtherFact).map .other ++ (all GoogleSql.Core.GeoFact).map .geo ++ (all GoogleSql.Core.CryptFact).map .crypt ++
    (all GoogleSql.Core.SketchFact).map .sketch ++ (all GoogleSql.Core.TwofoldFact).map .twofold

/-- A kind of function that exists once per list of types of arguments. -/
def typedKind (what : String) (e : Expr) : Except String GoogleSql.Core.TypedKind :=
  let kinds : List GoogleSql.Core.TypedKind := [.toJson, .toJsonString, .jsonArray, .jsonObject, .format, .typeName, .date, .contains,
    .jsonSet, .jsonArrayAppend, .jsonArrayInsert]
  let bad := notLiteral (what ++ ": a function whose values are left open") e
  match ctorApp e with
  | some (``GoogleSql.Core.TypedKind.castTo, #[t]) => (valueType what t).map .castTo
  | some (``GoogleSql.Core.TypedKind.castNested, #[t]) => (valueType what t).map .castNested
  | some (``GoogleSql.Core.TypedKind.castInner, #[t]) => (valueType what t).map .castInner
  | some (``GoogleSql.Core.TypedKind.raiseAs, #[t]) => (valueType what t).map .raiseAs
  | some (``GoogleSql.Core.TypedKind.groups, #[t]) => (valueType what t).map .groups
  | some (c, #[]) => match kinds.find? (fun x => (toExpr x).constName? == some c) with
    | some x => .ok x
    | none => bad
  | _ => bad

/-- A function whose values are left open. -/
def builtinFn (what : String) (e : Expr) : Except String GoogleSql.Core.BuiltinFn :=
  let bad := notLiteral (what ++ ": a function whose values are left open") e
  match ctorApp e with
  | some (``GoogleSql.Core.BuiltinFn.typed, #[f]) => match ctorApp f with
    | some (``GoogleSql.Core.TypedFact.mk, #[k, ts]) => do
      let kind ← typedKind what k
      let types ← (← list what ts).mapM (valueType what)
      return .typed ⟨kind, types⟩
    | _ => bad
  | some (``GoogleSql.Core.BuiltinFn.twofold, #[f]) => match ctorApp f with
    | some (``GoogleSql.Core.TwofoldFact.slice, #[t]) => (valueType what t).map fun t => .twofold (.slice t)
    | some (``GoogleSql.Core.TwofoldFact.rangeBucket, #[t]) => (valueType what t).map fun t => .twofold (.rangeBucket t)
    | _ => plain bad
  | _ => plain bad
where
  /-- One of those that exist once. -/
  plain (bad : Except String GoogleSql.Core.BuiltinFn) : Except String GoogleSql.Core.BuiltinFn :=
    match untypedFns.find? (isCtor e ·.ctor) with
    | some f => .ok f
    | none => bad

/-- The value a counterexample assumes for a function of which only some facts are known. -/
def builtinValue (what : String) (e : Expr) : Except String GoogleSql.Core.BuiltinValue :=
  match ctorApp e with
  | some (``GoogleSql.Core.BuiltinValue.mk, #[f, as, r, n]) => do
    let fn ← builtinFn what f
    return { fn, args := ← row what as, node := ← option (what ++ ": the name of a node, for a function whose result does not rest on its arguments alone") (text what) n
             result := ← (match ctorApp r with
               | some (``Except.ok, #[_, _, v]) => return .ok (← value what v)
               | some (``Except.error, #[_, _, y]) => return .error (← err what y)
               | _ => notLiteral (what ++ ": the result of a function (.ok value or .error .argument)") r) }
  | _ => notLiteral (what ++ ": an assumed value of a function") e

/-- The answer a counterexample assumes for one external call. -/
def externalAnswer (what : String) (e : Expr) : Except String Verify.ExternalAnswer :=
  match ctorApp e with
  | some (``Verify.ExternalAnswer.mk, #[n, p, f, cs, rs, a]) => do
    return { node := ← text (what ++ ": the name of a node") n
             place := ← (← list what p).mapM (number (what ++ ": the place of a call"))
             callee := ← callee what f, consts := ← row what cs, rows := ← rows what rs
             answer := ← option (what ++ ": an answer (some rows, or none for a failure)") (rows what) a }
  | _ => notLiteral (what ++ ": an assumed answer") e

/-- **The data of a counterexample**, read from the value of the constant as a literal. -/
def counterexample (env : Environment) (constant : Name) : Except String Verify.Counterexample := do
  let c := constant.toString
  if let some t := shapeFault? env then
    throw s!"{c}: the project was built with a declaration of {t} that is not the one this program reads (another version of the formal package; `flowtract upgrade` names the one of this program)"
  let some ci := env.find? constant | throw s!"{c}: no such constant in the compiled project"
  let typeOk := match peel ci.type with
    | .const t _ => t == ``Verify.Counterexample
    | _ => false
  if !typeOk then throw s!"{c}: the type of the constant is not Flowtract.Verify.Counterexample"
  let some v := ci.value? | throw s!"{c}: the constant has no value"
  match ctorApp v with
  | some (``Verify.Counterexample.mk, #[ins, ds, ans, shown, note, cs, rf, ts, bs, fr]) =>
    let inputs ← (← list c ins).mapM fun x =>
      match ctorApp x with
      | some (``Prod.mk, #[_, _, n, t]) => do
        return ((← text (c ++ ": the name of an input table") n), (← rows c t))
      | _ => notLiteral (c ++ ": a pair of a table name and its rows") x
    let pair (kind : String) (x : Expr) : Except String (String × Int) :=
      match ctorApp x with
      | some (``Prod.mk, #[_, _, n, d]) => do
        return ((← text (c ++ ": the name of a node") n), (← int (c ++ ": " ++ kind) d))
      | _ => notLiteral (c ++ ": a pair of the name of a node and " ++ kind) x
    let days ← (← list c ds).mapM (pair "a day")
    let times ← (← list c ts).mapM (pair "a time (microseconds)")
    let shown ← match ctorApp shown with
      | some (``Verify.Shown.success, #[t]) => do pure (Verify.Shown.success (← rows c t))
      | some (``Verify.Shown.failure, #[e]) => do pure (Verify.Shown.failure (← err c e))
      | _ => notLiteral (c ++ ": what the run shows (.success rows or .failure error)") shown
    return { inputs, days, times, builtins := ← (← list c bs).mapM (builtinValue c), answers := ← (← list c ans).mapM (externalAnswer c), shown
             note := ← text (c ++ ": the note") note
             refresh := ← (← list c fr).mapM (text (c ++ ": the name of a node that is fully refreshed"))
             cause := ← option (c ++ ": an optional stated cause") (cause c) cs
             reference := ← (match ctorApp rf with
               | some (``Verify.Reference.written, #[]) => .ok .written
               | some (``Verify.Reference.early, #[]) => .ok .early
               | _ => notLiteral (c ++ ": whether the run is one with the conditions where they are written") rf) }
  | _ => notLiteral (c ++ ": the data of a counterexample") v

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
      match (text "" (named env n)).toOption, (Generator.Types.type "" (named env t)).toOption with
      | some n, some t => some ⟨n, t⟩
      | _, _ => none
    | _ => none
  | .error _ => none

def texts (e : Expr) : Option (List String) :=
  match list "" e with
  | .ok xs => xs.mapM fun x => (text "" x).toOption
  | .error _ => none

/-- The definitions of the formal package that write an assumption: about the content before the run, and about the readings of an input. -/
def assumptionForms : List Name :=
  [``Flowtract.Verify.stateSatisfies, ``Flowtract.Verify.everyRead, ``Flowtract.Verify.fixedRows, ``Flowtract.Verify.rowsOnlyAdded,
    ``Flowtract.Verify.unchanged, ``Flowtract.Verify.recordsBefore]

/-- The value `e` of a constant; an application of one of the `assumptionForms` is replaced by the body of that definition, as the
loaded formal package has it. They are the forms in which the work package asks for these assumptions. -/
def stateOpened (env : Environment) (e : Expr) : Expr :=
  let v := peel e
  match v.getAppFn with
  | .const f _ =>
    if assumptionForms.contains f then
      match (env.find? f).bind (·.value?) with
      | some body => (peel body).beta v.getAppArgs
      | none => e
    else e
  | _ => e

/-- **Whether the condition of a statement or an assumption mentions the moment of the run** (`Flowtract.RunMoment`): the last field of the
structure is a function of the instance, and its body mentions it. Where the field is written in another way, the answer is yes: the report
then says that the moment may be named, never that it is not. -/
def namesMoment (env : Environment) (n : Name) : Bool := (do
  let ci ← env.find? n
  let head := match peel ci.type with
    | .const t _ => some t
    | _ => none
  if head != some ``ReqDef && head != some ``AssumptionDef then return false
  let (_, args) ← ci.value?.bind fun v => ctorApp (stateOpened env v)
  match peel (← args.back?) with
  | .lam _ _ b .instImplicit => return b.hasLooseBVar 0
  | _ => return true : Option Bool).getD false

/-- A closed term that is a text: a literal, a definition that is one, or texts put together. -/
partial def textValue (env : Environment) (e : Expr) (fuel : Nat := 64) : Option String :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
    let e := (peel e).headBeta
    match e with
    | .lit (.strVal s) => some s
    | .letE _ _ v b _ => textValue env (b.instantiate1 v) fuel
    | _ =>
      match e.getAppFn, e.getAppArgs with
      | .const ``HAppend.hAppend _, #[_, _, _, _, a, b] | .const ``String.append _, #[a, b] =>
        return (← textValue env a fuel) ++ (← textValue env b fuel)
      | .const f us, args =>
        match env.find? f with
        | some (.defnInfo d) => textValue env ((d.value.instantiateLevelParams d.levelParams us).beta args) fuel
        | _ => none
      | _, _ => none

/-- What a walk through a condition found: the names, whether some name could not be read, and the terms already seen. -/
structure LookedUp where
  names : List String := []
  isOpen : Bool := false
  seen : Std.HashSet Expr := {}

/-- Walks `e`, in which the free variable `db` stands for the database, or for the moments of the run: a statement is named as an argument of either
(`RunMoment.begins`), and the moment of the final table (`RunMoment.clock`) has no name. Where the database is handed to a definition, the walk goes on in the
body of that definition; so a condition two statements share, with the name of the table as an argument, is read for each of them. Where the
database goes somewhere the walk cannot follow, some name could not be read (`isOpen`). -/
partial def walkNames (env : Environment) (db : FVarId) (e : Expr) : StateM LookedUp Unit := do
  let e := e.headBeta
  if !e.hasAnyFVar (· == db) || (← get).seen.contains e then return
  if (← get).seen.size > 20000 then
    modify fun s => { s with isOpen := true }
    return
  modify fun s => { s with seen := s.seen.insert e }
  match e with
  | .fvar _ => modify fun s => { s with isOpen := true }
  | .mdata _ b | .proj _ _ b => walkNames env db b
  | .lam _ t b _ | .forallE _ t b _ => walkNames env db t; walkNames env db b
  | .letE _ _ v b _ => walkNames env db (b.instantiate1 v)
  | .app .. =>
    let args := e.getAppArgs
    let isDb (x : Expr) : Bool := x.consumeMData.eta == .fvar db
    match e.getAppFn.consumeMData with
    | .fvar f =>
      if f == db then
        match args[0]?.bind (textValue env ·) with
        | some n => modify fun s => if s.names.contains n then s else { s with names := s.names ++ [n] }
        | none => modify fun s => { s with isOpen := true }
      args.forM (walkNames env db)
    | .const f us =>
      if f == ``RunMoment.clock && args.any isDb then return
      if f == ``RunMoment.begins && args[0]?.any isDb then
        match args[1]?.bind (textValue env ·) with
        | some n => modify fun s => if s.names.contains n then s else { s with names := s.names ++ [n] }
        | none => modify fun s => { s with isOpen := true }
        (args.extract 1 args.size).forM (walkNames env db)
        return
      match env.find? f, args.any isDb with
      | some (.defnInfo d), true => walkNames env db ((d.value.instantiateLevelParams d.levelParams us).beta args)
      | _, _ => args.forM (walkNames env db)
    | f => walkNames env db f; args.forM (walkNames env db)
  | _ => return

/-- **The names under which the condition of a statement looks up the database** (`Spec.ConstInfo.tables`), and whether some name could not
be read. For a constant that is no statement: none. -/
def lookedUp (env : Environment) (n : Name) : List String × Bool := (do
  let ci ← env.find? n
  let .const ``ReqDef _ := peel ci.type | none
  let (_, args) ← ci.value?.bind fun v => ctorApp (peel v)
  let post ← args.back?
  let db : FVarId := ⟨`database⟩
  let ((), s) := (walkNames env db (mkAppN post #[.fvar ⟨`moment⟩, .fvar db, .fvar ⟨`output⟩])).run {}
  return (s.names, s.isOpen) : Option (List String × Bool)).getD ([], false)

/-- **The statements of the run whose moments the condition of a statement or an assumption names** (`Spec.ConstInfo.moments`), and whether some
name could not be read. -/
def momentsNamed (env : Environment) (n : Name) : List String × Bool := (do
  let ci ← env.find? n
  let .const t _ := peel ci.type | none
  if t != ``ReqDef && t != ``AssumptionDef then none
  let (_, args) ← ci.value?.bind fun v => ctorApp (stateOpened env v)
  let m : FVarId := ⟨`moment⟩
  let others : Array Expr := if t == ``ReqDef then #[.fvar ⟨`database⟩, .fvar ⟨`output⟩] else #[.fvar ⟨`database⟩]
  let ((), s) := (walkNames env m (mkAppN (← args.back?) (#[.fvar m] ++ others))).run {}
  return (s.names, s.isOpen) : Option (List String × Bool)).getD ([], false)

/-- **What a named constant is** (`Flowtract.Spec.ConstShape`), read from its type and from
its value as written (`stateOpened`). `none`: no constant of that name. -/
def shapeOfConst (env : Environment) (n : Name) : Option Spec.ConstShape := do
  let ci ← env.find? n
  let head := match peel ci.type with
    | .const t _ => some t
    | _ => none
  let value := ci.value?.bind fun v => ctorApp (stateOpened env v)
  match head, value with
  | some ``ReqDef, some (``ReqDef.mk, #[tg, cols, _]) =>
    match (text "" tg).toOption, outputColumns env cols with
    | some target, some columns => pure (.statement target columns)
    | _, _ => pure .other
  | some ``AssumptionDef, some (``AssumptionDef.mk, #[ts, _]) =>
    match texts ts with
    | some tables => pure (.assumption tables)
    | none => pure .other
  | _, _ => pure .other

end Verifier.Project
