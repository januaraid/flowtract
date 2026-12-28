import Generator.Literal
import Generator.Read
import Flowtract.Schema.Json

/-!
# Reading declared schemas from a compiled Lean project

The schemas of the external input tables of a project are one constant of type
`List Flowtract.Schema.Table` in the user's Lean project (`Flowtract.Schema`). This module
reads the **value of that constant as it is written** in the compiled module: a literal
built from list constructors, the constructors of `Flowtract.Schema.Table`, `Column`,
`ColType`, `Field`, `Mode`, `Option`, and text and number literals.

**No code of the project is evaluated.** The value is walked as a term; local definitions
that Lean introduces inside one value (`let`) are substituted, annotations are skipped,
and everything else that is not one of the constructors above — a reference to another
constant, a function application, a computation — is an error: the constant "is not a
literal". A declaration has to be written out.

The constructors are recognised by their Lean names and their arguments are taken by
position, in the order of `Flowtract.Schema` as compiled into this program. That the
project was compiled against declarations of the same shape is **checked before anything
is read** (`shapeFault?`): for each of the types `Mode`, `ColType`, `Field`, `Column`, `PartitionUnit`, `Expiry` and
`Table` of `Flowtract.Schema`, the list of its constructors and, per constructor, the name
and the type of every argument and the result type, as the loaded environment of the
project has them, must equal what this program was compiled with (`expectedShape`, taken
from the compile-time environment by `schema_shape%`). A project built against a formal
package in which a field was added, removed, renamed, reordered or retyped is refused,
naming the type. Not compared: the types those declarations mention beyond their names
(`String`, `Nat`, `List`, `Option`), and the version of the formal package as a whole.
-/

open Lean

namespace Generator.Schemas

open Flowtract.Schema

/-- The types whose shape the reading relies on. -/
def shapeTypes : List Name := [``Mode, ``ColType, ``Field, ``Column, ``PartitionUnit, ``Expiry, ``Table]

/-- The shape of the types `types` in an environment: per type its constructors in
order, each with its signature. A type that is missing or is no inductive type has no
constructor. -/
def shapeOf (env : Environment) (types : List Name := shapeTypes) : List (String × List (String × List (String × String))) :=
  types.map fun t =>
    (t.toString,
      match env.find? t with
      | some (.inductInfo v) =>
        v.ctors.map fun c =>
          (c.toString, ((env.find? c).map fun ci => signature ci.type).getD [])
      | _ => [])

open Lean Elab Term in
/-- The shape of the types in the environment this program is compiled in, as a literal. -/
elab "schema_shape%" : term => do
  return toExpr (shapeOf (← getEnv))

/-- The shape this program was compiled with. -/
def expectedShape : List (String × List (String × List (String × String))) := schema_shape%

/-- The first type of `Flowtract.Schema` whose shape in the loaded environment is not the
one this program was compiled with. -/
def shapeFault? (env : Environment) : Option String :=
  ((shapeOf env).zip expectedShape).findSome? fun (actual, expected) =>
    if actual = expected then none else some expected.1

def mode (what : String) (e : Expr) : Except String Mode :=
  match ctorApp e with
  | some (``Mode.nullable, #[]) => .ok .nullable
  | some (``Mode.required, #[]) => .ok .required
  | some (``Mode.repeated, #[]) => .ok .repeated
  | _ => notLiteral (what ++ ": a mode") e

mutual
partial def colType (what : String) (e : Expr) : Except String ColType :=
  match ctorApp e with
  | some (``ColType.bool, #[]) => .ok .bool
  | some (``ColType.int64, #[]) => .ok .int64
  | some (``ColType.float64, #[]) => .ok .float64
  | some (``ColType.numeric, #[]) => .ok .numeric
  | some (``ColType.bignumeric, #[]) => .ok .bignumeric
  | some (``ColType.string, #[]) => .ok .string
  | some (``ColType.bytes, #[]) => .ok .bytes
  | some (``ColType.date, #[]) => .ok .date
  | some (``ColType.time, #[]) => .ok .time
  | some (``ColType.datetime, #[]) => .ok .datetime
  | some (``ColType.timestamp, #[]) => .ok .timestamp
  | some (``ColType.interval, #[]) => .ok .interval
  | some (``ColType.json, #[]) => .ok .json
  | some (``ColType.geography, #[]) => .ok .geography
  | some (``ColType.range, #[elem]) => do return .range (← colType what elem)
  | some (``ColType.struct, #[fs]) => do
    return .struct (← (← list what fs).mapM (field what))
  | some (``ColType.other, #[n]) => do return .other (← text what n)
  | _ => notLiteral (what ++ ": a column type") e
partial def field (what : String) (e : Expr) : Except String Field :=
  match ctorApp e with
  | some (``Field.mk, #[n, t, m]) => do
    return .mk (← text what n) (← colType what t) (← mode what m)
  | _ => notLiteral (what ++ ": a field of a STRUCT") e
end

def column (what : String) (e : Expr) : Except String Column :=
  match ctorApp e with
  | some (``Column.mk, #[n, t, m, ps, c, p]) => do
    let name ← text what n
    let what := what ++ "." ++ name
    let collation ← match ctorApp c with
      | some (``Option.none, #[_]) => pure none
      | some (``Option.some, #[_, s]) => do pure (some (← text what s))
      | _ => notLiteral (what ++ ": a collation") c
    let type ← colType what t
    let mode ← mode what m
    let params ← (← list what ps).mapM (number what)
    let pseudo ← match p with
      | .const ``Bool.true _ => pure true
      | .const ``Bool.false _ => pure false
      | _ => notLiteral (what ++ ": whether it is a pseudo column") p
    return { name, type, mode, params, collation, pseudo }
  | _ => notLiteral (what ++ ": a column") e

def partitionUnit (what : String) (e : Expr) : Except String PartitionUnit :=
  match ctorApp e with
  | some (``PartitionUnit.hour, #[]) => .ok .hour
  | some (``PartitionUnit.day, #[]) => .ok .day
  | some (``PartitionUnit.month, #[]) => .ok .month
  | some (``PartitionUnit.year, #[]) => .ok .year
  | _ => notLiteral (what ++ ": the unit of the partitions") e

def expiry (what : String) (e : Expr) : Except String Expiry :=
  match ctorApp e with
  | some (``Expiry.never, #[]) => .ok .never
  | some (``Expiry.anyRow, #[]) => .ok .anyRow
  | some (``Expiry.partitions, #[c, u, n]) => do return .partitions (← text what c) (← partitionUnit what u) (← number what n)
  | _ => notLiteral (what ++ ": which rows expire") e

def table (constant : String) (e : Expr) : Except String Table :=
  match ctorApp e with
  | some (``Table.mk, #[n, cs, x, o]) => do
    let name ← text constant n
    let what := constant ++ ": " ++ name
    let columns ← (← list what cs).mapM (column what)
    let expires ← expiry what x
    let external ← match o with
      | .const ``Bool.true _ => pure true
      | .const ``Bool.false _ => pure false
      | _ => notLiteral (what ++ ": whether it is an external table") o
    return { table := name, columns, expires, external }
  | _ => notLiteral (constant ++ ": a table declaration") e

/-- What is said of a constant `flowtract.toml` names and no loaded module has. Most often its module exists and only the
root of the project imports it. -/
def absent (constant : String) : String :=
  s!"{constant}: no such constant in the modules that were built for this run: those named under specification in the table [verify] of flowtract.toml (without that table the roots under [catalog]) and what they import. Check the name; if another module of the project has the constant, import that module in one of these"

/-- The declarations the constant states, read from its value as written. The type of the
constant must be `List Flowtract.Schema.Table`, written as such. -/
def read (env : Environment) (constant : Name) : Except String (List Table) := do
  let c := constant.toString
  let some ci := env.find? constant | throw (absent c)
  let typeOk := match peel ci.type with
    | .app (.const ``List _) (.const ``Table _) => true
    | _ => false
  if !typeOk then throw s!"{c}: the type of the constant is not List Flowtract.Schema.Table"
  if let some t := shapeFault? env then
    throw s!"{c}: the project was built with a declaration of {t} that is not the one this program reads (another version of the formal package); nothing was read"
  let some value := ci.value? | throw s!"{c}: the constant has no value"
  (← list c value).mapM (table c)

end Generator.Schemas
