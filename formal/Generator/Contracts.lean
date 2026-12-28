import Generator.Schemas
import Generator.Types
import Verifier.Closure
import Flowtract.Translate.Contracts

/-!
# Reading the declared contracts from a compiled Lean project

The contracts of a project are one constant of type `List Flowtract.GoogleSql.Core.Contract`: a list of
**names of constants**, each a contract of its own, so that every contract has a name a person can look
up and an identification of its own. Of each, the part that is data is read as it is written — callee,
form, types and names of the constant arguments, names of the input columns, place of the new columns, number of rows, clause `same`, the effect on a script —, by
the rules of `Generator.Schemas`: constructors and literals, no evaluation, and the shape of the types is
compared with what this program was compiled with before anything is read. The two propositions of a
contract (`allows`, `fails`) are not looked at here. They are part of its identification: the digest of
the closure of the constant (`Verifier.Digest.closureDigest`), which changes with every change of the
contract or of a definition it uses.

What is read here is handed to the conversion (`flowtract-contracts/3`). That it is the data of the
constant is checked again by the kernel, with the goals (`Flowtract.Translate.Delivered`).
-/

open Lean

namespace Generator.Contracts

open Flowtract.GoogleSql.Core (Placement Callee SqlType Form Scope Same RowCount Gives OutsideEffect Fixed FixedValue Contract)
open Generator.Schemas
open Generator.Types (type named)

/-- The types whose shape the reading relies on. -/
def shapeTypes : List Name := [``Callee, ``SqlType, ``Form, ``Scope, ``Same, ``RowCount, ``Placement, ``Gives, ``OutsideEffect, ``Fixed, ``FixedValue, ``Contract]

open Lean Elab Term in
/-- The shape of the types in the environment this program is compiled in, as a literal. -/
elab "contract_shape%" : term => do
  return toExpr (shapeOf (← getEnv) shapeTypes)

/-- The shape this program was compiled with. -/
def expectedShape : List (String × List (String × List (String × String))) := contract_shape%

def shapeFault? (env : Environment) : Option String :=
  ((shapeOf env shapeTypes).zip expectedShape).findSome? fun (actual, expected) =>
    if actual = expected then none else some expected.1

def option {α : Type} (what : String) (read : Expr → Except String α) (e : Expr) : Except String (Option α) :=
  match ctorApp e with
  | some (``Option.none, #[_]) => .ok none
  | some (``Option.some, #[_, x]) => (read x).map some
  | _ => notLiteral what e

def types (what : String) (e : Expr) : Except String (List SqlType) := do (← list what e).mapM (type what)

def form (what : String) (e : Expr) : Except String Form :=
  match ctorApp e with
  | some (``Form.scalar, #[ps, t]) => do return .scalar (← types what ps) (← type what t)
  | some (``Form.aggregate, #[ps, t]) => do return .aggregate (← types what ps) (← type what t)
  | some (``Form.window, #[ps, t]) => do return .window (← types what ps) (← type what t)
  | some (``Form.rowwise, #[i, o]) => do return .rowwise (← types what i) (← named what o)
  | some (``Form.table, #[i, o]) => do return .table (← types what i) (← named what o)
  | some (``Form.tables, #[is, o]) => do return .tables (← (← list what is).mapM (types what)) (← named what o)
  | _ => notLiteral (what ++ ": a form") e

def callee (what : String) (e : Expr) : Except String Callee :=
  match ctorApp e with
  | some (``Callee.mk, #[f, m, v]) => do return ⟨← text what f, ← option (what ++ ": a model") (text what) m, ← text what v⟩
  | _ => notLiteral (what ++ ": a callee") e

def placement (what : String) (e : Expr) : Except String Placement :=
  match ctorApp e with
  | some (``Placement.before, #[]) => .ok .before
  | some (``Placement.after, #[]) => .ok .after
  | _ => notLiteral (what ++ ": a placement") e

def rowCount (what : String) (e : Expr) : Except String RowCount :=
  match ctorApp e with
  | some (``RowCount.mk, #[a, b]) => do return ⟨← number what a, ← option (what ++ ": a largest number") (number what) b⟩
  | _ => notLiteral (what ++ ": a number of rows") e

def same (what : String) (e : Expr) : Except String Same :=
  match ctorApp e with
  | some (``Same.mk, #[s, c]) => do
    let scope ← match ctorApp s with
      | some (``Scope.statement, #[]) => pure Scope.statement
      | some (``Scope.run, #[]) => pure Scope.run
      | _ => notLiteral (what ++ ": a scope") s
    return ⟨scope, ← option (what ++ ": columns") (fun l => do (← list what l).mapM (number what)) c⟩
  | _ => notLiteral (what ++ ": a clause") e

/-- A whole number as an author writes it: a numeral, or a numeral with `-` before it. -/
def whole (what : String) (e : Expr) : Except String Int :=
  match ctorApp e with
  | some (``Neg.neg, #[_, _, n]) => do return -(Int.ofNat (← positive n))
  | _ => Int.ofNat <$> positive e
where
  positive (e : Expr) : Except String Nat := match ctorApp e with
    | some (``OfNat.ofNat, #[_, n, _]) => number what n
    | _ => number what e

def fixed (what : String) (e : Expr) : Except String Fixed :=
  match ctorApp e with
  | some (``Fixed.mk, #[a, f, v]) => do
    let value ← match ctorApp v with
      | some (``FixedValue.bool, #[b]) => match ctorApp b with
        | some (``true, _) => pure (.bool true)
        | some (``false, _) => pure (.bool false)
        | _ => notLiteral (what ++ ": true or false") b
      | some (``FixedValue.int, #[i]) => FixedValue.int <$> whole what i
      | some (``FixedValue.text, #[s]) => FixedValue.text <$> text what s
      | _ => notLiteral (what ++ ": a value") v
    return ⟨← number what a, ← text what f, value⟩
  | _ => notLiteral (what ++ ": the value of a constant argument") e

def effect (what : String) (e : Expr) : Except String OutsideEffect :=
  match ctorApp e with
  | some (``OutsideEffect.mk, #[s, r, g]) => do
    let gives ← match ctorApp g with
      | some (``Gives.table, #[t]) => Gives.table <$> text what t
      | some (``Gives.newTable, #[t]) => Gives.newTable <$> text what t
      | some (``Gives.result, #[i]) => Gives.result <$> number what i
      | some (``Gives.nothing, #[]) => pure .nothing
      | _ => notLiteral (what ++ ": the place of the result") g
    return ⟨← text what s, ← (← list what r).mapM (text what), gives⟩
  | _ => notLiteral (what ++ ": an effect") e

/-- The field `about` as the default writes it: no function. -/
def statesNothing (e : Expr) : Bool := match e with
  | .lam _ _ b _ => (ctorApp b).any (·.1 == ``Option.none)
  | _ => false

/-- The data of the contract the constant `name` states. -/
def contract (env : Environment) (constant : String) (index : Nat) (e : Expr) (digest : Name → Except String String) :
    Except String Flowtract.Translate.ContractDecl := do
  let .const name _ := peel e
    | throw s!"{constant}: the contract at position {index} is not the name of a constant. What to do: give every contract a definition of its own (`def predictChurn : Contract := …`) and list the names here"
  let some ci := env.find? name | throw s!"{constant}: no such constant: {name}"
  if !ci.type.isConstOf ``Contract then throw s!"{name}: the type of the constant is not Flowtract.GoogleSql.Core.Contract, written as such"
  let some value := ci.value? | throw s!"{name}: the constant has no value"
  let what := name.toString
  match ctorApp value with
  | some (``Contract.mk, #[c, f, cs, os, fx, is, p, r, s, _, _, x, a]) =>
    if !statesNothing a then throw s!"{what}.about: leave this field out. Flowtract finds out from the name and the types whether the contract is about the values of a function it leaves open"
    return { index, callee := ← callee (what ++ ".callee") c, form := ← form (what ++ ".form") f
             consts := ← types (what ++ ".consts") cs, options := ← (← list (what ++ ".options") os).mapM (text (what ++ ".options"))
             fixed := ← (← list (what ++ ".fixed") fx).mapM (fixed (what ++ ".fixed"))
             inputs := ← (← list (what ++ ".inputs") is).mapM (text (what ++ ".inputs"))
             placement := ← option (what ++ ".placement") (placement (what ++ ".placement")) p
             rows := ← rowCount (what ++ ".rows") r, same := ← option (what ++ ".same") (same (what ++ ".same")) s
             digest := ← digest name
             effect := ← option (what ++ ".effect") (effect (what ++ ".effect")) x }
  | _ => notLiteral (what ++ ": a contract") value

/-- The contracts the constant lists, in its order. The type of the constant must be
`List Flowtract.GoogleSql.Core.Contract`, written as such. `own`: whether a declaration is one of the
project or of the formal package (and not of the Lean distribution). -/
def read (env : Environment) (own : Name → Bool) (constant : Name) : IO (Except String (List Flowtract.Translate.ContractDecl)) := do
  let c := constant.toString
  let some ci := env.find? constant | return .error (absent c)
  let typeOk := match peel ci.type with
    | .app (.const ``List _) (.const ``Contract _) => true
    | _ => false
  if !typeOk then return .error s!"{c}: the type of the constant is not List Flowtract.GoogleSql.Core.Contract"
  if let some t := shapeFault? env then
    return .error s!"{c}: the project was built with a declaration of {t} that is not the one this program reads (another version of the formal package); nothing was read"
  let some value := ci.value? | return .error s!"{c}: the constant has no value"
  let elements ← match list c value with
    | .ok es => pure es
    | .error e => return .error e
  let names := elements.filterMap fun e => match peel e with | .const n _ => some n | _ => none
  let x ← Verifier.Digest.extraction env own {} names
  let tables := Verifier.Digest.Tables.of x
  let digest (n : Name) : Except String String :=
    match tables.digest [n.toString] with
    | some d => .ok d
    | none => .error s!"{n}: the identification of the contract cannot be computed (a declaration it uses could not be read)"
  return elements.zipIdx.mapM fun (e, i) => contract env c i e digest

/-- The names of the constants the list names, in its order; one for every contract that was read (`contract` refuses anything else). -/
def names (env : Environment) (constant : Name) : List Name :=
  match (env.find? constant).bind (·.value?) with
  | some v => match list constant.toString v with
    | .ok es => es.filterMap fun e => match peel e with | .const n _ => some n | _ => none
    | .error _ => []
  | none => []

end Generator.Contracts
