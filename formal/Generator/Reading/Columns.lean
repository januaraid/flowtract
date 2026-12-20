import Generator.Reading.Vocabulary
import Flowtract.Verify

/-!
# Which table a row of a proposition belongs to

A position of a row is shown by the name of its column only where the proposition itself says
of which table the row is (`rowTable`), or where the reading says by which table's names the
columns are called (`Fact.named`). Both the front end (which writes the name) and the way back
(which turns it into a position) ask these functions, each with the facts **it** has: the way
back has those of the term it rebuilds from the text, so a name the text does not justify
leads to no position, and the reading is written with positions.

A table is determined by

* `db "name" = some t` — a premise, or a part of the same conjunction further left, about the
  input database: `t` is the table `name` (the name may be a constant that stands for a text);
* `c.post db t` — `t` is the target table of the requirement `c`, if `c` is a closed constant
  whose `target` is a text and whose `columns` have the types of the known columns;
* a part of a table (`filter`, `reverse`, `eraseDups`) is of the same table.

A row is of a table if it is an element of it (`r ∈ t` as a premise or a part of the
conjunction, or the argument of the function in `t.map f`, `t.filter f`, …).
-/

open Lean Meta

namespace Generator.Readings

/-- What the text has said up to a place. -/
inductive Fact where
  | holds (e : Expr)
  | elem (x l : Expr)
  /-- The reading calls the columns of `x` by the names of this table. -/
  | named (x : Expr) (table : String)
  deriving Inhabited

/-- Whether a statement can determine a table; others are not kept. -/
def Fact.useful (e : Expr) : Bool :=
  e.isAppOfArity ``Eq 3 || e.isAppOfArity ``Membership.mem 5 || e.isAppOfArity ``Flowtract.ReqDef.post 3

/-- The text a term stands for: a literal, or a constant defined as one. -/
def textOf (e : Expr) : MetaM (Option String) := do
  let mut e := (← instantiateMVars e).consumeMData
  for _ in [0:8] do
    match e with
    | .lit (.strVal s) => return some s
    | .const .. => match ← unfoldDefinition? e with
      | some x => e := x.consumeMData
      | none => return none
    | _ => return none
  return none

/-- The columns a list of `Flowtract.OutputColumn` states: the name and the constant of the type of
each, in order. -/
partial def outputColumnsOf (e : Expr) (acc : Array (String × Name) := #[]) : MetaM (Option (Array (String × Name))) := do
  let e ← whnf e
  if e.isAppOfArity ``List.nil 1 then return some acc
  if e.isAppOfArity ``List.cons 3 then
    let c ← whnf (e.getArg! 1)
    if !c.isAppOfArity ``Flowtract.OutputColumn.mk 2 then return none
    let some n ← textOf (c.getArg! 0) | return none
    let .const t _ := (← whnf (c.getArg! 1)) | return none
    return ← outputColumnsOf (e.getArg! 2) (acc.push (n, t))
  return none

def typeName : Flowtract.Sql.SqlType → Name
  | .bool => ``Flowtract.Sql.SqlType.bool
  | .int64 => ``Flowtract.Sql.SqlType.int64

/-- The target table of a requirement statement that is a constant, if the column types it
states are those of the known columns of the table. -/
def targetTable (v : Vocabulary) (c : Expr) : MetaM (Option String) := do
  if c.hasFVar || c.hasExprMVar || !c.getAppFn.isConst then return none
  let some t ← textOf (← whnf (mkApp (.const ``Flowtract.ReqDef.target []) c)) | return none
  let some d := v.schemas.find? (·.table == t) | return none
  let some ts ← outputColumnsOf (mkApp (.const ``Flowtract.ReqDef.columns []) c) | return none
  return if ts.toList.map (·.2) == d.modelSchema.map typeName then some t else none

/-- The list whose rows a list expression takes over. -/
def partOf (e : Expr) : Option Expr :=
  if e.isAppOfArity ``List.filter 3 then some (e.getArg! 2)
  else if e.isAppOfArity ``List.reverse 2 then some (e.getArg! 1)
  else if e.isAppOfArity ``List.eraseDups 3 then some (e.getArg! 2)
  else none

/-- A table name with the variable whose naming line it rests on, if it does. -/
abbrev Origin := String × Option Expr

/-- One answer, if all that there are agree. -/
def oneOrigin (xs : Array Origin) : Option Origin := do
  let x ← xs[0]?
  if xs.all (·.1 == x.1) then (xs.find? (·.2.isNone)).getD x else none

partial def tableOf (v : Vocabulary) (facts : List Fact) (e : Expr) : MetaM (Option Origin) := do
  let e := (← instantiateMVars e).consumeMData
  if let some l := partOf e then return ← tableOf v facts l
  let mut out := #[]
  for f in facts do
    match f with
    | .named x t => if x == e then out := out.push (t, some x)
    | .holds p =>
      let p := (← instantiateMVars p).consumeMData
      if p.isAppOfArity ``Eq 3 && (p.getArg! 2).isAppOfArity ``Option.some 2 && (p.getArg! 2).appArg! == e then
        if let .app db n := (p.getArg! 1).consumeMData then
          if (← inferType db).isConstOf ``Flowtract.Sql.Database then
            if let some t ← textOf n then out := out.push (t, none)
      if p.isAppOfArity ``Flowtract.ReqDef.post 3 && p.getArg! 2 == e then
        if let some t ← targetTable v (p.getArg! 0) then out := out.push (t, none)
    | .elem .. => pure ()
  return oneOrigin out

/-- The table a row is of. -/
def rowTable (v : Vocabulary) (facts : List Fact) (r : Expr) : MetaM (Option Origin) := do
  let r := (← instantiateMVars r).consumeMData
  let mut out := #[]
  for f in facts do
    let l? ← match f with
      | .named x t => do if x == r then out := out.push (t, some x)
                         pure none
      | .elem x l => pure (if x == r then some l else none)
      | .holds p =>
        let p := (← instantiateMVars p).consumeMData
        pure (if p.isAppOfArity ``Membership.mem 5 && p.getArg! 4 == r then some (p.getArg! 3) else none)
    if let some l := l? then
      if let some o ← tableOf v facts l then out := out.push o
  return oneOrigin out

/-- The column names of a row, with where they come from. -/
def columnsOfRow (v : Vocabulary) (facts : List Fact) (r : Expr) : MetaM (Option (Origin × List String)) := do
  let some o ← rowTable v facts r | return none
  return (Flowtract.Reading.columnsFor? v.schemas o.1).map (o, ·)

/-- The position a term writes as a number. -/
def positionOf (e : Expr) : Option Nat :=
  match e.consumeMData with
  | .lit (.natVal n) => some n
  | e => if e.isAppOfArity ``OfNat.ofNat 3 then
      match (e.getArg! 1).consumeMData with | .lit (.natVal n) => some n | _ => none
    else none

/-- The position as Lean writes a number of type `Nat`. -/
def positionTerm (n : Nat) : Expr := mkNatLit n

/-- For a term `op f l` of Lean's list library with a function applied to the elements of the
list: the arguments of the term that are the function and the list. -/
def overElements (e : Expr) : Option (Nat × Nat) :=
  match e.getAppFn.constName?, e.getAppNumArgs with
  | some ``List.map, 4 => some (2, 3)
  | some ``List.filter, 3 => some (1, 2)
  | some ``List.filterMap, 4 => some (2, 3)
  | some ``List.flatMap, 4 => some (2, 3)
  | some ``List.any, 3 | some ``List.all, 3 => some (2, 1)
  | some ``List.find?, 3 => some (1, 2)
  | _, _ => none

end Generator.Readings
