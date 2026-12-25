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
  input database: `t` is the table `name` (the name may be a constant that stands for a text).
  The database has to be a variable that stands for any database: not the name of a computed one
  (`let d := …`, or `d = …` as a premise). A statement with an equation of two databases anywhere in
  it shows positions throughout (`equatesDatabases`, used by `readOne`);
* `c.post db t` — `t` is the target table of the requirement `c`, if `c` is a constant: the names
  are the ones its `columns` state (`Vocabulary.targets`), not those of the compiled SQL;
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
  e.isAppOfArity ``Eq 3 || e.isAppOfArity ``Membership.mem 5 || e.isAppOfArity ``Flowtract.ReqDef.post 4

/-- The target table of a requirement statement that is a constant: its columns are called by the
names the statement states (`Vocabulary.targets`). -/
def targetTable (v : Vocabulary) (c : Expr) : Option String := do
  let n ← c.consumeMData.constName?
  (v.targets.find? (·.1 == n)).map (·.2.table)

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

/-- Whether `db` is a variable for any database: it has no value (`let`), and nothing said so far
makes it equal to another one. Only such an equation of the whole database is seen; one that is said
of every table by itself (`∀ n, d n = …`) is not. -/
def anyDatabase (facts : List Fact) (db : Expr) : MetaM Bool := do
  let .fvar x := db.consumeMData | return false
  if !(← inferType db).isConstOf ``Flowtract.GoogleSql.Core.Database || (← x.getDecl).isLet then return false
  for f in facts do
    if let .holds p := f then
      let p := (← instantiateMVars p).consumeMData
      if p.isAppOfArity ``Eq 3 && ((p.getArg! 1).consumeMData == .fvar x || (p.getArg! 2).consumeMData == .fvar x) then return false
  return true

/-- Whether a proposition says anywhere that one database is another: in a premise, inside a
conjunction, after its use. Which database is then a computed one is not followed; no column of the
statement is shown by its name. An equation written table by table (`∀ n, d n = …`) is not seen. A project that does not
import the model of databases has none. -/
def equatesDatabases (e : Expr) : MetaM Bool := do
  if !(← getEnv).contains ``Flowtract.GoogleSql.Core.Database then return false
  let types ← IO.mkRef (#[] : Array Expr)
  e.forEach fun s => do
    if s.isAppOfArity ``Eq 3 && !(s.getArg! 0).hasLooseBVars then types.modify fun ts => if ts.contains (s.getArg! 0) then ts else ts.push (s.getArg! 0)
  (← types.get).anyM fun t => withReducible (isDefEq t (.const ``Flowtract.GoogleSql.Core.Database []))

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
          -- the content of a database computed from another one is of no declared table
          if ← anyDatabase facts db then
            if let some t ← textOf n then out := out.push (t, none)
      if p.isAppOfArity ``Flowtract.ReqDef.post 4 && p.getArg! 3 == e then
        if let some t := targetTable v (p.getArg! 0) then out := out.push (t, none)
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
  return (Flowtract.Reading.columnsFor? v.tables o.1).map (o, ·)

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
