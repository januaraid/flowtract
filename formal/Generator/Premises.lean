import Generator.Reading.Columns

/-!
# Which tables and columns a stated premise speaks about

`dependsOn` looks at the condition of an assumption (`Flowtract.AssumptionDef.pred`) as it is
written and gives, for every input table it reads, the columns it can depend on. The answer is
an **over-approximation**: a column that is not listed does not change whether the condition
holds, as long as the number of the rows and the values in the listed columns stay. It is
found from the term alone:

* a table variable is one that the condition binds to the content of a named table
  (`∃ t, db "name" = some t ∧ …`, `∀ t, db "name" = some t → …`, a `match` on `db "name"`);
* a row variable is one bound to the elements of such a table (`∀ r ∈ t`, `∃ r ∈ t`, the
  function in `t.map f`, `t.filter f`, `t.all f`, …);
* a row counts for the column `i` where it stands in `r[i]?` with a written position. **Every
  other use of a row or of a table** — it is compared, found (`find?`), taken (`head?`), reordered,
  passed to a function that cannot be unfolded — counts for all columns of the table. The forms
  that count for less are the list in `application`, and nothing else is;
* definitions of the project that get the database, a table or a row are unfolded.

If the database is used in any other way, nothing is determined. Whether a premise *means* a key,
a bound or a relation of two tables is not inferred; the composite key of two positions read in one
function is seen as two columns of one table.

This is a program, not a theorem: that it finds every use is trusted. Nothing that is decided about
a verification reads it.
-/

open Lean Meta

namespace Generator.Premises

open Generator.Readings (textOf positionOf overElements partOf)

/-- What is known of a variable. -/
inductive Origin where
  | database
  | table (name : String)
  | row (name : String)
  deriving BEq, Inhabited

structure Use where
  /-- Positions of the value model that are read; `none`: the whole row. -/
  columns : Option (Array Nat) := some #[]
  deriving Inhabited

structure State where
  origins : Std.HashMap FVarId Origin := {}
  tables : Array (String × Use) := #[]
  /-- The database is used in a way that names no table. -/
  open_ : Bool := false

abbrev P := StateRefT State MetaM

def reads (t : String) (c : Option Nat) (all : Bool) : P Unit := modify fun st =>
  let add (u : Use) : Use :=
    if all then { columns := none }
    else match c, u.columns with
      | some i, some cs => { columns := some (if cs.contains i then cs else cs.push i) }
      | _, _ => u
  match st.tables.findIdx? (·.1 == t) with
  | some k => { st with tables := st.tables.modify k fun (n, u) => (n, add u) }
  | none => { st with tables := st.tables.push (t, add {}) }

def originOf (e : Expr) : P (Option Origin) := do
  let .fvar x := e.consumeMData | return none
  return (← get).origins[x]?

def mark (x : Expr) (o : Origin) : P Unit := modify fun st => { st with origins := st.origins.insert x.fvarId! o }

/-- `db "name"`: the name. -/
def lookedUp (e : Expr) : P (Option String) := do
  let .app f n := e.consumeMData | return none
  if (← originOf f) != some .database then return none
  textOf n

/-- The table a list expression takes its rows from. -/
partial def tableIn (e : Expr) : P (Option String) := do
  let e := e.consumeMData
  if let some l := partOf e then
    if e.isAppOf ``List.eraseDups then return none
    return ← tableIn l
  match ← originOf e with
  | some (.table t) => return some t
  | _ => return none

/-- Of a guard (a premise, or a part of the conjunction under an ∃): what it says of `x`. -/
def guardOf (g x : Expr) : P (Option Origin) := do
  let g := g.consumeMData
  if g.isAppOfArity ``Eq 3 && (g.getArg! 2).isAppOfArity ``Option.some 2 && (g.getArg! 2).appArg! == x then
    if let some t ← lookedUp (g.getArg! 1) then return some (.table t)
  if g.isAppOfArity ``Membership.mem 5 && g.getArg! 4 == x then
    if let some t ← tableIn (g.getArg! 3) then return some (.row t)
  return none

partial def conjuncts (e : Expr) : List Expr :=
  if e.isAppOfArity ``And 2 then conjuncts (e.getArg! 0) ++ conjuncts (e.getArg! 1) else [e]

/-- Whether the arguments have the database, a table or a row among them. -/
def touched (as : Array Expr) : P Bool := as.anyM fun a => do
  let some x := a.consumeMData.fvarId? | return false
  return (← get).origins.contains x

mutual

partial def visit (e : Expr) (depth : Nat := 0) : P Unit := do
  let e := e.consumeMData.headBeta
  if !e.hasFVar then return
  match e with
  | .fvar _ => match ← originOf e with
    | some .database => modify fun st => { st with open_ := true }
    | some (.table t) | some (.row t) => reads t none true
    | none => pure ()
  | .forallE n t b _ =>
    withLocalDeclD n t fun x => do
      let b := b.instantiate1 x
      -- `∀ x, guard → …`: the guard is the first premise
      if let .forallE _ g _ _ := b then
        if let some o ← guardOf g x then mark x o
      visit t depth
      visit b depth
  | .lam n t b _ => visit t depth; withLocalDeclD n t fun x => visit (b.instantiate1 x) depth
  | .letE _ _ v b _ => visit (b.instantiate1 v) depth
  | .proj _ _ b => visit b depth
  | .app .. => application e depth
  | _ => pure ()

partial def application (e : Expr) (depth : Nat) : P Unit := do
  let as := e.getAppArgs
  if e.isAppOfArity ``Exists 2 then
    if let .lam n t b _ := e.getArg! 1 then
      visit t depth
      return ← withLocalDeclD n t fun x => do
        let b := b.instantiate1 x
        for g in conjuncts b do
          if let some o ← guardOf g x then mark x o; break
        visit b depth
  -- the content of a named table, as a statement about its variable
  if e.isAppOfArity ``Eq 3 || e.isAppOfArity ``Ne 3 then
    let (l, r) := (as[1]!, as[2]!)
    if let some t ← lookedUp l then
      reads t none false
      if r.isAppOfArity ``Option.none 1 then return
      if r.isAppOfArity ``Option.some 2 then
        -- the variable that was bound by this very guard is no use of the table
        if (← originOf r.appArg!) == some (.table t) then return
        return ← do reads t none true; visit r depth
      return ← do reads t none true; visit r depth
    -- an empty table is a statement about its rows, not their values
    if r.isAppOfArity ``List.nil 1 then
      if let some t ← tableIn l then reads t none false; return ← filters l depth
  if e.isAppOfArity ``Membership.mem 5 then
    if let some t ← tableIn as[3]! then
      filters as[3]! depth
      if (← originOf as[4]!) == some (.row t) then reads t none false
      else reads t none true; visit as[4]! depth
      return
  if e.isAppOfArity ``List.length 2 then
    if let some t ← tableIn as[1]! then reads t none false; return ← filters as[1]! depth
  -- `r[i]?`
  if e.isAppOf ``GetElem?.getElem? && as.size ≥ 7 then
    if let some (.row t) ← originOf as[5]! then
      match positionOf as[6]! with
      | some i => reads t (some i) false
      | none => reads t none true; visit as[6]! depth
      return
  -- a function applied to the rows of a table
  if let some (f, l) := overElements e then
    if let some t ← tableIn as[l]! then
      reads t none false
      filters as[l]! depth
      onRows as[f]! t depth
      -- the function gives the result in these; of any other operation the result can hold a row
      let byFunction := [``List.map, ``List.filterMap, ``List.flatMap, ``List.any, ``List.all]
      if !byFunction.any e.isAppOf then reads t none true
      return
  -- a case distinction on `db "name"`: the content it gives a branch is the table
  if let some c := e.getAppFn.constName? then
    if let some m ← Readings.matcherOf c then
      if as.size ≥ m.params + 1 + m.discrs + m.alts && m.discrs == 1 then
        if let some t ← lookedUp as[m.params + 1]! then
          reads t none false
          for a in as.extract (m.params + 2) as.size do
            lambdaTelescope a fun xs b => do
              for x in xs do
                if (← whnfR (← inferType x)).isAppOfArity ``List 1 || (← inferType x).isConstOf ``Flowtract.Sql.Table then mark x (.table t)
              visit b depth
          return
    -- a definition of the project that gets one of them
    if depth < 32 && (← touched as) then
      let env ← getEnv
      let root := (env.getModuleIdxFor? c).bind fun i => env.header.moduleNames[i.toNat]?
      if root.all (fun m => !([`Init, `Std, `Lean].contains m.getRoot)) then
        if let some e' ← unfoldDefinition? e then return ← visit e'.headBeta (depth + 1)
  visit e.getAppFn depth
  for a in as do visit a depth

/-- The conditions of the filters a list expression has. -/
partial def filters (l : Expr) (depth : Nat) : P Unit := do
  let l := l.consumeMData
  if l.isAppOfArity ``List.filter 3 then
    if let some t ← tableIn (l.getArg! 2) then onRows (l.getArg! 1) t depth
  if let some l' := partOf l then filters l' depth

/-- A function applied to the rows of the table `t`. -/
partial def onRows (f : Expr) (t : String) (depth : Nat) : P Unit := do
  let f ← if f.consumeMData.isLambda then pure f.consumeMData else etaExpand f
  let .lam n d b _ := f | reads t none true; visit f depth
  withLocalDeclD n d fun x => do
    mark x (.row t)
    visit (b.instantiate1 x) depth

end

/-- The tables and columns the condition of an assumption reads; none where they are not
determined. A table is given with the positions read, or none for the whole row. -/
def dependsOn (n : Name) : MetaM (Option (Array (String × Option (Array Nat)))) := do
  let pred ← whnfD (mkApp (.const ``Flowtract.AssumptionDef.pred []) (.const n []))
  let .lam x t b _ := pred | return none
  withLocalDeclD x t fun db => do
    let ((), st) ← (do mark db .database; visit (b.instantiate1 db) : P Unit).run {}
    if st.open_ then return none
    return some (st.tables.map fun (t, u) => (t, u.columns))

end Generator.Premises
