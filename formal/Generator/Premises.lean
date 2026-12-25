import Generator.Reading.Columns

/-!
# Which tables and columns a stated premise speaks about

`dependsOn` looks at the condition of an assumption (`Flowtract.AssumptionDef.pred`) as it is
written and gives, for every input table it reads, the columns it can depend on. The answer is
an **over-approximation**: a column that is not listed does not change whether the condition
holds, as long as the number of the rows and the values in the listed columns stay. It is
found from the term alone:

* a table variable is one that the condition binds to the content of a named table
  (`∃ t, db "name" = some t ∧ …`, `∀ t, db "name" = some t → …`, the branch `some t` of a
  `match` on `db "name"`). A `match` with any other pattern that looks into the table
  (`some (r :: rest)`, `some []`) counts for all columns: which branch is taken, and what its
  variables stand for, depends on the content;
* a row variable is one bound to the elements of such a table (`∀ r ∈ t`, `∃ r ∈ t`, the
  function in `t.map f`, `t.filter f`, `t.all f`, …);
* a row counts for the column `i` where it stands in `r[i]?` with a written position. **Every
  other use of a row or of a table** — it is compared, found (`find?`), taken (`head?`), reordered,
  passed to a function that cannot be unfolded — counts for all columns of the table. The forms
  that count for less are the list in `application`, and nothing else is;
* definitions of the project that get the database, a table or a row are unfolded.

If the database is used in any other way, nothing is determined. Nor is it where the search takes
more than `stepLimit` steps: a `let` is looked at where its variable is used, and a definition where
it is used, so that a short premise can stand for a term without bound. The catalog then shows the
whole of every table the premise declares, and says so. Whether a premise *means* a key,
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
  /-- The steps so far, up to `stepLimit`. -/
  steps : Nat := 0

abbrev P := StateRefT State MetaM

/-- How many parts of a condition are looked at. An ordinary premise has some hundred. -/
def stepLimit : Nat := 100000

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

/-- What a pattern of a `match` on the content of a table takes from it. -/
inductive Pattern where
  /-- `some t`: the branch variable of this number is the table. -/
  | table (i : Nat)
  /-- `none`: the table is not there. -/
  | absent
  /-- A variable for all that is left, of this number. -/
  | rest (i : Nat)
  /-- It looks into the table. -/
  | inside
  deriving BEq

/-- The patterns of a matching function with one value to distinguish, `f` applied to its
parameters: each with the number of the variables of its branch. They are read from its type, where
a branch is `∀ ys, motive pattern`. -/
def patternsOf (f : Expr) (alts : Nat) : MetaM (Array (Pattern × Nat)) := do
  forallBoundedTelescope (← inferType f) (some (2 + alts)) fun xs _ =>
    (xs.extract 2 xs.size).mapM fun alt => do
      forallTelescope (← inferType alt) fun ys b => do
        let p := (b.getAppArgs.back?.getD b).consumeMData
        let at_ (x : Expr) : Option Nat := ys.findIdx? (· == x.consumeMData)
        let kind :=
          if p.isAppOfArity ``Option.some 2 then ((at_ p.appArg!).map Pattern.table).getD .inside
          else if p.isAppOfArity ``Option.none 1 then .absent
          else ((at_ p).map Pattern.rest).getD .inside
        return (kind, ys.size)

mutual

partial def visit (e : Expr) (depth : Nat := 0) : P Unit := do
  let e := e.consumeMData.headBeta
  if !e.hasFVar then return
  if (← get).steps ≥ stepLimit then return
  modify fun st => { st with steps := st.steps + 1 }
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
          let patterns ← patternsOf (mkAppN e.getAppFn (as.extract 0 m.params)) m.alts
          for k in [0:m.alts] do
            let (p, n) := patterns[k]?.getD (.inside, 0)
            lambdaBoundedTelescope as[m.params + 2 + k]! n fun xs b => do
              match p with
              | .table i => if h : i < xs.size then mark xs[i] (.table t) else reads t none true
              | .absent => pure ()
              | .rest i => if xs[i]?.any (b.containsFVar ·.fvarId!) || xs.size < n then reads t none true
              | .inside => reads t none true
              visit b depth
          for a in as.extract (m.params + 2 + m.alts) as.size do visit a depth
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
determined. A table is given with the positions read, or none for the whole row. The second
component: whether the search ended at `stepLimit`. -/
def dependsOn (n : Name) : MetaM (Option (Array (String × Option (Array Nat))) × Bool) := do
  let pred ← whnfD (mkApp (.const ``Flowtract.AssumptionDef.pred []) (.const n []))
  -- the first argument is the moment of the run: no table
  let .lam m mt b .instImplicit := pred | return (none, false)
  withLocalDecl m .instImplicit mt fun mv => do
  let .lam x t b _ ← whnfD (b.instantiate1 mv) | return (none, false)
  withLocalDeclD x t fun db => do
    let ((), st) ← (do mark db .database; visit (b.instantiate1 db) : P Unit).run {}
    if st.steps ≥ stepLimit then return (none, true)
    if st.open_ then return (none, false)
    return (some (st.tables.map fun (t, u) => (t, u.columns)), false)

end Generator.Premises
