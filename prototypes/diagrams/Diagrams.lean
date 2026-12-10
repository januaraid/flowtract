/-
Feasibility prototype (third design review, 2026-12-11): diagrams derived mechanically from
Flowtract's own Lean specification. NOT part of the product and NOT part of the formal
specification; nothing here is imported by `Flowtract` or by the generator.

Run from `formal/`:   lake env lean ../prototypes/diagrams/Diagrams.lean
It writes `../prototypes/diagrams/diagrams.json`.

Two kinds of extraction are tried:
* by evaluation — a total function over a finite domain is tabulated by running the Lean
  definition on every input (decision table, permission matrix, ordered steps, data flow);
* by structure — the term of a definition is read with `Meta` and only its logical
  connectives are turned into a tree (condition structure), the fields of a structure into
  a list (data structure).
Nothing is added that the definitions do not contain: no order for a conjunction, no actor
for a function, no flow for a reference.
-/
import Flowtract
import Lean

open Lean Meta Elab

namespace DiagramPrototype
open Flowtract

def short (s : String) : String := (s.splitOn ".").getLast!
def shortRepr {α} [Repr α] (a : α) : String := short (reprStr a)

/-! ## 1. Decision table of `Flowtract.classify` (by evaluation) -/

def bools : List Bool := [false, true]
def sats : List SatResult := [.witnessed, .contradictory, .unchecked]

def allObs : List Observation :=
  (bools.flatMap fun a => bools.flatMap fun b => bools.flatMap fun c =>
    sats.flatMap fun d => sats.map fun e => Observation.proof a b c d e) ++
  bools.map Observation.counterexample ++ [.timeout, .exhausted, .unsupported, .toolFailure]

/-- No input is missing from the table: checked by the kernel. -/
theorem allObs_complete (o : Observation) : o ∈ allObs := by
  cases o with
  | proof a b c d e => cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide
  | counterexample v => cases v <;> decide
  | timeout | exhausted | unsupported | toolFailure => decide

/-- The table is the graph of the function. -/
def fullTable : List (Observation × Verdict) := allObs.map fun o => (o, classify o)

theorem fullTable_faithful (row : Observation × Verdict) (h : row ∈ fullTable) :
    classify row.1 = row.2 := by
  obtain ⟨o, _, rfl⟩ := List.mem_map.1 h
  rfl

def na : String := "—"
def any : String := "*"

def columns : List String :=
  ["kind", "statementMatches", "kernelAndAuditOk", "withinStated", "statedSat", "usedSat", "valid"]

def cells : Observation → List String
  | .proof a b c d e => ["proof", toString a, toString b, toString c, shortRepr d, shortRepr e, na]
  | .counterexample v => ["counterexample", na, na, na, na, na, toString v]
  | .timeout => ["timeout", na, na, na, na, na, na]
  | .exhausted => ["exhausted", na, na, na, na, na, na]
  | .unsupported => ["unsupported", na, na, na, na, na, na]
  | .toolFailure => ["toolFailure", na, na, na, na, na, na]

abbrev Row := List String × String

def rows : List Row := fullTable.map fun (o, v) => (cells o, shortRepr v)

def domain (j : Nat) : List String :=
  if j == 4 || j == 5 then sats.map shortRepr else bools.map toString

/-- Rows that agree everywhere except in column `j`, have the same result and together take
every value of column `j`, become one row with "any" in that column. -/
def mergeCol (j : Nat) (rs : List Row) : List Row :=
  rs.foldl (fun acc r =>
    let c := r.1.getD j ""
    if c == na || c == any then acc ++ [r] else
      let k : Row := (r.1.set j any, r.2)
      let grp := rs.filter fun r' => (r'.1.set j any, r'.2) == k
      if (domain j).all fun v => grp.any fun r' => r'.1.getD j "" == v then
        if acc.contains k then acc else acc ++ [k]
      else acc ++ [r]) []

def mergeAll (rs : List Row) : List Row :=
  let pass := fun rs => [5, 4, 3, 2, 1, 6].foldl (fun rs j => mergeCol j rs) rs
  pass (pass (pass rs))

def merged : List Row := mergeAll rows

def expand (r : Row) : List Row :=
  (List.range 7).foldl (fun acc j =>
    acc.flatMap fun x => if x.1.getD j "" == any then (domain j).map fun v => (x.1.set j v, x.2) else [x])
    [r]

/-- The folded table says exactly what the full table says (checked by evaluation here; in
the product this would be a theorem about `mergeCol`). -/
def mergedSameAsFull : Bool :=
  let ex := merged.flatMap expand
  ex.all rows.contains && rows.all ex.contains && ex.length == rows.length

/-! ## 2. What each operation may do (by evaluation) -/

open Flowtract.Cli Flowtract.Effects in
def permissions : Json :=
  Json.arr <| Operation.all.toArray.map fun o => Json.mkObj
    [("operation", shortRepr o),
     ("reads", Json.arr <| (Opt.all.filter (reads o).contains).toArray.map fun x => Json.str (shortRepr x)),
     ("writes", writes o),
     ("programs", Json.arr <| (programs o).toArray.map fun x => Json.str (shortRepr x))]

open Flowtract.Cli in
def optNames : Json := Json.arr <| Opt.all.toArray.map fun x => Json.str (shortRepr x)

/-! ## 3. The steps of the work of an external AI (by evaluation) -/

open Flowtract.Assist in
def steps : Json :=
  Json.arr <| workflow.toArray.map fun s => Json.mkObj
    [("step", shortRepr s),
     ("operation", match s.operation with | some o => Json.str (shortRepr o) | none => Json.null)]

/-! ## 4. Data flow of the example pipelines (by evaluation) -/

open Flowtract.Pipeline in
def flow (dag : List (String × Flowtract.Sql.Query)) : Json :=
  Json.arr <| dag.toArray.map fun (n, q) => Json.mkObj [("from", q.source), ("to", n)]

/-! ## 5. Condition structure and data structure (by reading the term) -/

partial def flat (n : Name) (e : Expr) : List Expr :=
  if e.isAppOfArity n 2 then flat n e.appFn!.appArg! ++ flat n e.appArg! else [e]

def node (op : String) (kids : List Json) : Json :=
  Json.mkObj [("op", op), ("kids", Json.arr kids.toArray)]

/-- Only connectives become nodes; everything else is a leaf shown in Lean's own notation,
with the constant at its head as the link target. Returns `none` in `unshown` never: what is
not a connective is a leaf, so nothing is dropped. -/
partial def tree (e : Expr) : MetaM Json := do
  let e ← instantiateMVars e
  if e.isAppOfArity ``And 2 then return node "and" (← (flat ``And e).mapM tree)
  if e.isAppOfArity ``Or 2 then return node "or" (← (flat ``Or e).mapM tree)
  if e.isAppOfArity ``Not 1 then return node "not" [← tree e.appArg!]
  if e.isAppOfArity ``Iff 2 then return node "iff" [← tree e.appFn!.appArg!, ← tree e.appArg!]
  if e.isAppOfArity ``and 2 then return node "and" (← (flat ``and e).mapM tree)
  if e.isAppOfArity ``or 2 then return node "or" (← (flat ``or e).mapM tree)
  if e.isAppOfArity ``not 1 then return node "not" [← tree e.appArg!]
  if e.isForall then
    return ← forallBoundedTelescope e (some 1) fun xs body => do
      let t ← inferType xs[0]!
      if (← isProp t) && !e.bindingBody!.hasLooseBVars then
        return node "implies" [← tree t, ← tree body]
      else
        return Json.mkObj [("op", "forall"), ("var", toString (← ppExpr xs[0]!)),
          ("type", toString (← ppExpr t)), ("kids", Json.arr #[← tree body])]
  let head := e.getAppFn.constName?
  return Json.mkObj [("op", "leaf"), ("text", toString (← ppExpr e)),
    ("head", match head with | some n => Json.str n.toString | none => Json.null)]

/-- The fields of a structure, each with the tree of its type. -/
def fieldsOf (s : Name) (asTree : Bool) : MetaM Json := do
  let env ← getEnv
  let some info := getStructureInfo? env s | throwError "not a structure: {s}"
  let ctor := getStructureCtor env s
  forallTelescope ctor.type fun xs _ => do
    let fs := xs.extract ctor.numParams xs.size
    let mut out := #[]
    for x in fs, f in info.fieldNames do
      let t ← inferType x
      let consts := (t.getUsedConstants.filter fun n => (`Flowtract).isPrefixOf n).map fun n => Json.str n.toString
      let tr ← if asTree then tree t else pure Json.null
      out := out.push <| Json.mkObj
        [("name", Json.str f.toString), ("type", Json.str (toString (← ppExpr t))),
         ("refers", Json.arr consts), ("tree", tr)]
    return Json.arr out

/-- A leaf whose head is a definition of the specification, opened one level. -/
def openDef (n : Name) : MetaM Json := do
  let info ← getConstInfo n
  let some v := info.value? | return Json.null
  lambdaTelescope v fun xs body => do
    return Json.mkObj [("name", n.toString),
      ("params", toString (← xs.mapM fun x => do return s!"({← ppExpr x} : {← ppExpr (← inferType x)})")),
      ("tree", ← tree body)]

def structural : MetaM Json := do
  let gateValid ← fieldsOf ``Flowtract.GateValid true
  let gate ← openDef ``Flowtract.gate
  let opened ← [``Flowtract.BindingsValid, ``Flowtract.SupportValid, ``Flowtract.RequirementsValid,
    ``Flowtract.TypesValid, ``Flowtract.PreservationValid, ``Flowtract.ConformanceValid,
    ``Flowtract.ProvedNoConflict].mapM openDef
  let request ← fieldsOf ``Flowtract.Request false
  return Json.mkObj [("gateValid", gateValid), ("gate", gate), ("opened", Json.arr opened.toArray),
    ("request", request)]

open Flowtract.Pipeline in
#eval show MetaM Unit from do
  let rowJson := fun (r : Row) => Json.mkObj [("cells", Json.arr (r.1.toArray.map Json.str)), ("result", r.2)]
  let out := Json.mkObj
    [("source", "prototypes/diagrams/Diagrams.lean; Lean " ++ Lean.versionString),
     ("classify", Json.mkObj
        [("columns", Json.arr (columns.toArray.map Json.str)),
         ("inputs", rows.length), ("folded", Json.arr (merged.toArray.map rowJson)),
         ("foldedSameAsFull", mergedSameAsFull),
         ("full", Json.arr (rows.toArray.map rowJson))]),
     ("permissions", permissions), ("options", optNames),
     ("steps", steps),
     ("flows", Json.mkObj [("oldDag", flow oldDag), ("newDag", flow newDag)]),
     ("structure", ← structural)]
  IO.FS.writeFile "../prototypes/diagrams/diagrams.json" (out.pretty ++ "\n")
  IO.println s!"inputs {rows.length}, folded rows {merged.length}, folded = full: {mergedSameAsFull}"

end DiagramPrototype
